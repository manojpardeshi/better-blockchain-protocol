"""The bond auditor: signs one exact claim of a bond (docs/design/BONDS.md 5.2).

    python -m sigil.auditor run --key key.json --directory directory.json --policy policy.json \\
                                --db auditor.db [--host 127.0.0.1] [--port 7300] [--tls-cert F --tls-key F]

A bond (``locks.bond``) is released by an equivocation proof *and* ``k`` of its independent
auditors, and an auditor's signature binds one exact transition (``model.unlock_message``). The
witnesses that seal a claim only check that the proof is two valid votes, which a key holder can
sign for a constellation it invented, so the auditors do the judging: a signature is given only if

1. the proof is about a real constellation (its charter is known here, is one this auditor
   trusts, and lists the accused witness), and the accused is the witness the bond names;
2. this auditor's key is one of the bond's auditors, and the bond verifies and is unspent now;
3. the claim spends exactly that bond and pays exactly what the policy says: a bounty to
   the claimer and the rest to the beneficiary;
4. ``expires`` lies within the next hour;
5. it signs one transition per bond at a time (kept in ``auditor.db`` with the ``expires`` it signed,
   and written before the signature leaves): a different transition is signed only once the earlier
   one's ``expires`` plus ``max_skew`` (120 s, the wallet's skew) has passed, so a claim that was
   collected and never submitted cannot block the bond for ever (BOND-4), and two claims are never
   both sealable (a witness refuses a spend after ``expires``, and its clock may lag by the skew).

Policy file (JSON)::

    {"beneficiary": {"home": CID, "lock": LOCK}, "claimer_bps": 1000,
     "require_real_conflict": false, "trusted": [CID, ...]}

Secure by default (docs/design/BONDS.md section 4 and 11): the auditor signs only for a bond that still
has at least ``--min-unbond-days`` (default 90) before its unbond time, names at least ``--min-auditors``
(3) auditors with ``k >= --min-k`` (2), and whose ancestry is deep-confirmed. A configuration weaker than
that is refused at start unless its opt-out is given, loudly named: ``--allow-short-horizon``,
``--allow-few-auditors``, ``--no-deep-confirm`` (for tests and local testnets only).
"""

import argparse
import json
import os
import sqlite3
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler

from . import locks, model
from .bonds import DEFAULT_MIN_UNBOND, MIN_AUDITORS, MIN_K, BondError, manifest_dossier, parse_bond_lock, verify_bond
from .charter import faults
from .crypto import KeyPair
from .durability import configure_sqlite
from .proofs import verify_equivocation, verify_vote
from .ratelimit import (DEFAULT_BURST, DEFAULT_RATE, IDLE_TIMEOUT, MAX_CLIENT_CONNECTIONS, MAX_CONNECTIONS,
                        ConnectionLimiter, RateLimiter, client_key, is_loopback)
from .server import MAX_BODY, RemoteWitness, Unreachable, _HTTPServer, tls_server_context
from .validate import InvalidDossier, TrustPolicy, Verifier
from .wallet import Wallet
from .witness import Rejected

MAX_SKEW = 120  # clock skew the wallets and witnesses tolerate (SPEC 5.1); a new claim waits this long past the last one's expiry
EXPIRY_WINDOW = 3600  # a claim must expire within this many seconds of the auditor's clock
BPS = 10_000


def weaknesses(min_unbond: int, min_auditors: int, min_k: int, deep: bool, allow_short_horizon: bool,
               allow_few_auditors: bool, allow_shallow: bool) -> list:
    """What makes an auditor configuration weaker than the secure defaults and is not opted out of."""
    weak = []
    if min_unbond < DEFAULT_MIN_UNBOND and not allow_short_horizon:
        weak.append(f"min_unbond {min_unbond}s is shorter than the {DEFAULT_MIN_UNBOND}s default (allow_short_horizon)")
    if (min_auditors < MIN_AUDITORS or min_k < MIN_K) and not allow_few_auditors:
        weak.append(f"min_auditors={min_auditors}, min_k={min_k} is weaker than {MIN_AUDITORS} and {MIN_K} "
                    "(allow_few_auditors)")
    if not deep and not allow_shallow:
        weak.append("deep confirmation is off (allow_shallow)")
    return weak


class AuditRefused(Rejected):
    """The auditor declines to sign (the reason goes back to the claimer)."""


def payout(amount: int, claimer_bps: int) -> tuple[int, int]:
    """``(claimer, beneficiary)`` amounts of a bond of ``amount``: the bounty rounds down."""
    claimer = amount * claimer_bps // BPS
    return claimer, amount - claimer


class Auditor:
    """The auditor's logic, independent of HTTP.

    ``network`` supplies the auditor's own view of the constellations: its registry (what a
    "real" charter is) and STATUS queries. ``policy`` is the parsed policy file.
    """

    def __init__(self, key: KeyPair, network, policy: dict, db_path: str, *, clock=None,
                 min_unbond: int = DEFAULT_MIN_UNBOND, min_auditors: int = MIN_AUDITORS, min_k: int = MIN_K,
                 deep: bool = True, allow_short_horizon: bool = False, allow_few_auditors: bool = False,
                 allow_shallow: bool = False, max_skew: int = MAX_SKEW):
        """The defaults are the holder's (``bonds.verify_bond``): a 90 day unbond horizon, 3 auditors with
        k >= 2, deep confirmation. Anything weaker raises ``ValueError`` unless the matching ``allow_*`` is
        passed (``allow_short_horizon``: ``min_unbond`` below 90 days, negative for no horizon at all;
        ``allow_few_auditors``: fewer auditors or a lower k; ``allow_shallow``: no deep confirmation)."""
        weak = weaknesses(min_unbond, min_auditors, min_k, deep, allow_short_horizon, allow_few_auditors, allow_shallow)
        if weak:
            raise ValueError("auditor configuration weaker than the secure defaults, and not explicitly allowed: "
                             + "; ".join(weak))
        ben = policy.get("beneficiary")
        if not (isinstance(ben, dict) and isinstance(ben.get("home"), str) and locks.well_formed(ben.get("lock"))):
            raise ValueError("policy needs a beneficiary {home, lock}")
        bps = policy.get("claimer_bps", 1000)
        if not isinstance(bps, int) or isinstance(bps, bool) or not 0 <= bps <= BPS:
            raise ValueError("claimer_bps must be an integer from 0 to 10000")
        self.key, self.network = key, network
        self.max_skew = max_skew
        self.beneficiary = {"home": ben["home"], "lock": ben["lock"]}
        self.claimer_bps = bps
        self.require_real_conflict = bool(policy.get("require_real_conflict", False))
        self.clock = clock or getattr(network, "clock", None) or (lambda: int(time.time()))
        self.min_unbond, self.min_auditors, self.min_k, self.deep = min_unbond, min_auditors, min_k, deep
        trusted = policy.get("trusted")
        if trusted is None:
            trusted = network.configured() if hasattr(network, "configured") else set(network.registry.ids())
        # The constellations this auditor calls real: never whatever a dossier or gossip taught
        # its registry (anyone can mint a genesis charter).
        self.trusted = set(trusted)
        self.wallet = Wallet("auditor", network, None, trusted=self.trusted, clock=self.clock)
        self._lock = threading.Lock()
        self._db = sqlite3.connect(db_path, check_same_thread=False)
        self.journal_mode = configure_sqlite(self._db, db_path, "auditor store")
        self._db.execute("CREATE TABLE IF NOT EXISTS signed (bond_sigil TEXT PRIMARY KEY, tid TEXT NOT NULL,"
                         " expires INTEGER)")
        if "expires" not in {r[1] for r in self._db.execute("PRAGMA table_info(signed)")}:
            # A store from before BOND-4: its rows have no expiry, so they keep blocking (NULL).
            self._db.execute("ALTER TABLE signed ADD COLUMN expires INTEGER")
        self._db.commit()

    def close(self) -> None:
        self._db.close()

    @property
    def pk(self) -> str:
        return self.key.pk

    def info(self) -> dict:
        return {"pk": self.pk, "payout": {"beneficiary": self.beneficiary, "claimer_bps": self.claimer_bps}}

    # ---------------------------------------------------------------- checks

    def _refuse(self, why: str):
        raise AuditRefused(why)

    def _proof_is_real(self, proof: dict, info: dict) -> None:
        policy = TrustPolicy(self.network.registry, self.trusted)
        if not verify_equivocation(proof, self.network.registry):
            self._refuse("the proof is not two conflicting votes by a member of a known charter")
        a = proof["a"]
        if not policy.trusts(a["constellation"]):
            self._refuse("the proof is about a constellation this auditor does not know")
        if a["witness"] != info["witness"]:
            self._refuse("the proof accuses a witness other than the bond's")
        if self.require_real_conflict:
            self._real_conflict(proof)

    def _real_conflict(self, proof: dict) -> None:
        """At least f + 1 current members of the constellation report the sigil bound, at that
        generation, to one of the two transitions: an independent witness that the sigil exists."""
        a, b = proof["a"], proof["b"]
        charter = self.network.registry.latest(a["constellation"])
        members = set(charter["witnesses"]) if charter else set()
        seen = set()
        for w in self.network.witnesses(a["constellation"]):
            if w.pk not in members or w.pk in seen:
                continue
            try:
                st = w.status(a["sigil"])
            except Rejected:
                continue
            if st.get("gen") == a["gen"] and st.get("tid") in (a["tid"], b["tid"]):
                seen.add(w.pk)
        if len(seen) < faults(len(members)) + 1:
            self._refuse("too few members of the constellation confirm the sigil was used")

    def _attested_time(self, proof: dict) -> int | None:
        """When the conflicting sigil was bound, as attested by members of the constellation other than the
        accused: the earliest ``time`` among the valid votes at least ``f + 1`` of them hold for one of the
        two transitions at that generation. None if fewer than ``f + 1`` attest it.

        The accused signs both of its own votes and can put any ``time`` in them, so their time proves
        nothing; one honest member of ``f + 1`` is always among these, so the earliest time they report is
        never later than when an honest member voted, and the accused cannot push it past the horizon."""
        a, b = proof["a"], proof["b"]
        charter = self.network.registry.latest(a["constellation"])
        members = set(charter["witnesses"]) - {a["witness"]} if charter else set()
        times: dict = {}
        for w in self.network.witnesses(a["constellation"]):
            if w.pk not in members or w.pk in times:
                continue
            try:
                st = w.status(a["sigil"])
                votes = [v for v in st.get("votes", []) if isinstance(v, dict) and v.get("witness") == w.pk
                         and v.get("sigil") == a["sigil"] and v.get("gen") == a["gen"]
                         and v.get("constellation") == a["constellation"] and v.get("tid") in (a["tid"], b["tid"])
                         and type(v.get("time")) is int and verify_vote(v)]
            except (Rejected, Unreachable, AttributeError, TypeError):
                continue
            if votes:
                times[w.pk] = min(v["time"] for v in votes)
        if len(times) < faults(len(charter["witnesses"])) + 1:
            return None
        return min(times.values())

    def _check_claim(self, bond: dict, header: dict, body: dict, info: dict, parcel: dict, ref: dict) -> tuple:
        sigil = model.sigil_of(parcel)
        ok_body = (isinstance(body, dict) and set(body) == {"inputs", "outputs", "genesis", "memo"}
                   and body["genesis"] is None and isinstance(body["memo"], str) and body["inputs"] == [ref]
                   and isinstance(body["outputs"], list))
        if not ok_body:
            self._refuse("the claim must spend exactly the bond")
        try:
            gen = header["inputs"][0][1]
            ok_header = (isinstance(gen, int) and not isinstance(gen, bool) and gen >= 0
                         and header == model.header([[sigil, gen]], body))
        except (KeyError, TypeError, IndexError, ValueError):
            ok_header = False
        if not ok_header:
            self._refuse("the header does not commit to this body and the bond")
        claimer, rest = payout(parcel["amount"], self.claimer_bps)
        outs = body["outputs"]
        want = ([claimer] if claimer else []) + [rest]
        if len(outs) != len(want) or not all(Verifier._parcel_ok(o) for o in outs):
            self._refuse("the outputs are not the policy's payout")
        if any(o["asset"] != parcel["asset"] or o["amount"] != amt for o, amt in zip(outs, want)):
            self._refuse("the outputs are not the policy's payout")
        ben = outs[-1]
        if ben["home"] != self.beneficiary["home"] or ben["lock"] != self.beneficiary["lock"]:
            self._refuse("the beneficiary output is not the policy's beneficiary")
        return sigil, model.transition_id(header)

    # ------------------------------------------------------------------ sign

    def sign(self, req: dict) -> dict:
        """``POST /v0/audit/sign``: the auditor's signature over this exact claim, or a refusal."""
        with self._lock:
            return self._sign(req)

    def _sign(self, req: dict) -> dict:
        try:
            bond, proof, header, body, expires = req["bond"], req["proof"], req["header"], req["body"], req["expires"]
            ref = bond["ref"]
            if not (isinstance(proof, dict) and isinstance(header, dict) and isinstance(ref, dict)):
                raise ValueError("malformed claim")
            # 4. expiry window.
            now = int(self.clock())
            if type(expires) is not int or not now <= expires <= now + EXPIRY_WINDOW:
                self._refuse(f"expires must be within the next {EXPIRY_WINDOW} seconds")
            dossier = manifest_dossier({"dossier": bond.get("dossier")})
            try:
                # Before the bond is believed: only constellations this auditor trusts.
                home = dossier.output(ref)["home"]
                if home not in self.trusted:
                    self._refuse("the bond's home is not a constellation this auditor trusts")
                parcel = self.wallet.verifier.verify_parcel(dossier, ref)
            except InvalidDossier as e:
                self._refuse(f"the bond's history is not valid: {e}")
            info = parse_bond_lock(parcel["lock"])
            if info is None:
                self._refuse("the parcel is not a bond")
            # 2. this auditor must be one of the bond's.
            if self.pk not in info["auditors"]:
                self._refuse("this auditor is not one of the bond's auditors")
            # 1. the proof is about a real constellation and the bond's witness.
            self._proof_is_real(proof, info)
            # The bond verifies and is unspent now (the independence rule is relative to the
            # constellation the witness served: the proof's).
            # The unbond horizon (a holder's rule for relying on a bond) is judged at the time of the equivocation
            # when f + 1 other members attest it happened earlier than now: a claim that is signed late, inside
            # the last ``min_unbond`` before the unbond time, still honours an equivocation that happened while
            # the bond backed the witness (BONDS.md 11). Otherwise it is judged at the time of the claim.
            horizon_at = now
            if info["unbond_time"] - now < self.min_unbond:
                attested = self._attested_time(proof)
                if attested is not None and attested < now:
                    horizon_at = attested
            rep = verify_bond(self.wallet, {"ref": ref}, dossier, witness_pk=info["witness"],
                              serving_cid=proof["a"]["constellation"], now=horizon_at, min_unbond=self.min_unbond,
                              min_auditors=self.min_auditors, min_k=self.min_k, deep=self.deep)
            if not rep.ok:
                self._refuse("the bond does not verify: " + "; ".join(rep.reasons))
            # 3. the exact claim.
            sigil, tid = self._check_claim(bond, header, body, info, parcel, ref)
            # 5. one transition per bond at a time: recorded before the signature is returned. A different
            # transition waits for the earlier one's expiry plus the skew margin (BOND-4); a row with no
            # recorded expiry (an older store) blocks for ever, as before.
            row = self._db.execute("SELECT tid, expires FROM signed WHERE bond_sigil = ?", (sigil,)).fetchone()
            if row is None:
                self._db.execute("INSERT INTO signed (bond_sigil, tid, expires) VALUES (?, ?, ?)", (sigil, tid, expires))
            elif row[0] == tid:   # the same claim again, perhaps with a later expiry; a legacy row stays blocking
                if row[1] is not None:
                    self._db.execute("UPDATE signed SET expires = ? WHERE bond_sigil = ?", (max(row[1], expires), sigil))
            elif row[1] is not None and now > row[1] + self.max_skew:
                self._db.execute("UPDATE signed SET tid = ?, expires = ? WHERE bond_sigil = ?", (tid, expires, sigil))
            else:
                self._refuse("this auditor already signed a different claim of this bond")
            self._db.commit()
            return {"sig": locks.sign_unlock(self.key, sigil, tid, expires)}
        except (KeyError, TypeError, AttributeError, BondError) as e:
            raise ValueError(f"malformed claim: {type(e).__name__}") from e


# --------------------------------------------------------------- the server

class AuditorServer:
    """Serves an ``Auditor`` over HTTP: ``GET /v0/audit/info``, ``POST /v0/audit/sign``."""

    def __init__(self, auditor: Auditor, host: str = "127.0.0.1", port: int = 0, *, rate_limit: float | None = None,
                 rate_burst: int = DEFAULT_BURST, tls_cert: str | None = None, tls_key: str | None = None):
        if (tls_cert is None) != (tls_key is None):
            raise ValueError("tls_cert and tls_key go together")
        self.auditor = auditor
        tls = tls_server_context(tls_cert, tls_key) if tls_cert is not None else None
        if rate_limit is None:
            rate_limit = 0 if is_loopback(host) else DEFAULT_RATE
        self.limiter = RateLimiter(rate_limit, rate_burst) if rate_limit > 0 else None
        server = self

        class Handler(BaseHTTPRequestHandler):
            timeout = IDLE_TIMEOUT

            def log_message(self, *args):
                pass

            def _admitted(self) -> bool:
                if server.limiter is None:
                    return True
                wait = server.limiter.admit(client_key(self.client_address[0]))
                if not wait:
                    return True
                self._reply(429, {"error": "rejected", "message": "rate limited"}, {"Retry-After": str(wait)})
                return False

            def do_GET(self):
                if not self._admitted():
                    return
                if self.path.split("?", 1)[0] == "/v0/audit/info":
                    return self._reply(200, {"ok": server.auditor.info()})
                self._reply(404, {"error": "bad_request", "message": "unknown path"})

            def do_POST(self):
                if not self._admitted():
                    return
                try:
                    if self.path != "/v0/audit/sign":
                        return self._reply(404, {"error": "bad_request", "message": "unknown path"})
                    n = int(self.headers.get("Content-Length", "0"))
                    if not 0 <= n <= 4 * MAX_BODY:
                        raise ValueError("body too large")
                    try:
                        body = json.loads(self.rfile.read(n) or b"{}")
                    except RecursionError:
                        raise ValueError("invalid JSON: nesting too deep") from None
                    if not isinstance(body, dict):
                        raise ValueError("body must be an object")
                    self._reply(200, {"ok": server.auditor.sign(body)})
                except Rejected as e:
                    self._reply(403, {"error": "rejected", "message": str(e)})
                except (ValueError, KeyError, TypeError, AttributeError) as e:
                    self._reply(400, {"error": "bad_request", "message": str(e)})
                except Exception:
                    self._reply(500, {"error": "internal", "message": "internal error"})

            def _reply(self, code, obj, headers=None):
                data = json.dumps(obj).encode()
                self.send_response(code)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(data)))
                for k, v in (headers or {}).items():
                    self.send_header(k, v)
                self.end_headers()
                try:
                    self.wfile.write(data)
                except OSError:
                    pass

        conns = ConnectionLimiter(MAX_CONNECTIONS, MAX_CLIENT_CONNECTIONS if self.limiter is not None else None)
        self.httpd = _HTTPServer((host, port), Handler, conns, tls)
        self._thread = None

    @property
    def url(self) -> str:
        host, port = self.httpd.server_address[:2]
        return f"{'https' if self.httpd.tls is not None else 'http'}://{host}:{port}"

    def start(self) -> "AuditorServer":
        self._thread = threading.Thread(target=self.httpd.serve_forever, daemon=True)
        self._thread.start()
        return self

    def serve_forever(self) -> None:
        self.httpd.serve_forever()

    def stop(self) -> None:
        self.httpd.shutdown()
        self.httpd.server_close()
        if self._thread is not None:
            self._thread.join()
        self.auditor.close()


class RemoteAuditor(RemoteWitness):
    """An auditor reached over HTTP. Nothing it sends is trusted: a signature is checked by
    whoever uses it (the bond's witnesses verify it when the claim is sealed)."""

    def __init__(self, url: str, timeout: float = 10.0, *, cafile: str | None = None):
        self.url = url.rstrip("/")
        self.timeout = timeout
        self.admin_token = None
        self.cafile = cafile
        self.admin_url = None
        info = self._get("audit/info", 1 << 16)
        try:
            pay = info["payout"]
            ben, bps = pay["beneficiary"], pay["claimer_bps"]
            if not (isinstance(info["pk"], str) and isinstance(ben, dict) and isinstance(bps, int)
                    and not isinstance(bps, bool) and 0 <= bps <= BPS
                    and isinstance(ben.get("home"), str) and locks.well_formed(ben.get("lock"))):
                raise TypeError
        except (KeyError, TypeError):
            raise self._malformed("audit info") from None
        self.pk = info["pk"]
        self.beneficiary = {"home": ben["home"], "lock": ben["lock"]}
        self.claimer_bps = bps

    def __repr__(self):
        return f"RemoteAuditor({self.url}, {self.pk[:8]})"

    def sign(self, req: dict) -> str:
        out = self._call("audit/sign", req)
        sig = out.get("sig") if isinstance(out, dict) else None
        if not isinstance(sig, str):
            raise self._malformed("audit sign")
        return sig


__all__ = ["Auditor", "AuditorServer", "AuditRefused", "RemoteAuditor", "Unreachable", "payout"]


# --------------------------------------------------------------------- main

def _run(args) -> None:
    from .server import RemoteNetwork
    from .witnessd import load_key
    # The secure defaults; each weakening is its own loudly named flag (and refused without it). Checked
    # first, before anything is read or opened.
    min_unbond = args.min_unbond_days * 86400 if args.min_unbond_days is not None else (
        -(1 << 62) if args.allow_short_horizon else DEFAULT_MIN_UNBOND)
    weak = weaknesses(min_unbond, args.min_auditors, args.min_k, not args.no_deep_confirm, args.allow_short_horizon,
                      args.allow_few_auditors, args.no_deep_confirm)
    if weak:
        raise ValueError("weaker than the secure defaults, and not explicitly allowed (--allow-short-horizon, "
                         "--allow-few-auditors, --no-deep-confirm): " + "; ".join(weak))
    with open(args.directory) as f:
        d = json.load(f)
    network = RemoteNetwork.from_directory(d, base=os.path.dirname(os.path.abspath(args.directory)))
    with open(args.policy) as f:
        policy = json.load(f)
    aud = Auditor(load_key(args.key), network, policy, args.db, min_unbond=min_unbond,
                  min_auditors=args.min_auditors, min_k=args.min_k, deep=not args.no_deep_confirm,
                  allow_short_horizon=args.allow_short_horizon, allow_few_auditors=args.allow_few_auditors,
                  allow_shallow=args.no_deep_confirm)
    for flag, used in (("--allow-short-horizon", args.allow_short_horizon),
                       ("--allow-few-auditors", args.allow_few_auditors),
                       ("--no-deep-confirm", args.no_deep_confirm)):
        if used:
            print(f"WARNING: {flag}: this auditor verifies bonds more weakly than the secure defaults "
                  "(tests and local testnets only)", file=sys.stderr, flush=True)
    srv = AuditorServer(aud, args.host, args.port, tls_cert=args.tls_cert, tls_key=args.tls_key)
    print(json.dumps({"auditor": aud.pk, "url": srv.url}), flush=True)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        srv.httpd.server_close()
        aud.close()


def main(argv=None) -> None:
    p = argparse.ArgumentParser(prog="sigil.auditor", description="Sigil bond auditor")
    sub = p.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run", help="serve /v0/audit/info and /v0/audit/sign")
    r.add_argument("--key", required=True)
    r.add_argument("--directory", required=True, help="network directory JSON (docs/WIRE.md)")
    r.add_argument("--policy", required=True)
    r.add_argument("--db", required=True, help="auditor.db: the transition signed per bond")
    r.add_argument("--host", default="127.0.0.1")
    r.add_argument("--port", type=int, default=7300)
    r.add_argument("--tls-cert", metavar="FILE")
    r.add_argument("--tls-key", metavar="FILE")
    r.add_argument("--min-unbond-days", type=float, metavar="D", default=None,
                   help=f"sign only for a bond with at least D days before its unbond time "
                        f"(default {DEFAULT_MIN_UNBOND // 86400}; a smaller D needs --allow-short-horizon)")
    r.add_argument("--min-auditors", type=int, metavar="N", default=MIN_AUDITORS,
                   help=f"sign only for a bond naming at least N auditors (default {MIN_AUDITORS})")
    r.add_argument("--min-k", type=int, metavar="K", default=MIN_K,
                   help=f"sign only for a bond with k >= K (default {MIN_K})")
    r.add_argument("--allow-short-horizon", action="store_true",
                   help="OPT-OUT, tests and local testnets only: accept a bond with a short unbond horizon "
                        "(with no --min-unbond-days, any horizon)")
    r.add_argument("--allow-few-auditors", action="store_true",
                   help=f"OPT-OUT, tests and local testnets only: allow --min-auditors below {MIN_AUDITORS} "
                        f"or --min-k below {MIN_K}")
    r.add_argument("--no-deep-confirm", action="store_true",
                   help="OPT-OUT, tests and local testnets only: skip deep confirmation of the bond's ancestry")
    r.set_defaults(fn=_run)
    args = p.parse_args(argv)
    try:
        args.fn(args)
    except (ValueError, OSError) as e:
        print(f"error: {e}", file=sys.stderr)
        raise SystemExit(1) from None


if __name__ == "__main__":
    main()
