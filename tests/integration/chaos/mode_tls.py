"""TLS mode of the chaos harness (``--tls``): the whole cluster speaks HTTPS, operators use the admin listeners.

What changes in a run (every fault and every invariant of ``run.py`` applies unchanged):

* every daemon (Rust and Python witnesses, standby members) and Byzantine test double serves HTTPS with a
  certificate of a throwaway CA, and every witness and standby member also opens its separate operator listener
  (``--admin-port``); standby members probe their members verifying them against the CA (``--ca-file``);
* the fault proxies speak TLS on both hops, presenting the certificate of the process behind them, one more proxy
  per process for the operator listener (sharing the fault mix of the public one: a partition cuts both);
* wallets, the operator (rotation, succession) and the harness's own sweeps are given the CA and the directory's
  ``admin`` map, exactly as a deployment's files would give them.

Faults and checks added by this mode:

* **Rogue certificate** (``inject_rogue``): a witness is restarted holding a certificate from a second, rogue CA
  (its proxies present it too) for a while, then restarted with its good certificate. Every honest client must treat
  it as down: payments complete with the rest, and the proxy of a rogue witness must never have served a request
  over a connection that verified the rogue certificate (``TLS-untrusted-certificate-accepted``).
* **Operator calls on the public listener** (``probe_public_operator_calls``): an operator call with a valid token
  sent to a process's public listener is answered ``403 rejected`` and never ``200``
  (``TLS-operator-call-served-publicly``); the same is checked for every operator call a proxy of a public listener
  relayed during the run.
"""

import json
import os
import ssl
import threading
import time
import urllib.error
import urllib.request

from sigil.server import ADMIN_METHODS, tls_client_context
from tests.tls_pki import Pki

from .cluster import TOKEN
from .modes import Mode

# The operator calls of a witness and of a standby member (docs/WIRE.md "Admin separation").
OPERATOR_METHODS = frozenset(ADMIN_METHODS) | {"standby", "succeed", "probe", "sell_stamp"}


class TlsPlan:
    """The throwaway CAs (the cluster's, and a rogue one) and the certificates issued to each process."""

    def __init__(self, directory: str):
        self.dir = os.path.join(directory, "tls")
        os.makedirs(self.dir, exist_ok=True)
        self.good = Pki(self.dir, "good")
        self.rogue = Pki(self.dir, "rogue")
        self.ca_file = self.good.ca_file
        self.bundle = os.path.join(self.dir, "both-cas.pem")   # the proxies' trust for the local upstream hop
        with open(self.bundle, "w") as f:
            f.write(self.good.ca_pem + self.rogue.ca_pem)
        self._lock = threading.Lock()

    def cert_of(self, w: dict) -> tuple:
        """``(cert file, key file, label)`` process ``w`` presents now (``label`` is "good" or "rogue")."""
        with self._lock:
            cur = w.get("tls")
            if cur is None:
                cur = w["tls"] = (*self.good.issue(w["name"].replace("/", "_")), "good")
            return cur

    def issue_rogue(self, w: dict) -> tuple:
        with self._lock:
            return (*self.rogue.issue(w["name"].replace("/", "_") + "-rogue"), "rogue")


def set_cert(cluster, i: int, tls: tuple) -> None:
    """Make process ``i`` present ``tls`` from its next start on, and its proxies present it from now on."""
    w = cluster.witnesses[i]
    w["tls"] = tls
    for p in (cluster.proxies.get(i), cluster.probes.get(i), cluster.admin_proxies.get(i)):
        if p is not None:
            p.set_cert(*tls)


def inject_rogue(cluster, i: int) -> bool:
    """Restart ``i`` holding a certificate of the rogue CA. Returns False if it would not come up."""
    cluster.kill(i)
    set_cert(cluster, i, cluster.tls.issue_rogue(cluster.witnesses[i]))
    cluster.rogue.add(i)
    cluster.rogue_ever.add(i)
    return cluster.restart(i)


def restore_good(cluster, i: int) -> bool:
    """Restart ``i`` holding a certificate of the cluster's CA again."""
    cluster.kill(i)
    w = cluster.witnesses[i]
    w.pop("tls", None)
    set_cert(cluster, i, cluster.tls.cert_of(w))
    cluster.rogue.discard(i)
    return cluster.restart(i)


def probe_public_operator_calls(cluster, i: int, ctx=None) -> dict:
    """Send an operator call with a valid token to the public listener of ``i``; ``{"status", "error"}``.

    Directly to the process (not through its proxy), so the answer is the daemon's."""
    ctx = ctx or tls_client_context(cluster.tls.ca_file)
    req = urllib.request.Request(cluster.real_url(i) + "/v0/settled", b"{}", {
        "Content-Type": "application/json", "Authorization": f"Bearer {TOKEN}"})
    try:
        with urllib.request.urlopen(req, timeout=5, context=ctx) as r:
            return {"status": r.status, "error": None, "body": json.loads(r.read())}
    except urllib.error.HTTPError as e:
        try:
            body = json.loads(e.read())
        except ValueError:
            body = {}
        return {"status": e.code, "error": body.get("error"), "message": body.get("message")}
    except (OSError, ssl.SSLError, ValueError):
        return {"status": None, "error": "unreachable"}


class TlsLedger:
    """What the TLS mode records and its two invariants."""

    def __init__(self):
        self.rogue_windows: dict = {}     # process name -> times it held a rogue certificate
        self.public_probes: list = []     # (process name, probe result)
        self.client_accepted: list = []   # witnesses an honest client got an answer from while they were rogue
        self.operator_replies: list = []  # (proxy name, method, status) of operator calls a public proxy relayed
        self._lock = threading.Lock()

    def tap(self, source: str, method: str, req, status, rep) -> None:
        """``Observer`` tap: an operator call relayed by a *public* proxy."""
        if method in OPERATOR_METHODS and not source.endswith("/admin") and not source.endswith("/probe") \
                and isinstance(status, int):
            with self._lock:
                self.operator_replies.append((source, method, status))

    def check(self, cluster) -> list:
        out = []
        for i in sorted(cluster.rogue_ever):
            for p in (cluster.proxies.get(i), cluster.probes.get(i), cluster.admin_proxies.get(i)):
                if p is not None and p.served_by_cert.get("rogue", 0):
                    out.append({"kind": "TLS-untrusted-certificate-accepted", "process": p.name,
                                "requests": p.served_by_cert["rogue"]})
        for name in self.client_accepted:
            out.append({"kind": "TLS-untrusted-certificate-accepted", "process": name, "by": "client probe"})
        for name, res in self.public_probes:
            if res.get("status") == 200:
                out.append({"kind": "TLS-operator-call-served-publicly", "process": name, "answer": res})
        for source, method, status in self.operator_replies:
            if status == 200:
                out.append({"kind": "TLS-operator-call-served-publicly", "process": source, "method": method})
        return out


class TlsMode(Mode):
    name = "tls"

    ROGUE_EVERY = (12.0, 25.0)      # seconds between rogue-certificate episodes
    ROGUE_FOR = (3.0, 8.0)          # how long a witness presents the rogue certificate
    PROBE_EVERY = (2.0, 5.0)

    def __init__(self, run):
        super().__init__(run)
        run.c.tls = TlsPlan(run.c.dir)
        self.ledger = TlsLedger()
        self.rogue_since: dict = {}
        self.next_rogue = time.monotonic() + self.rng.uniform(*self.ROGUE_EVERY)
        self.next_probe = time.monotonic() + self.rng.uniform(*self.PROBE_EVERY)
        self.rogue_end = None
        self.restored: list = []
        self.next_client_probe = 0.0
        run.obs.taps.append(self.ledger.tap)

    # -------------------------------------------------------------- faults

    def _candidates(self) -> list:
        c = self.c
        with c.lock:
            return [i for i, w in enumerate(c.witnesses)
                    if i not in c.retired and i not in c.down and not w.get("pending") and c.alive(i)
                    and not w["kind"].startswith(("byz:", "byzk:")) and i not in self.run.byz_idx]

    def chaos_tick(self, now: float) -> None:
        if now >= self.next_probe:
            self.next_probe = now + self.rng.uniform(*self.PROBE_EVERY)
            cand = self._candidates()
            if cand:
                i = self.rng.choice(cand)
                res = probe_public_operator_calls(self.c, i)
                self.ledger.public_probes.append((self.c.witnesses[i]["name"], res))
                self.count("public-operator-probe")
        if self.rogue_end is not None and now < self.rogue_end[0] and now >= self.next_client_probe:
            self.next_client_probe = now + 1.0
            self.client_refuses_rogue(self.rogue_end[1])
        if self.rogue_end is not None and now >= self.rogue_end[0]:
            i = self.rogue_end[1]
            self.rogue_end = None
            self.rogue_since.pop(i, None)
            if not restore_good(self.c, i):
                self.run.faults["tls-restore-failed"] += 1
            else:
                self.restored.append(i)
            self.count("rogue-restored")
        elif self.rogue_end is None and now >= self.next_rogue:
            self.next_rogue = now + self.rng.uniform(*self.ROGUE_EVERY)
            cand = self._candidates()
            if cand:
                i = self.rng.choice(cand)
                self.run.log(f"rogue certificate on {self.c.witnesses[i]['name']}")
                if not inject_rogue(self.c, i):
                    self.run.faults["tls-rogue-start-failed"] += 1
                self.rogue_since[i] = now
                self.rogue_end = (now + self.rng.uniform(*self.ROGUE_FOR), i)
                self.run.faults["tls-rogue-certificate"] += 1
                self.count("rogue-injected")

    def _answers(self, i: int, timeout: float) -> None:
        """A verifying client asks process ``i`` for its info (a desk or an auditor: for its own ready path);
        raises if it is down to that client."""
        from sigil import server
        w = self.c.witnesses[i]
        if w.get("role") in ("desk", "auditor"):
            ctx = server.tls_client_context(self.c.tls.ca_file)
            with urllib.request.urlopen(self.c.url(i) + w["ready_path"], timeout=timeout, context=ctx) as r:
                r.read()
            return
        server.RemoteWitness(self.c.url(i), timeout, cafile=self.c.tls.ca_file)

    def client_refuses_rogue(self, i: int) -> bool:
        """An honest client (trusting the cluster's CA only) asks the rogue witness for its info: it must be
        treated as down. A client that gets an answer completed a request to an untrusted certificate."""
        self.count("client-probe-of-rogue")
        try:
            self._answers(i, 3)
        except Exception:  # noqa: BLE001 - Unreachable: the witness is down to this client
            self.count("client-refused-rogue")
            return True
        self.ledger.client_accepted.append(self.c.witnesses[i]["name"])
        return False

    # -------------------------------------------------------------- healing

    def heal_begin(self) -> None:
        for i in sorted(self.c.rogue):
            if i in self.c.retired:   # retired for good: it is not restarted, whatever certificate it holds
                self.c.rogue.discard(i)
                continue
            if not restore_good(self.c, i):
                self.run.liveness.append({"kind": "tls-rogue-did-not-rejoin", "process": self.c.witnesses[i]["name"]})
            else:
                self.restored.append(i)
        self.rogue_end = None

    def heal_end(self) -> None:
        # A witness that held a rogue certificate rejoins once it has its good one back: a client that trusts the
        # cluster's CA reaches it through every one of its proxies.
        for i in sorted(set(self.restored)):
            w = self.c.witnesses[i]
            if w.get("role") == "standby" or i in self.c.retired:
                continue
            ok, err = False, None
            deadline = time.monotonic() + 30
            while time.monotonic() < deadline and not ok:
                try:
                    self._answers(i, 5)
                    ok = True
                except Exception as e:  # noqa: BLE001
                    err = repr(e)
                    time.sleep(0.5)
            self.count("rejoined" if ok else "not-rejoined")
            if not ok:
                self.run.liveness.append({"kind": "tls-rogue-did-not-rejoin", "process": w["name"], "error": err})

    def check(self) -> list:
        return self.ledger.check(self.c) + self.tap_failures()

    def summary(self) -> dict:
        served = {}
        for p in self.c.all_proxies():
            for label, n in p.served_by_cert.items():
                served[label] = served.get(label, 0) + n
        return {**self.stats, "requests_served_by_certificate": served,
                "handshakes_refused": sum(p.stats.get("handshake-failed", 0) for p in self.c.all_proxies()),
                "rogue_ever": sorted(self.c.witnesses[i]["name"] for i in self.c.rogue_ever)}
