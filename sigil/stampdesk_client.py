"""Buying stamps from stamp desks (docs/design/PAID_STAMPS.md section 6; docs/WIRE.md "Stamp desk").

``buy_stamps`` is what ``sigil.cli buy-stamps`` runs. For each stamp-selling witness of a constellation that
advertises a desk it makes an order: blind fresh serials, get a signed quote, pay the quoted address with an
ordinary Sigil payment, hand the payment and the blinded values to the desk, unblind what comes back. Every
step is written to the wallet (``Wallet.stamp_orders``) before the next request leaves, so a crash or a lost
reply is resumed by running the command again: the same ``purchase_id`` gets the same signatures and the
desk never charges twice.

Nothing the desk says is trusted beyond what it can prove. Which desk it is comes from the witness, and the
witness must be a member of the charter of the constellation the stamps are bought for (``advert_problem``). The
stamp public key is the witness's (from its ``/v0/info``), never the desk's; the quote is checked against the desk key the witness advertises and against
the advertised price; a signature that does not make a valid stamp is an error.
"""

import json
import secrets
from urllib.parse import urlsplit

from . import model
from .desk import ORDERS_MEMO, REFUND_MARK, REFUND_TAG, refund_payload, verify_quote
from .encoding import digest
from .ratelimit import is_loopback
from .server import _MALFORMED_JSON, MAX_RESPONSE, REPLY_DEADLINE, RemoteWitness, Unreachable, _parse
from .stamps import blind, parse_hex, unblind, verify_stamp
from .validate import Dossier, InvalidDossier
from .wallet import SealFailed

_ORDER_KEYS = ("desk", "witness", "count", "starter", "purchase_id", "serials", "rs", "blinded", "quote",
               "payment_tid", "ref", "refs", "state")


PAY_MARGIN = 60   # seconds a quote must still be valid when the buyer starts paying
MAX_PAYMENT_ORDERS = 100   # orders (outputs) paid by one transition; the validator allows 256 outputs with the change


class DeskRefusal(Exception):
    """A desk's error reply."""

    def __init__(self, status: int, kind: str, message: str, retryable: bool = False, retry_after: int | None = None):
        super().__init__(message)
        self.status, self.kind, self.retryable, self.retry_after = status, kind, retryable, retry_after


def cleartext_off_machine(url: str) -> bool:
    """Does a desk at ``url`` get our requests unencrypted over a network? (plain http, not a loopback host)"""
    parts = urlsplit(url)
    return parts.scheme == "http" and not is_loopback(parts.hostname or "")


class DeskClient(RemoteWitness):
    """HTTP client of one desk, with the witness client's limits (caps, deadlines, no redirects)."""

    admin_methods = ()
    max_response = MAX_RESPONSE

    def __init__(self, url: str, timeout: float = 10.0, *, cafile: str | None = None):
        self.url, self.timeout, self.cafile = url.rstrip("/"), timeout, cafile
        self.admin_token = self.admin_url = None

    def __repr__(self):
        return f"DeskClient({self.url})"

    def info(self) -> dict:
        info = self._get("desk/info")
        if not isinstance(info, dict):
            raise self._malformed("desk info")
        return info

    def call(self, method: str, body: dict):
        data = json.dumps(body).encode()
        return self._request("POST", f"/v0/desk/{method}", data, {"Content-Type": "application/json"}, method,
                             self.max_response, REPLY_DEADLINE * self.timeout)

    def _error(self, e, get: bool = False):
        try:
            err = _parse(e.body)
        except _MALFORMED_JSON:
            err = None
        if not isinstance(err, dict):
            raise Unreachable(f"{self.url}: HTTP {e.status}") from e
        msg = err.get("message") if isinstance(err.get("message"), str) else "rejected"
        ra = err.get("retry_after")
        raise DeskRefusal(e.status, str(err.get("error")), msg, err.get("retryable") is True,
                          ra if isinstance(ra, int) and not isinstance(ra, bool) else None) from e


class Target:
    """One stamp-selling witness of the constellation, its advertised desk and a client for it."""

    def __init__(self, witness, client: DeskClient, info: dict):
        self.witness, self.client, self.info = witness, client, info

    @property
    def pk(self) -> str:
        return self.witness.pk


class Buyer:
    """One run of ``buy-stamps``: the orders (one per desk and batch) and the one payment that pays them.

    The run goes through phases, each durable before the next side effect (PAID_STAMPS section 9):
    **settle** what earlier runs recorded (a payment is never made twice), **plan** new orders, **quote**
    every order at its desk (no money moves), **pay** all quoted orders of one asset with ONE transition that
    has one output per order, then **deliver**: each desk is shown the payment and verifies only its own
    output, so a desk that is down or refuses leaves only its own order unfinished.
    """

    def __init__(self, wallet, save, *, max_price: int | None = None, change_home: str | None = None,
                 exact: bool = False, timeout: float = 10.0, allow_unsigned_desk: bool = False,
                 require_fresh_desk: bool = False, allow_stale_desk: bool = False,
                 allow_insecure_starter: bool = False, require_signed_desk: bool = False):
        self.w, self.save = wallet, save
        self.require_signed_desk = require_signed_desk
        self.warnings: list[str] = []
        self.allow_insecure_starter = allow_insecure_starter
        self.allow_unsigned_desk = allow_unsigned_desk
        self.require_fresh_desk, self.allow_stale_desk = require_fresh_desk, allow_stale_desk
        self.stale: dict[str, str] = {}     # witness pk -> why nothing new is paid to its desk in this run
        self.max_price, self.change_home, self.exact, self.timeout = max_price, change_home, exact, timeout
        self.trusted: dict[str, set] = {}   # witness pk -> constellations its desk trusts
        self.spent: dict[str, int] = {}
        self.orders: list[dict] = []
        self.payments: list[dict] = []
        self.errors: list[dict] = []
        self.skipped: list[dict] = []
        self.targets: dict[str, Target] = {}
        self.held_back: set[str] = set()    # payments not to show to a desk in this run (pending, or failed to seal)

    # ------------------------------------------------------------------ helpers

    def _error(self, witness, message: str, **extra) -> None:
        self.errors.append({"witness": witness.pk, "error": message, **extra})

    def advert_problem(self, witness, cid: str | None = None) -> str | None:
        """Why this witness's desk advertisement may not be believed for ``cid``, or ``None`` (``sigil.advert``).

        The authority for a desk is the charter of the constellation whose stamps are bought (``cid``; without it,
        the one the witness names): the witness must say it is a member of it, with a key its current charter
        names. Whatever answers at a member's
        address may otherwise be a member of a constellation of its own, whose charter the wallet knows from
        some dossier and whose advertisement is signed, with a desk that takes the money.

        A signature, if there is one, must verify under the witness key: a bad signature is never excused by the
        transport, so a forged or replayed advertisement cannot be downgraded to "unsigned". An advertisement
        without a signature (a witness from before ``desk_auth``) is taken only over https, on loopback, or with
        ``allow_unsigned_desk`` (elsewhere a path attacker could simply strip the signature), with a warning, and
        not at all with ``require_signed_desk``."""
        problem = getattr(witness, "desk_problem", None)
        if problem is None:
            return None   # an in-process witness object: no network between us
        why = problem(int(self.w.clock()))
        if why is not None and why != "unsigned":
            return why
        unsigned = None
        if why == "unsigned":
            if self.require_signed_desk:
                return "the desk advertisement is unsigned, and --require-signed-desk takes no such desk"
            if self.allow_unsigned_desk or witness.unsigned_ok:
                unsigned = (f"the desk advertisement of witness {witness.pk[:12]} is not signed: nothing but the "
                            "connection says that the desk is the witness's (--require-signed-desk refuses it)")
            else:
                return ("the desk advertisement is unsigned and arrived over plain http from a non-loopback address, "
                        "where anyone on the path could have written it; use https or --allow-unsigned-desk")
        want = cid if cid is not None else witness.info_cid
        charter = self.w.network.registry.latest(want) if want is not None else None
        if charter is None or witness.info_cid != want or witness.pk not in charter.get("witnesses", ()):
            return ("the witness is not a member of the charter of the constellation asked for (it names another one, "
                    "or the charter does not list its key); its desk advertisement is not vouched for")
        if unsigned is not None:
            self.warnings.append(unsigned)
        return None

    def stale_problem(self, witness) -> str | None:
        """Challenge the witness with a nonce (``sigil.advert``): why its advertisement cannot be taken as
        current, so nothing new may be paid on it, or ``None``.

        An answer that does not verify is never excused. No answer (an older witness, a stripped or a replayed
        reply, an unreachable endpoint) matters for a witness whose signed advertisement says it answers
        (``sigil.advert.declares_fresh``) or that has answered before, unless the operator allows it
        (``allow_stale_desk``), and for every witness with ``require_fresh_desk``."""
        challenge = getattr(witness, "challenge_desk", None)
        if challenge is None:
            return None   # an in-process witness object: no network between us
        declared = witness.declares_fresh()      # the advertisement first read ...

        def must_answer() -> bool:
            if self.require_fresh_desk:
                return True
            known = declared or witness.declares_fresh() or witness.pk in self.w.desk_fresh_seen  # ... or now held
            return known and not self.allow_stale_desk
        unconfirmed = ("cannot confirm the desk advertisement is current: {}; nothing new was paid "
                       "(--allow-stale-desk accepts the witness's 300 s signature alone)")
        if witness.desk_auth is None:
            return unconfirmed.format("it is unsigned") if must_answer() else None
        try:
            why = challenge()
        except Unreachable as e:
            return unconfirmed.format(e) if must_answer() else None
        if why is None:
            if witness.pk not in self.w.desk_fresh_seen:
                self.w.desk_fresh_seen.add(witness.pk)
                self.save()
            return None
        if why == "unanswered":
            return unconfirmed.format("the witness did not sign our nonce") if must_answer() else None
        return why

    def _check_desk(self, witness, client: DeskClient) -> dict:
        """The desk's own description, cross-checked against what the witness advertises."""
        adv = witness.desk
        info = client.info()
        key = witness.stamps.public
        ok = (info.get("pk") == adv["pk"] and info.get("witness_pk") == witness.pk
              and info.get("price") == {"asset": adv["asset"], "amount": adv["amount"]}
              and info.get("max_batch") == adv["max_batch"]
              and info.get("stamp_key") == {"n": format(key["n"], "x"), "e": format(key["e"], "x")})
        if not ok:
            raise Unreachable(f"{client.url}: the desk's description does not match its witness's advertisement")
        trusted = info.get("trusted")
        self.trusted[witness.pk] = set(trusted) if isinstance(trusted, list) else set()
        self.targets[witness.pk] = Target(witness, client, info)
        return info

    def _new_order(self, witness, count: int, starter: bool) -> dict:
        public = witness.stamps.public
        serials = [secrets.token_hex(16) for _ in range(count)]
        pairs = [blind(public, s) for s in serials]
        order = {"desk": witness.desk["url"], "witness": witness.pk, "count": count, "starter": starter,
                 "purchase_id": secrets.token_hex(32), "serials": serials,
                 "rs": [format(r, "x") for _b, r in pairs], "blinded": [format(b, "x") for b, _r in pairs],
                 "quote": None, "payment_tid": None, "ref": None, "refs": None, "state": "created"}
        self.w.stamp_orders[order["purchase_id"]] = order
        self.save()
        return order

    def _drop(self, order) -> None:
        self.w.stamp_orders.pop(order["purchase_id"], None)
        self.save()

    def _forget_refund_key(self, order: dict) -> None:
        """Drop an order's refund key once nothing can be refunded on it (not paid after all, or finished)."""
        pk = order.pop("refund_key", None)
        if pk is not None:
            self.w.keys.pop(pk, None)
            self.w.seeds.pop(pk, None)

    def _unfinished(self, tid: str) -> bool:
        """Does an order other than a finished one still need payment ``tid``'s history?"""
        return any(o.get("payment_tid") == tid and o.get("state") != "done" and "serials" in o
                   for o in self.w.stamp_orders.values())

    def _finish(self, witness, order: dict, signatures) -> int:
        public = witness.stamps.public
        sigs = signatures if isinstance(signatures, list) else None
        if sigs is None or len(sigs) != order["count"]:
            raise ValueError("the desk returned the wrong number of signatures")
        stamps = []
        for serial, r, sig in zip(order["serials"], order["rs"], sigs):
            try:
                value = parse_hex(sig)
            except (TypeError, ValueError):
                raise ValueError("the desk returned an invalid blind signature") from None
            stamp = {"serial": serial, "sig": format(unblind(public, value, int(r, 16)), "x")}
            if not verify_stamp(public, stamp):
                raise ValueError("the desk returned an invalid blind signature")
            stamps.append(stamp)
        self.w.stamps.setdefault(witness.pk, []).extend(stamps)
        tid = order["payment_tid"]
        spent = order["quote"]["amount"] if order["quote"] else 0
        asset = order["quote"]["asset"] if order["quote"] else None
        summary = {"desk": order["desk"], "witness": order["witness"], "count": order["count"], "state": "done",
                   "starter": order["starter"], "payment_tid": tid, "purchase_id": order["purchase_id"]}
        self.w.stamp_orders[order["purchase_id"]] = summary
        self._forget_refund_key(order)
        release = tid is not None and not self._unfinished(tid)
        if release:
            # The payment's history is kept (``completed``) until every desk it pays has delivered: the
            # other desks are shown the same dossier.
            if tid in self.w.completed:
                self.w.completed.remove(tid)
            self.w.outgoing_payments.discard(tid)
        self.save()  # the stamps are money: durable before anything else
        if release:
            self.w.prune()
            self.save()
        if asset is not None:
            self.spent[asset] = self.spent.get(asset, 0) + spent
        self.orders.append({**summary, "spent": spent})
        return len(stamps)

    # ------------------------------------------------------------------ steps

    def _starter(self, t: Target, order) -> int:
        reply = t.client.call("starter", {"blinded": order["blinded"]})
        if not isinstance(reply, dict):
            raise ValueError("malformed starter reply")
        return self._finish(t.witness, order, reply.get("signatures"))

    def _quote(self, t: Target, order) -> None:
        witness, client = t.witness, t.client
        q = client.call("quote", {"purchase_id": order["purchase_id"], "count": order["count"]})
        adv = witness.desk
        if not (isinstance(q, dict) and verify_quote(q, adv["pk"]) and q.get("purchase_id") == order["purchase_id"]
                and q.get("count") == order["count"] and q.get("asset") == adv["asset"]
                and q.get("amount") == order["count"] * adv["amount"]
                and isinstance(q.get("expires"), int) and isinstance(q.get("address"), dict)):
            raise ValueError("the desk's quote does not match the order or the advertised price")
        if q["address"].get("home") is None or not self.w.policy.trusts(q["address"]["home"]):
            raise ValueError("the quote's payment address is at a constellation this wallet does not trust")
        order["quote"], order["state"] = q, "quoted"
        record = getattr(witness, "advert_record", None)
        if record is not None:     # evidence of who was paid and on what terms (``sigil.desk_evidence``)
            order["advert"] = record()
        self.save()

    def _vet(self, t: Target, order) -> bool:
        """DESK-10: an order with a quote goes only to the desk that signed it."""
        if order["quote"] is None or verify_quote(order["quote"], t.witness.desk["pk"]):
            return True
        # The desk advertised now is not the one that quoted this order (the advert changed since).
        # Its payment and blinded values go to the desk that quoted it, never to another: a
        # stranger could front-run the purchase with blinded values of its own.
        if order["payment_tid"] is None:
            self._drop(order)
        self._error(t.witness, "the desk now advertised did not sign this order's quote; nothing was sent to it"
                    + ("" if order["payment_tid"] is None else " (the order is kept: restore the advertised desk key)"),
                    purchase_id=order["purchase_id"], paid=order["payment_tid"] is not None)
        return False

    # -- payments

    def _history_problem(self, t: Target, refs: list, payment_home: str) -> str | None:
        """Why the desk would refuse the coins of ``refs`` for their history, before anything is paid.

        The desk verifies the whole dossier with its own trust policy: every coin the payment consumed,
        at any depth, must live at a constellation the desk trusts, or it refuses and the payer's coin
        is stuck at an address only the desk can spend. The desk advertises its trusted set in its
        ``info``, so the whole ancestry is checked against it here, not just the coin spent (PAID_STAMPS 4.3).
        """
        w = self.w
        ok = set(self.trusted.get(t.pk, ())) | {payment_home}
        history = w.dossier.ancestry([r["tx"] for r in refs])
        homes = {w.dossier.output(r)["home"] for r in refs}
        for tx in history.transitions.values():
            for r in tx["body"]["inputs"]:
                homes.add(w.dossier.output(r)["home"])
        bad = sorted(h for h in homes if h not in ok)
        if bad:
            return (f"the desk does not trust {bad[0][:12]}, where a coin in the history of the coin you would pay "
                    "with lives; nothing was paid (the desk operator can add it with --trust)")
        return None

    def _split(self, asset: str, amount: int) -> list:
        """A coin of exactly ``amount``: split one with a transition to ourselves (no desk involved)."""
        w = self.w
        w.release_expired_pledges()
        for h in w.holdings.values():
            if h["parcel"]["asset"] == asset and h["parcel"]["amount"] == amount and h["sigil"] not in w.pledged:
                return [h["ref"]]
        mine = w.address(self.change_home)
        refs, outputs = w.payment_outputs_many(asset, [(mine, amount)], change_home=self.change_home)
        self.save()
        tid = w.transact(refs, outputs)
        self.save()
        return [model.ref(tid, 0)]

    def _pay_ready(self, ready: list) -> None:
        """Pay every quoted, unpaid order in ``ready`` (``(target, order)`` pairs): one transition per asset."""
        w = self.w
        now, bought, ok = int(w.clock()), {}, []
        for t, order in ready:
            q = order["quote"]
            if now + PAY_MARGIN >= q["expires"]:
                # A payment sealed just before the deadline can still reach the desk after it: the desk grants
                # a grace period, but a desk of another build may not, and the coin would be stuck.
                self._drop(order)
                self._error(t.witness, "quote expired, or too close to expiring, to pay safely; nothing was paid", paid=False)
                continue
            if self.max_price is not None and bought.get(t.pk, 0) + q["amount"] > self.max_price:
                self._drop(order)
                self._error(t.witness, f"{q['amount']} exceeds --max-price; nothing was paid", paid=False)
                continue
            bought[t.pk] = bought.get(t.pk, 0) + q["amount"]
            ok.append((t, order))
        by_asset: dict[str, list] = {}
        for t, order in ok:
            by_asset.setdefault(order["quote"]["asset"], []).append((t, order))
        for asset, items in by_asset.items():
            for i in range(0, len(items), MAX_PAYMENT_ORDERS):
                self._pay_group(asset, items[i:i + MAX_PAYMENT_ORDERS])

    def _pay_group(self, asset: str, items: list) -> None:
        """ONE transition paying every order of ``items``: output ``i`` pays order ``i`` (PAID_STAMPS 9).

        Write-ahead order: each order records the transaction ID and its output **and the wallet is saved,
        pledge included, before any witness sees the transition**; a crash anywhere after that is repaired
        by ``_payment_status`` (reseal or settle), never by paying again.
        """
        w, items = self.w, list(items)
        while items:
            pays = [(o["quote"]["address"], o["quote"]["amount"]) for _t, o in items]
            try:
                refs = self._split(asset, sum(a for _x, a in pays)) if self.exact else None
                w.release_expired_pledges()
                refs, outputs = w.payment_outputs_many(asset, pays, refs=refs, change_home=self.change_home)
            except ValueError as e:
                for t, o in items:
                    self._error(t.witness, f"cannot pay: {e}; nothing was paid", purchase_id=o["purchase_id"], paid=False)
                    self._drop(o)
                return
            refused = []
            for t, o in items:
                problem = self._history_problem(t, refs, o["quote"]["address"]["home"])
                if problem:
                    self._error(t.witness, problem, purchase_id=o["purchase_id"], paid=False)
                    self._drop(o)
                    refused.append((t, o))
            if not refused:
                break
            items = [x for x in items if x not in refused]  # pay the desks that accept this history
        else:
            return
        # The payment commits to every order's blinded values (memo), so a purchase seen on the wire cannot be
        # sold again with someone else's values (PAID_STAMPS 15.5).
        # ... and to a fresh refund key per order (15.6), so only this wallet can say where a refund goes. An older
        # desk reads only the first entries (one per output) and ignores what follows the mark.
        for _t, o in items:
            o["refund_key"] = w.fresh_key().pk
        commitments = ([digest("desk-blinded", o["blinded"]) for _t, o in items] + [REFUND_MARK]
                       + [digest("desk-refund-key", o["refund_key"]) for _t, o in items])
        header, body, tid = w.prepare(refs, outputs, ORDERS_MEMO + digest("desk-orders", commitments))
        for i, (_t, o) in enumerate(items):
            o["payment_tid"], o["ref"], o["commitments"] = tid, model.ref(tid, i), commitments
        w.outgoing_payments.add(tid)
        try:
            unlocks = w.authorise(header, body)
        except ValueError as e:
            for t, o in items:
                o["payment_tid"] = o["ref"] = o["commitments"] = None
                self._forget_refund_key(o)
                self._error(t.witness, f"payment not authorised: {e}", purchase_id=o["purchase_id"], paid=False)
            w.outgoing_payments.discard(tid)
            return
        self.save()  # the orders, the pledge and the transaction ID are durable before any witness sees it
        try:
            w.seal(header, body, unlocks)
        except SealFailed as e:
            for s, _g in header["inputs"]:
                w.unpledge_if_unbound(s)
            self.save()
            self.held_back.add(tid)
            for t, o in items:
                self._error(t.witness, f"payment did not complete: {e}", purchase_id=o["purchase_id"], paid=False)
            return
        w.finalise(header, body, unlocks)
        w.completed.append(tid)
        for _t, o in items:
            o["state"] = "paid"
        self.save()
        self.payments.append({"tid": tid, "asset": asset, "amount": sum(a for _x, a in pays),
                              "outputs": len(items), "witnesses": [t.pk for t, _o in items]})

    def _payment_status(self, tid: str) -> str:
        """``paid``, ``pending`` (still being settled) or ``dead`` for a recorded payment."""
        w = self.w
        if tid in w.pending:
            w._reseal(tid)
            if tid in w.pending:
                w.release_expired_pledges()
            self.save()
        if tid in w.completed or (tid in w.dossier.transitions and tid not in w.pending):
            return "paid"
        return "pending" if tid in w.pending else "dead"

    def _settle(self, orders: list) -> None:
        """Decide, once per recorded payment, whether its orders are paid, still settling or dead."""
        for tid in dict.fromkeys(o["payment_tid"] for _t, o in orders if o["payment_tid"] is not None):
            group = [(t, o) for t, o in orders if o["payment_tid"] == tid]
            status = self._payment_status(tid)
            if status == "pending":
                self.held_back.add(tid)
                for t, o in group:
                    self._error(t.witness, "payment is still being settled; run again later", purchase_id=o["purchase_id"], paid=True)
            elif status == "dead":
                for _t, o in group:
                    o["payment_tid"] = o["ref"] = o["refs"] = o["commitments"] = None
                    self._forget_refund_key(o)
                    o["state"] = "quoted"
                self.save()
            else:
                for _t, o in group:
                    o["state"] = "paid"

    # -- delivery

    def _deliver(self, t: Target, order, payment_json: dict) -> int:
        reply = t.client.call("purchase", {"purchase_id": order["purchase_id"],
                                           "payment": {"dossier": payment_json, "refs": [order["ref"]]},
                                           "blinded": order["blinded"],
                                           **({"commitments": order["commitments"]} if order.get("commitments") else {})})
        if not isinstance(reply, dict):
            raise ValueError("malformed purchase reply")
        return self._finish(t.witness, order, reply.get("signatures"))

    def _deliver_all(self, orders: list, served: dict) -> None:
        """Show each desk the payment of its order. A failure ends only that order's delivery."""
        dossiers: dict[str, dict] = {}
        for t, order in orders:
            tid = order["payment_tid"]
            if tid is None or tid in self.held_back or order.get("state") == "done":
                continue
            try:
                if tid not in dossiers:
                    dossiers[tid] = json.loads(self.w.dossier.ancestry([tid]).to_json())
                served[t.pk] = served.get(t.pk, 0) + self._deliver(t, order, dossiers[tid])
            except DeskRefusal as e:
                stuck = e.status == 403 and "quote expired" in str(e)
                self._error(t.witness, str(e), status=e.status, retryable=e.retryable, retry_after=e.retry_after,
                            purchase_id=order["purchase_id"], paid=True, **({"stuck": True} if stuck else {}))
            except (Unreachable, ValueError) as e:
                self._error(t.witness, str(e), purchase_id=order["purchase_id"], paid=True, retryable=True)

    # ------------------------------------------------------------------ refunds

    def refund(self, purchase_id: str | None = None) -> list:
        """Ask the desk to give back the payment of each paid, undelivered order (PAID_STAMPS section 15).

        The order records the refund address before the request leaves (``refund_address``), so a lost reply
        is repeated with the same address and the desk answers with the same payment. The payment received
        is deep-confirmed like any other. An order the desk already delivered is not refunded: run
        ``buy-stamps --resume`` to receive its stamps. Returns one dict per order tried."""
        w, out = self.w, []
        live = [(self.targets[o["witness"]], o) for o in list(w.stamp_orders.values())
                if o.get("witness") in self.targets and o.get("state") != "done" and "serials" in o
                and not o["starter"] and o.get("payment_tid") is not None
                and (purchase_id is None or o["purchase_id"] == purchase_id)]
        self._settle(live)
        for t, order in live:
            if order["state"] != "paid":
                continue
            result = {"purchase_id": order["purchase_id"], "witness": t.pk, "refunded": False}
            out.append(result)
            try:
                if order.get("refund_address") is None:
                    home = self._refund_home(t, order)
                    order["refund_address"] = w.address(home)
                    self.save()   # the key and the address are durable before the address leaves
                tid = order["payment_tid"]
                payment = {"dossier": json.loads(w.dossier.ancestry([tid]).to_json()), "refs": [order["ref"]]}
                reply = t.client.call("refund", {"purchase_id": order["purchase_id"], "blinded": order["blinded"],
                                                 "address": order["refund_address"], "payment": payment,
                                                 **({"commitments": order["commitments"]} if order.get("commitments") else {}),
                                                 **self._refund_signature(order)})
                self._take_refund(t, order, reply)
                result["refunded"] = True
            except DeskRefusal as e:
                if e.status == 400 and order.get("refund_address") is not None:
                    # A 400 is answered before the desk binds anything (``Desk.refund`` validates the address
                    # first), so the address recorded for this request was never bound: forget it, and a retry
                    # (perhaps with another ``--change-home``) is not stuck with it. Any other refusal (409: the
                    # desk bound another address) keeps the record, as the first address bound is the only one.
                    # (A path attacker can forge a 400 over plain http after the desk did bind it, so the address is
                    # kept aside: if the desk then says it is refunding to another address, it is asked for again.)
                    order.setdefault("refund_earlier", []).append(order["refund_address"])
                    order["refund_address"] = None
                    self.save()
                elif e.status == 409 and "another address" in str(e) and order.get("refund_earlier"):
                    order["refund_address"] = order["refund_earlier"].pop()
                    self.save()
                self._error(t.witness, str(e), status=e.status, retryable=e.retryable, retry_after=e.retry_after,
                            purchase_id=order["purchase_id"], paid=True)
            except (Unreachable, ValueError, InvalidDossier) as e:
                self._error(t.witness, str(e), purchase_id=order["purchase_id"], paid=True, retryable=True)
        return out

    def _refund_signature(self, order: dict) -> dict:
        """``refund_key`` and ``refund_sig`` for an order whose payment committed to a refund key (15.6)."""
        pk = order.get("refund_key")
        if pk is None or pk not in self.w.keys:
            return {}
        payload = refund_payload(order["quote"]["desk"], order["purchase_id"],
                                 digest("desk-blinded", order["blinded"]), order["refund_address"])
        return {"refund_key": pk, "refund_sig": self.w.keys[pk].sign(REFUND_TAG, payload)}

    def _refund_home(self, t: Target, order: dict) -> str:
        """The constellation for this order's refund address: one the desk trusts (it refuses any other, 400) and
        this wallet trusts (or it could not take the refund). ``change_home`` if given, else the wallet's own home
        when acceptable, else the home the order was paid at, else the first acceptable one the desk advertises.
        Raises ``ValueError`` before anything is sent when there is none."""
        w = self.w
        theirs = self.trusted.get(t.pk, set())
        ok = lambda h: h in theirs and w.policy.trusts(h)  # noqa: E731
        if self.change_home is not None:
            if not ok(self.change_home):
                raise ValueError(f"--change-home {self.change_home[:12]} is not a constellation both this desk and this "
                                 "wallet trust; the desk would refuse the refund address, nothing was sent")
            return self.change_home
        if ok(w.home):
            return w.home
        paid_at = (order.get("quote") or {}).get("address", {}).get("home")
        if paid_at and ok(paid_at):
            return paid_at
        for h in sorted(theirs):
            if ok(h):
                return h
        raise ValueError("no refund address is possible: the desk trusts no constellation this wallet trusts "
                         "(nothing was sent); trust one of its constellations or ask the operator to trust yours")

    def _take_refund(self, t: Target, order: dict, reply) -> None:
        w = self.w
        pay = reply.get("refund") if isinstance(reply, dict) else None
        if not (isinstance(pay, dict) and isinstance(pay.get("refs"), list) and len(pay["refs"]) == 1
                and isinstance(pay.get("dossier"), dict)):
            raise ValueError("malformed refund reply")
        ref = pay["refs"][0]
        dossier = Dossier.from_json(json.dumps(pay["dossier"]), w.policy.limits)
        parcel = dossier.output(ref)
        quote = order["quote"] or {}
        if not (model.sigil_of(parcel) == model.sigil_of(order["refund_address"]) and parcel["amount"] == quote.get("amount")
                and parcel["asset"] == quote.get("asset")):
            raise ValueError("the refund does not match the payment it returns")
        w.receive(dossier, [ref], deep=True)
        tid = order["payment_tid"]
        summary = {"desk": order["desk"], "witness": order["witness"], "count": order["count"], "state": "done",
                   "refunded": True, "starter": False, "payment_tid": tid, "purchase_id": order["purchase_id"]}
        w.stamp_orders[order["purchase_id"]] = summary
        self._forget_refund_key(order)
        if tid is not None and not self._unfinished(tid):
            if tid in w.completed:
                w.completed.remove(tid)
            w.outgoing_payments.discard(tid)
        self.save()   # the money is back: durable before anything else
        w.prune()
        self.save()
        self.orders.append({**summary, "spent": 0, "refunded_amount": parcel["amount"]})

    # ------------------------------------------------------------------ a whole run

    def starter(self, count: int) -> dict:
        """The free allowance: independent per desk, nothing is paid."""
        got: dict[str, int] = {}
        for pk, t in self.targets.items():
            if pk in self.stale:
                self._error(t.witness, self.stale[pk], paid=False)
                continue
            served = 0
            for order in [o for o in list(self.w.stamp_orders.values())
                          if o.get("witness") == pk and o.get("state") != "done" and "serials" in o and o["starter"]]:
                if order["state"] == "created":
                    self._drop(order)  # a lost starter reply cannot be told from a refusal: its allowance is gone
            if not self.allow_insecure_starter and cleartext_off_machine(t.client.url):
                # Nothing but the connection says whose a starter request is, so anyone on the path could swap in
                # blinded values of their own and take the stamps (PAID_STAMPS 15.7).
                self._error(t.witness, "no starter allowance is asked for over plain http from a non-loopback desk "
                            "(anyone on the path could take it): use an https desk or --allow-insecure-starter",
                            paid=False)
                continue
            if cleartext_off_machine(t.client.url):
                self.warnings.append(f"the starter request to {t.client.url} goes over plain http: anyone on the "
                                     "path can take the stamps (--allow-insecure-starter)")
            quota = (t.info.get("starter") or {}).get("count", 0)
            size = min(count, quota)
            while count - served > 0 and size > 0:
                order = self._new_order(t.witness, size, True)
                try:
                    n = self._starter(t, order)
                except DeskRefusal as e:
                    self._error(t.witness, str(e), status=e.status, retryable=e.retryable, retry_after=e.retry_after,
                                purchase_id=order["purchase_id"], paid=False)
                    break
                except (Unreachable, ValueError) as e:
                    self._error(t.witness, str(e), purchase_id=order["purchase_id"], paid=False, retryable=True)
                    break
                served += n
                size = min(count - served, size)
            got[pk] = served
        return got

    def run(self, count: int, *, resume_only: bool = False, top_up: bool = False) -> dict:
        """The paid flow over every target; returns the stamps delivered per witness."""
        w = self.w
        served: dict[str, int] = {pk: 0 for pk in self.targets}
        # 1. Unfinished orders of earlier runs (a starter order left in ``created`` is dropped: nothing to resume).
        live = []
        for o in list(w.stamp_orders.values()):
            if o.get("witness") in self.targets and o.get("state") != "done" and "serials" in o:
                if o["starter"]:
                    if o["state"] == "created":
                        self._drop(o)
                    continue
                if self._vet(self.targets[o["witness"]], o):
                    live.append((self.targets[o["witness"]], o))
        self._settle(live)
        # A quote too close to expiry is no longer worth paying; a paid order never is dropped.
        now = int(w.clock())
        stale = [(t, o) for t, o in live if o["payment_tid"] is None and o["quote"] is not None
                 and now + PAY_MARGIN >= o["quote"]["expires"]]
        for t, o in stale:
            self._drop(o)
            self._error(t.witness, "quote expired, or too close to expiring, to pay safely; nothing was paid", paid=False)
        live = [x for x in live if x not in stale]
        # Nothing new goes to a desk whose advertisement could not be confirmed current; paid orders still finish.
        for pk, why in self.stale.items():
            if pk in self.targets:
                self._error(self.targets[pk].witness, why, paid=False)
                for x in [x for x in live if x[0].pk == pk and x[1]["payment_tid"] is None]:
                    self._drop(x[1])
                    live.remove(x)
        # 2. Plan what is still missing: unfinished orders count toward ``count``, delivered or not.
        orders = list(live)
        if not resume_only:
            for pk, t in self.targets.items():
                if pk in self.stale:
                    continue
                have = sum(o["count"] for _t, o in live if _t.pk == pk)
                if top_up:
                    have += len(w.stamps.get(pk, ()))
                batch = t.witness.desk["max_batch"]
                missing = count - have
                while missing > 0:
                    size = min(missing, batch)
                    orders.append((t, self._new_order(t.witness, size, False)))
                    missing -= size
        # 3. Quote (no money moves). A desk that is down or refuses leaves its order unquoted: retried later.
        for t, o in orders:
            if o["quote"] is None:
                try:
                    self._quote(t, o)
                except DeskRefusal as e:
                    self._error(t.witness, str(e), status=e.status, retryable=e.retryable, retry_after=e.retry_after,
                                purchase_id=o["purchase_id"], paid=False)
                except Unreachable as e:
                    self._error(t.witness, str(e), purchase_id=o["purchase_id"], paid=False, retryable=True)
                except ValueError as e:  # the desk lied: a new order gets a new quote
                    self._error(t.witness, str(e), purchase_id=o["purchase_id"], paid=False, retryable=True)
                    self._drop(o)
        orders = [(t, o) for t, o in orders if o["purchase_id"] in w.stamp_orders]
        # 4. Pay, once per asset, then 5. deliver.
        try:
            self._pay_ready([(t, o) for t, o in orders if o["quote"] is not None and o["payment_tid"] is None])
        except SealFailed as e:  # a failure inside ``_split``'s own transition
            for t, o in orders:
                if o["payment_tid"] is None:
                    self._error(t.witness, f"payment did not complete: {e}", purchase_id=o["purchase_id"], paid=False)
        self._deliver_all(orders, served)
        return served


def _warned(b: "Buyer") -> dict:
    return {"desk_warnings": list(dict.fromkeys(b.warnings))} if b.warnings else {}


def _open_desks(b: "Buyer", wallet, cid: str, timeout: float, *, challenge: bool = False) -> None:
    """Fill ``b.targets`` with every stamp-selling witness of ``cid`` whose desk advertisement is believed and
    whose desk describes itself consistently; the others go to ``b.errors`` / ``b.skipped``."""
    for witness in wallet.network.all_witnesses(cid):
        refresh = getattr(witness, "refresh_desk", None)
        if refresh is not None and witness.advert_needs_refresh(int(wallet.clock())):
            try:
                refresh()   # the signature on an advertisement is short-lived: read it afresh when it is about to lapse
            except Unreachable:
                pass   # the advertisement held is judged as it stands (``advert_problem``): expired is an error, valid is used
        if challenge and witness.stamps is not None and witness.desk is not None:
            why = b.stale_problem(witness)
            if why is not None:
                b.stale[witness.pk] = why
        if witness.stamps is None:
            continue
        if witness.desk is None:
            b.skipped.append({"witness": witness.pk, "reason": "no stamp desk advertised"})
            continue
        problem = b.advert_problem(witness, cid)
        if problem is not None:
            b._error(witness, problem, paid=False)
            continue
        client = DeskClient(witness.desk["url"], timeout, cafile=getattr(witness, "cafile", None))
        try:
            b._check_desk(witness, client)
        except (Unreachable, DeskRefusal, ValueError) as e:
            b._error(witness, str(e), paid=False)


def refund_stamps(wallet, save, cid: str, *, purchase_id: str | None = None, timeout: float = 10.0,
                  allow_unsigned_desk: bool = False, change_home: str | None = None,
                  require_signed_desk: bool = False) -> dict:
    """Ask the desks of ``cid`` to refund every paid order that was not delivered (or just ``purchase_id``).

    ``change_home`` names the constellation of the refund address (default: the wallet's home if the desk trusts
    it, else one the desk advertises as trusted that the wallet trusts too)."""
    b = Buyer(wallet, save, timeout=timeout, allow_unsigned_desk=allow_unsigned_desk, change_home=change_home,
              require_signed_desk=require_signed_desk)
    _open_desks(b, wallet, cid, timeout)
    refunds = b.refund(purchase_id)
    return {"refunds": refunds, "orders": b.orders, "errors": b.errors, "skipped": b.skipped, **_warned(b)}


def buy_stamps(wallet, save, cid: str, count: int, *, max_price: int | None = None, starter: bool = False,
               exact: bool = False, change_home: str | None = None, resume_only: bool = False,
               timeout: float = 10.0, top_up: bool = False, allow_unsigned_desk: bool = False,
               require_fresh_desk: bool = False, allow_stale_desk: bool = False,
               allow_insecure_starter: bool = False, require_signed_desk: bool = False) -> dict:
    """Buy ``count`` stamps from each stamp-selling witness of ``cid`` through its desk.

    All desks are paid with ONE payment transition per asset (one output per desk and batch); ``top_up``
    makes ``count`` the number to hold per witness rather than the number to buy.
    """
    b = Buyer(wallet, save, max_price=max_price, change_home=change_home, exact=exact, timeout=timeout,
              allow_unsigned_desk=allow_unsigned_desk, require_fresh_desk=require_fresh_desk,
              allow_stale_desk=allow_stale_desk, allow_insecure_starter=allow_insecure_starter,
              require_signed_desk=require_signed_desk)
    # A resumed run pays quotes it left unpaid, so it confirms the advertisement too; paid orders only need delivery.
    unpaid = any(o.get("quote") is not None and o.get("payment_tid") is None and o.get("state") != "done"
                 for o in wallet.stamp_orders.values())
    _open_desks(b, wallet, cid, timeout, challenge=not resume_only or unpaid)
    got = b.starter(count) if starter else b.run(count, resume_only=resume_only, top_up=top_up)
    return {"stamps": {pk: len(v) for pk, v in wallet.stamps.items() if v}, "bought": got, "spent": b.spent,
            "payments": b.payments, "orders": b.orders, "errors": b.errors, "skipped": b.skipped, **_warned(b)}
