"""Buying stamps from stamp desks (docs/design/PAID_STAMPS.md section 6; docs/WIRE.md "Stamp desk").

``buy_stamps`` is what ``sigil.cli buy-stamps`` runs. For each stamp-selling witness of a constellation that
advertises a desk it makes an order: blind fresh serials, get a signed quote, pay the quoted address with an
ordinary Sigil payment, hand the payment and the blinded values to the desk, unblind what comes back. Every
step is written to the wallet (``Wallet.stamp_orders``) before the next request leaves, so a crash or a lost
reply is resumed by running the command again: the same ``purchase_id`` gets the same signatures and the
desk never charges twice.

Nothing the desk says is trusted beyond what it can prove. The stamp public key is the witness's (from its
``/v0/info``), never the desk's; the quote is checked against the desk key the witness advertises and against
the advertised price; a signature that does not make a valid stamp is an error.
"""

import json
import secrets

from . import model
from .desk import verify_quote
from .server import _MALFORMED_JSON, MAX_RESPONSE, REPLY_DEADLINE, RemoteWitness, Unreachable, _parse
from .stamps import blind, unblind, verify_stamp
from .wallet import SealFailed

_ORDER_KEYS = ("desk", "witness", "count", "starter", "purchase_id", "serials", "rs", "blinded", "quote",
               "payment_tid", "ref", "refs", "state")


PAY_MARGIN = 60   # seconds a quote must still be valid when the buyer starts paying


class DeskRefusal(Exception):
    """A desk's error reply."""

    def __init__(self, status: int, kind: str, message: str, retryable: bool = False, retry_after: int | None = None):
        super().__init__(message)
        self.status, self.kind, self.retryable, self.retry_after = status, kind, retryable, retry_after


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


class Buyer:
    def __init__(self, wallet, save, *, max_price: int | None = None, change_home: str | None = None,
                 exact: bool = False, timeout: float = 10.0):
        self.w, self.save = wallet, save
        self.max_price, self.change_home, self.exact, self.timeout = max_price, change_home, exact, timeout
        self.trusted: dict[str, set] = {}   # witness pk -> constellations its desk trusts
        self.spent: dict[str, int] = {}
        self.orders: list[dict] = []
        self.errors: list[dict] = []
        self.skipped: list[dict] = []

    # ------------------------------------------------------------------ helpers

    def _error(self, witness, message: str, **extra) -> None:
        self.errors.append({"witness": witness.pk, "error": message, **extra})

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

    def _finish(self, witness, order: dict, signatures) -> int:
        public = witness.stamps.public
        sigs = signatures if isinstance(signatures, list) else None
        if sigs is None or len(sigs) != order["count"]:
            raise ValueError("the desk returned the wrong number of signatures")
        stamps = []
        for serial, r, sig in zip(order["serials"], order["rs"], sigs):
            stamp = {"serial": serial, "sig": format(unblind(public, int(sig, 16), int(r, 16)), "x")}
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
        if tid is not None:
            if tid in self.w.completed:
                self.w.completed.remove(tid)
            self.w.outgoing_payments.discard(tid)
        self.save()  # the stamps are money: durable before anything else
        if tid is not None:
            self.w.prune()
            self.save()
        if asset is not None:
            self.spent[asset] = self.spent.get(asset, 0) + spent
        self.orders.append({**summary, "spent": spent})
        return len(stamps)

    def _cap_ok(self, witness, order_amount: int, bought_here: int) -> bool:
        cap = self.max_price
        return cap is None or bought_here + order_amount <= cap

    # ------------------------------------------------------------------ steps

    def _starter(self, witness, client, order) -> int:
        reply = client.call("starter", {"blinded": order["blinded"]})
        if not isinstance(reply, dict):
            raise ValueError("malformed starter reply")
        return self._finish(witness, order, reply.get("signatures"))

    def _quote(self, witness, client, order) -> None:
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
        self.save()

    def _pay(self, witness, order) -> None:
        w, q = self.w, order["quote"]
        refs = order.get("refs")
        if self.exact and refs is None:
            refs = self._split(q["asset"], q["amount"])
            order["refs"] = refs
            self.save()
        w.release_expired_pledges()
        refs, outputs = w.payment_outputs_many(q["asset"], [(q["address"], q["amount"])], refs=refs,
                                               change_home=self.change_home)
        self._check_history_trusted(witness, refs, q["address"]["home"])
        header, body, tid = w.prepare(refs, outputs)
        order["payment_tid"], order["ref"] = tid, model.ref(tid, 0)
        w.outgoing_payments.add(tid)
        unlocks = w.authorise(header, body)
        self.save()  # the order, the pledge and the transaction ID are durable before any witness sees it
        try:
            w.seal(header, body, unlocks)
        except SealFailed:
            for s, _g in header["inputs"]:
                w.unpledge_if_unbound(s)
            self.save()
            raise
        w.finalise(header, body, unlocks)
        w.completed.append(tid)
        order["state"] = "paid"
        self.save()

    def _check_history_trusted(self, witness, refs: list, payment_home: str) -> None:
        """Refuse, before paying, a payment the desk would refuse for the constellations in its history.

        The desk verifies the whole dossier with its own trust policy: every coin the payment consumed,
        at any depth, must live at a constellation the desk trusts, or it refuses and the payer's coin
        is stuck at an address only the desk can spend. The desk advertises its trusted set in its
        ``info``, so the whole ancestry is checked against it here, not just the coin spent (PAID_STAMPS 4.3).
        """
        w = self.w
        ok = set(self.trusted.get(witness.pk, ())) | {payment_home}
        history = w.dossier.ancestry([r["tx"] for r in refs])
        homes = {w.dossier.output(r)["home"] for r in refs}
        for tx in history.transitions.values():
            for r in tx["body"]["inputs"]:
                homes.add(w.dossier.output(r)["home"])
        bad = sorted(h for h in homes if h not in ok)
        if bad:
            raise ValueError(f"the desk does not trust {bad[0][:12]}, where a coin in the history of the coin you would pay "
                             "with lives; nothing was paid (the desk operator can add it with --trust)")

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

    def _payment_status(self, order) -> str:
        """``paid``, ``pending`` (still being settled) or ``dead`` for a recorded payment."""
        w, tid = self.w, order["payment_tid"]
        if tid in w.pending:
            w._reseal(tid)
            if tid in w.pending:
                w.release_expired_pledges()
            self.save()
        if tid in w.completed or (tid in w.dossier.transitions and tid not in w.pending):
            return "paid"
        return "pending" if tid in w.pending else "dead"

    def _deliver(self, witness, client, order) -> int:
        w, tid = self.w, order["payment_tid"]
        payment = {"dossier": json.loads(w.dossier.ancestry([tid]).to_json()), "refs": [order["ref"]]}
        reply = client.call("purchase", {"purchase_id": order["purchase_id"], "payment": payment,
                                         "blinded": order["blinded"]})
        if not isinstance(reply, dict):
            raise ValueError("malformed purchase reply")
        return self._finish(witness, order, reply.get("signatures"))

    # ------------------------------------------------------------------ one order

    def advance(self, witness, client, order, bought_here: int) -> int:
        """Run an order as far as it goes; returns the stamps it delivered. Errors are recorded, not raised."""
        w = self.w
        try:
            if order["starter"]:
                return self._starter(witness, client, order)
            if order["quote"] is not None and not verify_quote(order["quote"], witness.desk["pk"]):
                # The desk advertised now is not the one that quoted this order (the advert changed since).
                # Its payment and blinded values go to the desk that quoted it, never to another: a
                # stranger could front-run the purchase with blinded values of its own.
                if order["payment_tid"] is None:
                    self._drop(order)
                self._error(witness, "the desk now advertised did not sign this order's quote; nothing was sent to it"
                            + ("" if order["payment_tid"] is None else " (the order is kept: restore the advertised desk key)"),
                            purchase_id=order["purchase_id"], paid=order["payment_tid"] is not None)
                return 0
            if order["quote"] is None:
                self._quote(witness, client, order)
            if order["payment_tid"] is None:
                q = order["quote"]
                if int(w.clock()) + PAY_MARGIN >= q["expires"]:
                    # A payment sealed just before the deadline can still reach the desk after it, and the desk
                    # refuses an expired unpaid quote: the coin would be stuck at the desk's address.
                    self._drop(order)
                    self._error(witness, "quote expired, or too close to expiring, to pay safely; nothing was paid")
                    return 0
                if not self._cap_ok(witness, q["amount"], bought_here):
                    self._drop(order)
                    self._error(witness, f"{q['amount']} exceeds --max-price; nothing was paid")
                    return 0
                self._pay(witness, order)
            else:
                status = self._payment_status(order)
                if status == "pending":
                    self._error(witness, "payment is still being settled; run again later", purchase_id=order["purchase_id"])
                    return 0
                if status == "dead":
                    order["payment_tid"] = order["ref"] = order["refs"] = None
                    self.save()
                    return self.advance(witness, client, order, bought_here)
            return self._deliver(witness, client, order)
        except DeskRefusal as e:
            self._error(witness, str(e), status=e.status, retryable=e.retryable, retry_after=e.retry_after,
                        purchase_id=order["purchase_id"], paid=order["payment_tid"] is not None)
        except SealFailed as e:
            self._error(witness, f"payment did not complete: {e}", purchase_id=order["purchase_id"])
        except (Unreachable, ValueError) as e:
            self._error(witness, str(e), purchase_id=order["purchase_id"], paid=order["payment_tid"] is not None,
                        retryable=True)
        return 0

    def _drop(self, order) -> None:
        self.w.stamp_orders.pop(order["purchase_id"], None)
        self.save()


def buy_stamps(wallet, save, cid: str, count: int, *, max_price: int | None = None, starter: bool = False,
               exact: bool = False, change_home: str | None = None, resume_only: bool = False,
               timeout: float = 10.0) -> dict:
    """Buy ``count`` stamps from each stamp-selling witness of ``cid`` through its desk."""
    b = Buyer(wallet, save, max_price=max_price, change_home=change_home, exact=exact, timeout=timeout)
    got: dict[str, int] = {}
    for witness in wallet.network.all_witnesses(cid):
        if witness.stamps is None:
            continue
        if witness.desk is None:
            b.skipped.append({"witness": witness.pk, "reason": "no stamp desk advertised"})
            continue
        client = DeskClient(witness.desk["url"], timeout, cafile=getattr(witness, "cafile", None))
        try:
            info = b._check_desk(witness, client)
        except (Unreachable, DeskRefusal, ValueError) as e:
            b._error(witness, str(e))
            continue
        served = bought_here = 0
        # Orders an earlier run left unfinished come first; they count toward ``count``.
        for order in [o for o in list(wallet.stamp_orders.values())
                      if o.get("witness") == witness.pk and o.get("state") != "done" and "serials" in o
                      and (not starter or o["starter"])]:
            if order["starter"] and order["quote"] is None and order["state"] == "created":
                b._drop(order)  # a lost starter reply cannot be told from a refusal: its allowance is gone
                continue
            n = b.advance(witness, client, order, bought_here)
            served += n
            bought_here += n * witness.desk["amount"] if not order["starter"] else 0
        if resume_only:
            got[witness.pk] = served
            continue
        if starter:
            quota = (info.get("starter") or {}).get("count", 0)
            size = min(count - served, quota)
        else:
            size = min(count - served, witness.desk["max_batch"])
        while count - served > 0 and size > 0:
            order = b._new_order(witness, size, starter)
            n = b.advance(witness, client, order, bought_here)
            if n == 0:
                break
            served += n
            bought_here += 0 if starter else n * witness.desk["amount"]
            size = min(count - served, size if starter else witness.desk["max_batch"])
        got[witness.pk] = served
    return {"stamps": {pk: len(v) for pk, v in wallet.stamps.items() if v}, "bought": got, "spent": b.spent,
            "orders": b.orders, "errors": b.errors, "skipped": b.skipped}
