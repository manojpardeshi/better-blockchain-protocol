"""Deliberately broken stamp desks, to show the stamp invariants of the chaos harness have teeth.

    python -m tests.integration.chaos.desk_mutant <mutation> run --wallet ... (deskd run arguments)

The real ``sigil.deskd`` runs with one method of the real ``Desk`` / ``DeskStore`` patched in memory (the product
source is never edited):

* ``nostarterquota``: the starter allowance is never used up (``DeskStore.starter_take`` always grants), so a desk
  grants more than one client's allowance;
* ``freesign``: every purchase also gets one more value signed by the witness than was paid for (an over-issuing desk);
* ``forgetpaid``: a ``paying`` row found after a crash is put back to ``quoted`` although the desk's wallet holds the
  payment (``Desk._recover``), so the resumed purchase is refused for ever: paid, lost;
* ``refunddelivered`` / ``refundnever`` (``--refunds``): a delivered purchase can also be refunded (stamps and money
  both); the refund endpoint always answers "retry" (neither);
* ``nowalletsave``: custody is never saved before a purchase is marked paid (the order of PAID_STAMPS 5, P2), so a crash
  after ``paid`` loses the payment: the desk's record says paid, its wallet does not hold the parcel.
"""

import sys

from sigil import deskd
from sigil import desk as desk_mod


def nostarterquota() -> None:
    def starter_take(self, client, n, now, count, window):
        return True, count, 0

    desk_mod.DeskStore.starter_take = starter_take


def freesign() -> None:
    real = desk_mod.Desk._signatures

    def _signatures(self, blinded_hex):
        sigs = real(self, blinded_hex)
        extra = format((int(blinded_hex[0], 16) + 1) % self.witness.stamps.public["n"] or 2, "x")
        real(self, [extra])   # one signature nobody paid for
        return sigs

    desk_mod.Desk._signatures = _signatures


def forgetpaid() -> None:
    def _recover(self, row, now):
        self.store.transition(row["purchase_id"], "quoted", now=now, frm=("paying",), blinded=None, blinded_hash=None)
        return self.store.get(row["purchase_id"])

    desk_mod.Desk._recover = _recover


def nowalletsave() -> None:
    real_init = desk_mod.Desk.__init__

    def __init__(self, *a, **kw):
        real_init(self, *a, **kw)
        self._save = lambda: None

    desk_mod.Desk.__init__ = __init__


def refunddelivered() -> None:
    """A purchase the desk already delivered is put back to ``paid`` when its buyer asks for a refund (the guard of
    PAID_STAMPS 15.2 removed): one payment buys the stamps *and* the money back."""
    real = desk_mod.Desk.refund

    def refund(self, purchase_id, blinded, address, payment=None, commitments=None, *signed):
        row = self.store.get(purchase_id)
        if row is not None and row["state"] == "delivered":
            self.store.transition(purchase_id, "paid", now=int(self.clock()), frm=("delivered",))
        return real(self, purchase_id, blinded, address, payment, commitments, *signed)

    desk_mod.Desk.refund = refund


def refundnever() -> None:
    """The refund endpoint always says "retry": a buyer that wants its money back is left with neither stamps nor money."""
    def refund(self, purchase_id, blinded, address, payment=None, commitments=None, *signed):
        raise desk_mod.Unavailable("refunds are not available now")

    desk_mod.Desk.refund = refund


MUTANTS = {"refunddelivered": refunddelivered, "refundnever": refundnever, "nostarterquota": nostarterquota, "freesign": freesign, "forgetpaid": forgetpaid,
           "nowalletsave": nowalletsave}


def command(name: str, cmd: list) -> list:
    """``cmd`` (``[python, -m, sigil.deskd, run, ...]``) run through the mutant ``name``."""
    assert cmd[1:3] == ["-m", "sigil.deskd"]
    return [cmd[0], "-m", "tests.integration.chaos.desk_mutant", name, *cmd[3:]]


def main(argv: list) -> None:
    MUTANTS[argv[0]]()
    deskd.main(argv[1:])


if __name__ == "__main__":
    main(sys.argv[1:])
