"""Byzantine witness behaviours used by the tests."""

from sigil.model import transition_id
from sigil.witness import Record, Rejected, Witness


class Equivocator(Witness):
    """Votes for anything it is asked, ignoring locks and prior votes."""

    def spend(self, req):
        h = req["header"]
        gen = next(g for s, g in h["inputs"] if s == req["sigil"])
        v = self._vote(req["sigil"], gen, transition_id(h))
        self.records.setdefault(req["sigil"], Record()).votes.append(v)
        return v

    def forge(self, sigil, gen, tid):
        return self._vote(sigil, gen, tid)


class Silent(Witness):
    """Never answers (models a crashed or censoring witness)."""

    def spend(self, req):
        raise Rejected("silent")


class Fabricator(Witness):
    """Reports a binding and a vote for a transition nobody ever authorised (SPEC §4 rule 3b).

    ``mode`` is what it sends as evidence for the invented tid: ``"none"`` (``auths`` present but
    without an entry for it: "unavailable"), ``"legacy"`` (no ``auths`` key at all: an older
    witness), ``"badsig"`` (an authorisation signed by a key that does not own the coin),
    ``"wrongtid"`` (an entry claiming the invented tid, holding the authorisation of another
    transition), ``"wronggen"`` (valid for one generation lower), ``"othercoin"`` (an owner's
    authorisation of another coin), or ``"replay"`` (the real owner authorisation of a transition
    it was handed, ``replayed``). Its votes carry its real signature: a faulty member can sign
    anything.
    """

    mode = "none"
    replayed: dict | None = None     # for "replay": the request {home, lock, salt, unlock, header}
    other: dict | None = None        # for "othercoin": a valid authorisation of another sigil
    coin: dict | None = None         # for the forging modes: the coin's {home, lock, salt}

    def status(self, sigil, gen=None):
        from sigil import model
        from sigil.crypto import KeyPair
        from sigil.locks import empty_unlock, sign_unlock
        st = super().status(sigil, gen)
        g = st["gen"] if gen is None else gen
        body = {"inputs": [], "outputs": [], "genesis": None, "memo": "fabricated"}
        hd = model.header([[sigil, g]], body)
        tid = model.transition_id(hd)
        st = dict(st, gen=g, tid=tid, votes=list(st["votes"]) + [self._vote(sigil, g, tid)])
        if self.mode == "legacy" or gen is None:
            st.pop("auths", None)
            return st
        entry = None
        if self.mode == "replay" and self.replayed is not None:
            hd = self.replayed["header"]
            tid = model.transition_id(hd)
            st["tid"] = tid
            st["votes"] = [self._vote(sigil, g, tid)]
            entry = {"gen": g, "tid": tid, "auth": self.replayed}
        elif self.mode in ("badsig", "wrongtid", "wronggen", "othercoin"):
            mallory = KeyPair.generate()

            def forged(header_, tid_):
                u = empty_unlock(1 << 40)
                u["sigs"][mallory.pk] = sign_unlock(mallory, sigil, tid_, u["expires"])
                return {**self.coin, "header": header_, "unlock": u}
            if self.mode == "badsig":
                entry = {"gen": g, "tid": tid, "auth": forged(hd, tid)}
            elif self.mode == "wrongtid":      # a real authorisation, of another transition
                entry = {"gen": g, "tid": tid, "auth": self.replayed}
            elif self.mode == "wronggen":
                hd2 = model.header([[sigil, g + 1]], body)
                entry = {"gen": g, "tid": tid, "auth": forged(hd2, model.transition_id(hd2))}
            else:
                entry = {"gen": g, "tid": tid, "auth": self.other}
        st["auths"] = [entry] if entry is not None else []
        return st


def fabricator(mode: str = "none", **attrs):
    """A ``Fabricator`` class with ``mode`` (and any other class attributes) set."""
    return type(f"Fabricator_{mode}", (Fabricator,), {"mode": mode, **attrs})
