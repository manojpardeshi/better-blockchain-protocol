"""How large a hand-over is, asked *before* anything irreversible (docs/design/HANDOVER_SIZE.md).

ADOPT and STANDBY take the hand-over in one request of at most ``MAX_ADMIN_BODY``, or in pages
(``sigil.paging``) of at most ``paging.MAX_HANDOVER_BYTES`` together, and it grows with the number of sigils
the home holds. A rotation that only finds out at ADOPT has already frozen the old
version: the home can then neither vote nor move on. So each member says how much it would hand over
(HANDOVER_SIZE, an operator call that changes nothing), and a hand-over that would not fit is refused while
the home is still whole.

The reports are the members' own claims. Each figure is taken at its (*f*+1)-th largest, so *f* faulty
members can neither block a rotation with a large one nor hide a large home with small ones.
"""

from .charter import faults, quorum
from .encoding import is_hash
from .paging import FEATURE
from .witness import Rejected

WIRE_FACTOR = 1.15            # JSON as sent against the canonical sizes reported, and members that differ
CHECKPOINT_ENTRY_BYTES = 150  # one [sigil, gen, tid] of the checkpoint sent along
WARN_AT = 0.5                 # ``check-home`` warns from this share of the limit


def reports(clients, checkpoint: list) -> list:
    """HANDOVER_SIZE of every client that answers it well (an older daemon does not know the call)."""
    out = []
    for c in clients:
        try:
            r = c.handover_size(checkpoint)
        except (Rejected, AttributeError):
            continue
        if isinstance(r, dict) and all(type(r.get(k)) is int and r[k] >= 0 for k in ("sigils", "bytes", "vote_bytes")):
            homes = r.get("homes")
            out.append(dict(r, homes=[h for h in homes[:256] if is_hash(h)] if isinstance(homes, list) else []))
    return out


def paged(clients) -> bool:
    """Do all of ``clients`` announce the hand-over in pages?"""
    return all(FEATURE in (getattr(c, "features", None) or ()) for c in clients)


def _robust(group: list, size: int, figure) -> int | None:
    """The (f+1)-th largest ``figure`` of the reports of a group of ``size`` keys, or None without f+1 reports."""
    got = sorted((figure(r) for r in group), reverse=True)
    f = faults(size) if size else 0
    return got[f] if len(got) > f else None


def estimate(members: list, n: int, standby: list, k: int, checkpoint: list, *, succession: bool = False) -> int | None:
    """Bytes of the ADOPT request the next version would be sent, or None if too few could say.

    The hand-over is the union of the snapshots (``merge_snapshots``): the bindings once, and the votes of
    every signer. A rotation is signed by a quorum of the members (each with its own votes); a succession by
    the committee alone, whose mirror logs already hold the same votes.
    """
    groups = [(members, n), (standby, k)]
    base = [b for g, size in groups if (b := _robust(g, size, lambda r: r["bytes"] - r["vote_bytes"])) is not None]
    if not base:
        return None
    if succession:
        votes = _robust(standby, k, lambda r: r["vote_bytes"]) or 0
    else:
        votes = (_robust(members, n, lambda r: r["vote_bytes"]) or 0) * quorum(n)
    return int(WIRE_FACTOR * (max(base) + votes)) + CHECKPOINT_ENTRY_BYTES * len(checkpoint)


def report(members: list, n: int, standby: list, k: int, checkpoint: list, limit: int,
           paged_limit: int | None = None) -> dict:
    """For ``check-home``: the estimated hand-over of the next rotation, as of now and without compaction.
    ``paged_limit`` applies if every member and standby member takes pages (the next ones, being newer, will)."""
    if paged_limit is not None and (members or standby) and paged(members + standby):
        limit = paged_limit
    got, mirrored = reports(members, checkpoint), reports(standby, checkpoint)
    size = estimate(got, n, mirrored, k, checkpoint)
    sigils = max((r["sigils"] for r in got), default=None)
    out = {"estimated_bytes": size, "limit_bytes": limit, "sigils": sigils, "answered": len(got) + len(mirrored),
           "warning": None}
    if size is None:
        out["warning"] = "too few members said how much they would hand over (old builds, or a wrong token): unchecked"
    elif size >= WARN_AT * limit:
        out["warning"] = (f"the next hand-over is about {size >> 20} MiB of the {limit >> 20} MiB limit "
                          f"({sigils} sigils). Beyond the limit a rotation or takeover is refused: settle payments "
                          "and rotate with compaction (docs/design/HANDOVER_SIZE.md)")
    return out


def preflight(members: list, n: int, standby: list, k: int, checkpoint: list, limit: int,
              *, succession: bool = False, adopters: list | None = None, paged_limit: int | None = None) -> tuple:
    """Raise ``RuntimeError`` if the hand-over would not fit; the caller has frozen and fenced nothing yet.
    Returns the reports, ``(members', standby members')``.

    If every one of ``adopters`` takes pages, the hand-over may be ``paged_limit`` rather than ``limit``.
    A single FREEZE or SUCCEED answer is still held to ``limit`` unless a quorum of the group answers in pages.

    A version some member of which is already frozen or fenced is being completed, not started: refusing
    then would only strand it, so nothing is checked.
    """
    got, mirrored = reports(members, checkpoint), reports(standby, checkpoint)
    if any(r.get("retired") is True for r in got + mirrored):
        return got, mirrored
    size = estimate(got, n, mirrored, k, checkpoint, succession=succession)
    cap, how = limit, "accepts in one request"
    if paged_limit is not None and adopters and paged(adopters):
        cap, how = paged_limit, "accepts in pages"
    if size is not None and size > cap:
        raise RuntimeError(
            f"the hand-over of this home is about {size >> 20} MiB, more than the {cap >> 20} MiB a new member "
            f"{how}: nothing was frozen or fenced, and the home keeps working. Do not force it. "
            "Settle completed payments at every member and rotate with compaction, which leaves settled sigils "
            "out (docs/design/HANDOVER_SIZE.md)")
    for group, answered, clients, whole in ((members, got, n, not succession), (standby, mirrored, k, True)):
        one = _robust(answered, clients, lambda r: r["bytes"]) if whole and clients else None
        if one is not None and WIRE_FACTOR * one > limit and sum(paged([c]) for c in group) < quorum(clients):
            raise RuntimeError(
                f"one snapshot of this home is about {int(WIRE_FACTOR * one) >> 20} MiB, more than the "
                f"{limit >> 20} MiB a single FREEZE or SUCCEED answer may be, and fewer than a quorum answers in "
                "pages: nothing was frozen or fenced, and the home keeps working. Upgrade the members, or settle "
                "and compact (docs/design/HANDOVER_SIZE.md)")
    return got, mirrored
