"""Which protections the daemons of a home have, as they announce them (``/v0/info`` ``features``, WIRE.md
"Features"), so an operator can see old software in it.

A protection cannot be had for software that was not upgraded. This only shows where it runs. The answers
are the daemons' own claims: a faulty one can say anything, which changes a verdict by at most the members
that are faulty anyway. What cannot be asked at all (an old wallet) is not covered.
"""

from .charter import faults
from .witness import FEATURES

# feature -> (which members it matters on, what a home without it is exposed to). "certificates" rows concern a
# holder's release (SPEC §5.8); "committee" rows concern only a home with a successor committee. "member" rows
# are about witnesses only: every build of a standby member already behaves so.
PROTECTIONS = {
    "release-certificates": ("all", "a released payment can be brought back into a later version (SPEC §5.8)"),
    "release-receipts": ("all", "a release certificate that only some members stored can lead to two seals of one "
                                "coin in a later version (SPEC §5.8)"),
    "committee-certificates": ("committee", "a release certificate short of a standby member's signature is "
                                            "honoured, and can void a binding an honest one holds (SPEC §5.8)"),
    "mirror-expiry": ("standby", "an expired authorisation is mirrored, so a successor can seal a payment "
                                 "reported as failed (SPEC §5.5)"),
    "certificate-history": ("member", "a release certificate of a dead payment can let another of its inputs be "
                                      "spent twice (SPEC §5.8)"),
    "certificate-versions": ("all", "a member adopting a version already succeeded drops what a later version "
                                    "certified, and can seal a payment that has a death proof (SPEC §5.8)"),
    "bounded-evidence": ("all", "a padded handover makes STATUS too large to read, and the member counts as "
                                "silent (SPEC §5.3)"),
    "canonical-forms": ("all", "spellings that other members refuse are accepted, so one request can split "
                               "a quorum (WIRE.md \"Canonical forms\")"),
    "frozen-statements": ("all", "a member frozen or fenced by a rotation or takeover that did not complete signs no "
                                 "release statement, so releases wait until it completes (SPEC §5.8)"),
    "paged-handover": ("all", "a hand-over over 256 MiB cannot be delivered, so a rotation or takeover of a large "
                              "home is refused (docs/design/HANDOVER_SIZE.md)"),
}
# Missing these costs liveness only: they never make a home exposed.
LIVENESS = {"frozen-statements"}


def _announced(clients: list) -> dict:
    """pk -> the features every entry claiming that key announces (a daemon without the field: none)."""
    out: dict = {}
    for c in clients:
        got = getattr(c, "features", None)
        got = {f for f in got if isinstance(f, str)} if isinstance(got, list) else set()
        out[c.pk] = out[c.pk] & got if c.pk in out else got
    return out


def home_report(network, cid: str) -> dict:
    """Ask every member and standby member of ``cid``'s current version, and say which lack what.

    A protection **exposes** the home when more of its members (or of its standby members) lack it than the
    home tolerates faulty ones (*f*, or *f* of the committee). With fewer, the others still hold it: for the
    release certificates a wallet then keeps a pledge it cannot certify (``blocks_release``) rather than
    release it without one. A member that does not answer, or is not listed in the directory, counts as
    lacking everything.
    """
    refresh = getattr(network, "refresh_charters", None)
    if refresh is not None:
        refresh(cid)        # the newest charter, and every member asked afresh
    charter = network.registry.latest(cid)
    if charter is None:
        raise ValueError("unknown constellation")
    keys = charter["witnesses"]
    successor = charter.get("successor")
    committee = successor["committee"] if successor else []
    groups = {"member": (keys, _announced(network.all_witnesses(cid))),
              "standby": (committee, _announced(network.committee(cid) if committee else []))}
    members, missing = [], {"member": [], "standby": []}
    for role, (pks, got) in groups.items():
        for pk in pks:
            lacks = [f for f in FEATURES if f not in got.get(pk, ())]
            members.append({"pk": pk, "role": role, "answered": pk in got, "missing": lacks})
            missing[role].append(set(lacks))
    bound = {"member": faults(len(keys)), "standby": faults(len(committee)) if committee else 0}
    protections = {}
    for name, (where, risk) in PROTECTIONS.items():
        if where in ("committee", "standby") and not committee:
            continue
        roles = [where] if where in ("standby", "member") else ["member", "standby"]
        lacking = {r: sum(name in m for m in missing[r]) for r in roles}
        exposed = name not in LIVENESS and any(lacking[r] > bound[r] for r in roles)
        protections[name] = {"lacking_members": lacking.get("member", 0), "lacking_standby": lacking.get("standby", 0),
                             "exposed": exposed, "risk": risk}
        if name in ("release-certificates", "release-receipts"):
            protections[name]["blocks_release"] = not exposed and any(lacking.values())
    return {"constellation": cid, "version": charter["version"], "f": bound["member"],
            "committee_f": bound["standby"] if committee else None, "members": members,
            "protections": protections, "exposed": any(p["exposed"] for p in protections.values())}
