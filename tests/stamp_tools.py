"""Test support: buy stamps the way an operator can, now that ``sell_stamp`` is an operator call.

Over HTTP a witness blind-signs only for a caller holding its admin token or its scoped stamp token
(docs/design/PAID_STAMPS.md). Tests that need a funded wallet without running a stamp desk use
``operator_buy_stamps``, which is what ``Wallet.buy_stamps`` did for a ``RemoteNetwork`` before the
gate existed, with the operator's token added. In-process ``Network`` witnesses have no HTTP
surface and keep selling through ``Wallet.buy_stamps``.
"""

from sigil.server import RemoteWitness
from sigil.stamps import buy_stamp
from sigil.witness import Rejected


def operator_buy_stamps(wallet, cid: str, count: int, token) -> dict:
    """Buy ``count`` stamps from every stamp-selling witness of ``cid`` with the operator's ``token``.

    ``token`` is one token for every witness or a ``{url: token}`` dict. Like the old
    ``Wallet.buy_stamps``, a seller that refuses, does not answer or signs badly is skipped.
    Returns how many each witness sold.
    """
    sold = {}
    for w in wallet.network.all_witnesses(cid):
        if w.stamps is None:
            continue
        tok = token.get(w.url) if isinstance(token, dict) else token
        op = RemoteWitness(w.url, w.timeout, admin_token=tok, cafile=w.cafile, admin_url=w.admin_url)
        got = sold[w.pk] = 0
        for _ in range(count):
            try:
                wallet.stamps[w.pk].append(buy_stamp(w.stamps.public, op.sell_stamp))
            except (Rejected, ValueError):
                break
            got = sold[w.pk] = got + 1
    return sold
