"""The signed stamp-desk advertisement (docs/WIRE.md "Stamp desk", docs/design/PAID_STAMPS.md section 3.1).

A buyer learns a desk's URL, key, price and batch size, and the witness's stamp key, from the witness's
``GET /v0/info``. Nothing authenticated that reply except the transport: over plain http a path
attacker could swap the desk and be paid for stamps that never come. The witness therefore **signs** the
advertisement with its own Ed25519 key, the key its constellation's charter already names, so the
authority is exactly the one a buyer already trusts for votes; no new trust root, no charter change.

``info.desk_auth = {issued, expires, sig}`` (``null`` without a desk). ``sig`` is the witness's signature,
domain ``desk-advert``, over ``{witness, constellation, version, stamps, desk, issued, expires}``:

* ``witness`` and ``constellation`` stop an advert of one witness being shown as another's;
* ``stamps`` is the stamp public key, so that key cannot be swapped either (a swapped key would make every
  stamp the buyer unblinds fail, or worse, let a desk sell stamps no witness honours);
* ``issued`` / ``expires`` bound a replay: a witness signs afresh on every ``/v0/info`` and a buyer accepts
  an advert only while ``issued - SKEW <= now < expires`` and ``expires - issued <= MAX_TTL``, so a captured
  advert is useful to an attacker for at most ``ADVERT_TTL`` seconds.

The Rust witness signs the same bytes (``witness.rs``, ``info``); ``tests/vectors.json`` pins them.
"""

from .crypto import KeyPair, verify

ADVERT_TAG = "desk-advert"
ADVERT_TTL = 300        # seconds a witness's signature on its advertisement is good for
MAX_TTL = 3600          # the longest validity a buyer accepts, whatever the witness signed
SKEW = 120              # how far in the future an ``issued`` may be (clock difference)


def advert_payload(witness: str, constellation, version, stamps, desk: dict, issued: int, expires: int) -> dict:
    """What the witness signs. ``stamps`` is the ``{n, e}`` hex dict of ``/v0/info`` (or ``None``)."""
    return {"witness": witness, "constellation": constellation, "version": version, "stamps": stamps,
            "desk": desk, "issued": issued, "expires": expires}


def sign_advert(kp: KeyPair, constellation, version, stamps, desk: dict, now: int, ttl: int = ADVERT_TTL) -> dict:
    """The ``desk_auth`` object a witness serves next to ``desk``."""
    issued, expires = int(now), int(now) + ttl
    sig = kp.sign(ADVERT_TAG, advert_payload(kp.pk, constellation, version, stamps, desk, issued, expires))
    return {"issued": issued, "expires": expires, "sig": sig}


def _is_int(x) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def check_advert(witness_pk: str, constellation, version, stamps, desk: dict, auth, now: int) -> str | None:
    """Why ``auth`` does not authenticate ``desk`` for this witness right now, or ``None`` if it does."""
    if not (isinstance(auth, dict) and set(auth) == {"issued", "expires", "sig"} and _is_int(auth["issued"])
            and _is_int(auth["expires"]) and isinstance(auth["sig"], str)):
        return "malformed desk_auth"
    issued, expires = auth["issued"], auth["expires"]
    if not verify(witness_pk, ADVERT_TAG,
                  advert_payload(witness_pk, constellation, version, stamps, desk, issued, expires), auth["sig"]):
        return "the desk advertisement's signature does not verify under the witness key"
    if expires <= issued or expires - issued > MAX_TTL:
        return "the desk advertisement's validity is out of bounds"
    if issued - SKEW > now:
        return "the desk advertisement is dated in the future"
    if now >= expires:
        return "the desk advertisement has expired (a replayed or stale reply)"
    return None
