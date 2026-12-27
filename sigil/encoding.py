"""Canonical encoding and domain-separated hashing.

Every object that is hashed or signed in Sigil is a JSON-native value
(dict / list / str / int / bool / None). Byte strings are carried as
lowercase hex. The canonical form is JSON with sorted keys and no
whitespace, so two implementations always agree on the bytes.
"""

import hashlib
import json

DOMAIN = b"sigil/v0/"

# Canonical forms of what comes from the wire (docs/WIRE.md "Canonical forms"). Every decoder of a key,
# signature, hash, preimage or hex number goes through these, and ``rust/sigil-witness`` has the same
# rules: each value has one spelling, and both witnesses refuse every other.
_HEX_DIGITS = frozenset("0123456789abcdef")


def is_int(x) -> bool:
    """A JSON integer: not a float, a string or a boolean (``True == 1 == 1.0`` in Python)."""
    return isinstance(x, int) and not isinstance(x, bool)


def is_hex(x, size: int | None = None) -> bool:
    """Canonical hex: lowercase, an even number of digits (``size`` bytes if given), nothing else."""
    return (isinstance(x, str) and len(x) % 2 == 0 and (size is None or len(x) == 2 * size)
            and _HEX_DIGITS.issuperset(x))


def decode_hex(x, size: int | None = None) -> bytes:
    """The bytes canonical hex ``x`` spells; ``ValueError`` for anything else (``is_hex``)."""
    if not is_hex(x, size):
        raise ValueError("not canonical hex (lowercase, even length, no blanks or prefix)")
    return bytes.fromhex(x)


def is_hash(x) -> bool:
    """A 32-byte value (a key, id or hash) as 64 lowercase hex characters."""
    return is_hex(x, 32)


def parse_hex_int(x) -> int:
    """A number sent as hex: lowercase digits without prefix, sign or leading zeros (``format(n, "x")``)."""
    if not (isinstance(x, str) and x and _HEX_DIGITS.issuperset(x) and (x[0] != "0" or len(x) == 1)):
        raise ValueError("not a canonical hex number")
    return int(x, 16)


class _Duplicated(dict):
    """A JSON object that repeated a key: the last value wins, as in both parsers, and ``dropped``
    keeps the others so that ``portable`` still judges them, as the Rust parser does."""
    dropped: list


def _pairs(pairs: list) -> dict:
    obj = dict(pairs)
    if len(obj) != len(pairs):
        obj = _Duplicated(obj)
        last = {k: i for i, (k, _) in enumerate(pairs)}
        obj.dropped = [v for i, (k, v) in enumerate(pairs) if last[k] != i]
    return obj


def load_wire_json(data: bytes):
    """``json.loads`` of a request body, no more lenient than the Rust witness's parser: UTF-8 only
    (``json.loads`` of bytes would also take UTF-16, UTF-32 and a byte order mark), and a value
    overwritten by a repeated key is still checked by ``portable``. ``ValueError`` if not JSON."""
    return json.loads(data.decode("utf-8"), object_pairs_hook=_pairs)


def load_unique_json(data: bytes):
    """Reject ambiguous operator inputs, including duplicate keys in nested objects."""
    def unique_pairs(pairs):
        obj = {}
        for key, value in pairs:
            if key in obj:
                raise ValueError(f"duplicate JSON key: {key}")
            obj[key] = value
        return obj

    return json.loads(data, object_pairs_hook=unique_pairs)


def canonical(obj) -> bytes:
    """Deterministic byte encoding of a JSON-native object."""
    return json.dumps(
        obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False
    ).encode()


def digest(tag: str, obj) -> str:
    """BLAKE2b-256 of ``obj`` under a domain tag, as hex.

    Domain separation guarantees that, e.g., a sigil id can never collide
    with a transition id even if the underlying objects are identical.
    """
    h = hashlib.blake2b(digest_size=32)
    h.update(DOMAIN + tag.encode() + b"\x00")
    h.update(canonical(obj))
    return h.hexdigest()


def hash_preimage(preimage_hex: str) -> str:
    """Hash used by hash-locks: BLAKE2b-256 of the raw preimage bytes."""
    return hashlib.blake2b(decode_hex(preimage_hex), digest_size=32).hexdigest()


# The JSON both witness implementations can represent (docs/WIRE.md "Portable JSON"):
# integers in [-2**127, 2**127), finite floats, strings without lone UTF-16 surrogates,
# and at most ``MAX_DEPTH`` levels of nesting under a request body (the operator calls:
# ``ADMIN_DEPTH``). The Rust witness's parser refuses anything else, so the reference
# refuses it too: a witness of either kind then never binds, releases or stores what a
# witness of the other kind could not read back from a handover.
INT_MIN, INT_MAX = -(1 << 127), (1 << 127) - 1
MAX_DEPTH = 256
ADMIN_DEPTH = MAX_DEPTH + 16


def _portable_str(s: str) -> bool:
    try:
        s.encode("utf-8")
        return True
    except UnicodeEncodeError:  # a lone surrogate
        return False


def portable(x, max_depth: int = MAX_DEPTH, depth: int = 0) -> bool:
    """Is ``x`` portable JSON whose deepest value sits at most ``max_depth`` levels below ``x``
    (counted from ``depth``)? Iterative, so any nesting Python's parser produced is checked."""
    stack = [(x, depth)]
    while stack:
        v, d = stack.pop()
        if d > max_depth:
            return False
        if v is None or isinstance(v, bool):
            continue
        if isinstance(v, int):
            if not INT_MIN <= v <= INT_MAX:
                return False
        elif isinstance(v, float):
            if v != v or v in (float("inf"), float("-inf")):
                return False
        elif isinstance(v, str):
            if not _portable_str(v):
                return False
        elif isinstance(v, list):
            stack.extend((y, d + 1) for y in v)
        elif isinstance(v, dict):
            for k, y in v.items():
                if not isinstance(k, str) or not _portable_str(k):
                    return False
                stack.append((y, d + 1))
            if isinstance(v, _Duplicated):
                stack.extend((y, d + 1) for y in v.dropped)
        else:
            return False
    return True
