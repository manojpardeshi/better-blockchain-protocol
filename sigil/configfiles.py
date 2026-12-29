"""The operator files both witness daemons read, in the one form each may take (docs/WIRE.md "Files").

A file one daemon reads differently from the other (another token, another key, another number) is an
operator mistake that shows only later, so anything outside the form is refused when it is read.
``rust/sigil-witness/src/config.rs`` accepts exactly the same forms; ``tests/config_file_cases.json``
holds the cases both are tested with. No message quotes a file's content: most of these are secrets.
"""

import json

from .encoding import is_hash, portable

MAX_SECRET_FILE = 64 << 10   # a key, stamp key, token, public key or desk config
MAX_TOKEN = 4096
MAX_STAMP_BITS = 8192

TOKEN_FORM = "a token file is one line of 1 to 4096 visible ASCII characters (no blanks), then at most one newline"
KEY_FORM = 'a key file is {"seed": 64 lowercase hex digits, "pk": 64 lowercase hex digits}, "pk" optional, nothing else'
STAMP_FORM = ('a stamp key is {"n", "e", "d"}, each a string of hex digits without prefix, sign or blanks, nothing '
              "else, with 1 < e < n, 1 < d < n and n of at most 8192 bits")
PUB_FORM = "a public key file is 64 lowercase hex digits and at most one newline, or a key file"


def read_file(path: str, cap: int | None = MAX_SECRET_FILE) -> bytes:
    with open(path, "rb") as f:
        data = f.read() if cap is None else f.read(cap + 1)
    if cap is not None and len(data) > cap:
        raise ValueError(f"{path}: file too large")
    return data


def strict_json(data: bytes):
    """One JSON document in UTF-8 without a byte order mark: no key twice in an object, no ``NaN`` or
    ``Infinity``, and only what the Rust witness can hold (WIRE.md "Portable JSON"). ``ValueError``."""
    def unique(pairs):
        obj = dict(pairs)
        if len(obj) != len(pairs):
            raise ValueError("a key is repeated")
        return obj

    def constant(_name):
        raise ValueError("not a JSON number")

    try:
        value = json.loads(data.decode("utf-8"), object_pairs_hook=unique, parse_constant=constant)
    except UnicodeDecodeError:  # its message quotes a byte of what may be a secret
        raise ValueError("not UTF-8") from None
    except RecursionError:
        raise ValueError("nesting too deep") from None
    if not portable(value):
        raise ValueError("not portable JSON (WIRE.md)")
    return value


def _one_line(data: bytes) -> bytes:
    """``data`` without its one final newline (LF or CRLF), if it has one."""
    if data.endswith(b"\n"):
        return data[:-1].removesuffix(b"\r")
    return data


def parse_token(data: bytes) -> str:
    line = _one_line(data)
    if not line:
        raise ValueError(f"empty admin token ({TOKEN_FORM})")
    if len(line) > MAX_TOKEN or not all(0x21 <= c <= 0x7E for c in line):
        raise ValueError(TOKEN_FORM)
    return line.decode("ascii")


def parse_key(data: bytes) -> tuple[bytes, str | None]:
    """``(seed, pk or None)`` of a key file; whether they belong together is the caller's check."""
    try:
        v = strict_json(data)
    except ValueError as e:
        raise ValueError(f"{e} ({KEY_FORM})") from None
    if (not isinstance(v, dict) or "seed" not in v or not set(v) <= {"seed", "pk"}
            or not all(is_hash(x) for x in v.values())):
        raise ValueError(KEY_FORM)
    return bytes.fromhex(v["seed"]), v.get("pk")


def parse_public_key(data: bytes) -> str:
    if data.startswith(b"{"):
        pk = parse_key(data)[1]
        if pk is None:
            raise ValueError(PUB_FORM)
        return pk
    try:
        line = _one_line(data).decode("ascii")
    except UnicodeDecodeError:
        raise ValueError(PUB_FORM) from None
    if not is_hash(line):
        raise ValueError(PUB_FORM)
    return line


def _key_number(x) -> int:
    """A number of the stamp key file: hex digits of either case (the file is not a wire input)."""
    if not (isinstance(x, str) and x and set(x) <= set("0123456789abcdefABCDEF")):
        raise ValueError("not a hex number")
    return int(x, 16)


def parse_stamp_key(data: bytes) -> tuple[int, int, int]:
    """``(n, e, d)``; whether ``d`` inverts ``e`` is the caller's check."""
    try:
        v = strict_json(data)
        if not isinstance(v, dict) or set(v) != {"n", "e", "d"}:
            raise ValueError("wrong members")
        n, e, d = (_key_number(v[k]) for k in ("n", "e", "d"))
    except ValueError:
        raise ValueError(STAMP_FORM) from None
    if not (1 < e < n and 1 < d < n and n.bit_length() <= MAX_STAMP_BITS):
        raise ValueError(STAMP_FORM)
    return n, e, d


def parse_registry(data: bytes) -> dict:
    """``{cid: [charter, …]}``; the chains themselves are verified by the registry."""
    v = strict_json(data)
    if not isinstance(v, dict) or not all(isinstance(chain, list) for chain in v.values()):
        raise ValueError("a registry is an object of charter lists")
    return v


def load(path: str, parse, cap: int | None = MAX_SECRET_FILE):
    """``parse`` of the file at ``path``; a refusal (``ValueError``) names the file."""
    data = read_file(path, cap)
    try:
        return parse(data)
    except ValueError as e:
        raise ValueError(f"{path}: {e}") from None
