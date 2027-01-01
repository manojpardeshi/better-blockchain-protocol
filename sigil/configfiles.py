"""The operator files both witness daemons read, in the one form each may take (docs/WIRE.md "Files").

A file one daemon reads differently from the other (another token, another key, another number) is an
operator mistake that shows only later, so anything outside the form is refused when it is read.
``rust/sigil-witness/src/config.rs`` accepts exactly the same forms; ``tests/config_file_cases.json``
holds the cases both are tested with. No message quotes a file's content: most of these are secrets.
"""

import base64
import datetime
import json
import re
import threading
import warnings

from cryptography import x509
from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric import ec, ed25519, rsa
from cryptography.utils import CryptographyDeprecationWarning

from .encoding import is_hash, portable

MAX_SECRET_FILE = 64 << 10   # a key, stamp key, token, public key or desk config
MAX_TOKEN = 4096
MAX_TLS_FILE = 4 << 20      # a certificate, key or CA file (a system CA bundle is about 200 KiB)
MAX_STAMP_BITS = 8192
RSA_TLS_BITS = (2048, 3072, 4096)   # what both TLS libraries sign with

TOKEN_FORM = "a token file is one line of 1 to 4096 visible ASCII characters (no blanks), then at most one newline"
KEY_FORM = 'a key file is {"seed": 64 lowercase hex digits, "pk": 64 lowercase hex digits}, "pk" optional, nothing else'
STAMP_FORM = ('a stamp key is {"n", "e", "d"}, each a string of hex digits without prefix, sign or blanks, nothing '
              "else, with 1 < e < n, 0 < d < n and n of at most 8192 bits")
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
    if not (1 < e < n and 0 < d < n and n.bit_length() <= MAX_STAMP_BITS):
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


# ------------------------------------------------------------------- TLS files

_PEM_BEGIN = re.compile(rb"-----BEGIN ([A-Z0-9 ]+)-----")
_PEM_BODY = re.compile(rb"[A-Za-z0-9+/]*={0,2}")
_KEY_LABELS = ("PRIVATE KEY", "RSA PRIVATE KEY", "EC PRIVATE KEY")
_OTHER_CERT_LABELS = ("TRUSTED CERTIFICATE", "X509 CERTIFICATE")   # OpenSSL takes them, rustls does not
KEY_TYPES = "RSA of 2048, 3072 or 4096 bits, ECDSA P-256 or P-384, or Ed25519"


def pem_blocks(data: bytes) -> list:
    """``[(label, DER)]`` of the PEM blocks in ``data``; text around them is ignored.

    Strict where OpenSSL and rustls differ (WIRE.md "Files"): a boundary starts its line and is
    complete, every block is closed, and inside one there are only lines of base64 (no headers,
    blank lines or blanks). ``ValueError``."""
    out, label, body = [], None, []
    for line in data.split(b"\n"):
        line = line.rstrip(b" \t\r")
        if label is None:
            if b"-----BEGIN" in line or line.startswith(b"-----END"):
                m = _PEM_BEGIN.fullmatch(line)
                if m is None:
                    raise ValueError("malformed PEM boundary (a byte order mark, indentation or CR line endings?)")
                label, body = m[1].decode(), []
        elif line == b"-----END " + label.encode() + b"-----":
            text = b"".join(body)
            if not text or len(text) % 4 or not _PEM_BODY.fullmatch(text):
                raise ValueError(f"a {label} block is not base64")
            out.append((label, base64.b64decode(text)))
            label = None
        elif b":" in line:   # the headers of a legacy encrypted key
            raise ValueError("an encrypted private key is not supported" if b"ENCRYPTED" in line
                             else "PEM headers are not supported")
        elif not line or line.startswith(b"-----") or b" " in line or b"\t" in line or b"\r" in line:
            raise ValueError(f"a {label} block is cut off or is not base64")
        else:
            body.append(line)
    if label is not None:
        raise ValueError(f"a {label} block is cut off")
    return out


_warnings_lock = threading.Lock()    # catch_warnings swaps process-wide state


def _load(loader, *args, **kwargs):
    """``loader(...)`` without the library's deprecation warnings (a DSA key, a negative serial number): what is
    taken and refused is said by the checks here, and a refusal is the only line a daemon prints."""
    with _warnings_lock, warnings.catch_warnings():
        warnings.simplefilter("ignore", CryptographyDeprecationWarning)
        return loader(*args, **kwargs)


def _certificates(data: bytes) -> list:
    out, other = [], None
    for label, der in pem_blocks(data):
        if label in _OTHER_CERT_LABELS:
            other = f"a {label} block is not supported: give CERTIFICATE blocks"
        if label == "CERTIFICATE":
            try:
                out.append(_load(x509.load_der_x509_certificate, der))
            except ValueError:
                raise ValueError("a CERTIFICATE block holds no certificate") from None
    if not out:
        raise ValueError("no PEM certificate found" + (f": {other}" if other else ""))
    if other:
        raise ValueError(other)
    return out


def _validity(cert) -> tuple:
    """``(not before, not after)``, aware (``*_utc`` came with cryptography 42)."""
    utc = datetime.timezone.utc
    before = getattr(cert, "not_valid_before_utc", None) or cert.not_valid_before.replace(tzinfo=utc)
    after = getattr(cert, "not_valid_after_utc", None) or cert.not_valid_after.replace(tzinfo=utc)
    return before, after


def check_server_certificates(data: bytes) -> None:
    """A ``--tls-cert`` file: the server's certificate first (not expired), then its chain."""
    leaf = _certificates(data)[0]
    after = _validity(leaf)[1]
    if after < datetime.datetime.now(datetime.timezone.utc):
        raise ValueError(f"the certificate expired on {after:%Y-%m-%d}")


def check_server_key(data: bytes) -> None:
    """A ``--tls-key`` file: exactly one unencrypted private key of a type both daemons sign with."""
    keys = [(label, der) for label, der in pem_blocks(data) if label.endswith("PRIVATE KEY")]
    if any(label == "ENCRYPTED PRIVATE KEY" for label, _ in keys):
        raise ValueError("an encrypted private key is not supported")
    if len(keys) != 1:
        raise ValueError("no PEM private key found" if not keys else "more than one private key")
    label, der = keys[0]
    unsupported = f"unsupported private key (give {KEY_TYPES})"
    if label not in _KEY_LABELS:
        raise ValueError(unsupported)
    try:
        key = _load(serialization.load_der_private_key, der, password=None)
    except Exception:   # ValueError, TypeError or cryptography's UnsupportedAlgorithm
        raise ValueError(unsupported) from None
    if not (isinstance(key, ed25519.Ed25519PrivateKey)
            or isinstance(key, rsa.RSAPrivateKey) and key.key_size in RSA_TLS_BITS
            or isinstance(key, ec.EllipticCurvePrivateKey) and key.curve.name in ("secp256r1", "secp384r1")):
        raise ValueError(unsupported)


def ca_certificates(data: bytes) -> str:
    """A CA bundle: the PEM of its certificates that are in date. ``ValueError`` if there is none."""
    now = datetime.datetime.now(datetime.timezone.utc)
    current = [c for c in _certificates(data) if _validity(c)[0] <= now <= _validity(c)[1]]
    if not current:
        raise ValueError("no certificate in the bundle is in date")
    return "".join(c.public_bytes(serialization.Encoding.PEM).decode() for c in current)
