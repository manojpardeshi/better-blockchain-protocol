"""Hostile server certificates for the TLS name-verification tests (``cryptography`` only).

``forge(directory, spec)`` builds a throwaway root CA, any intermediates the spec asks for, and a
leaf, and returns the chain file a server presents plus the key and the CA file a client trusts.
The ``spec`` vocabulary is the one in ``tests/tls_name_cases.json``, which the Rust test
(``rust/sigil-witness/tests/tls_names.rs``) builds with ``rcgen``: both clients must give the same
verdict for every row.
"""

import datetime
import ipaddress
import os

from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, rsa
from cryptography.x509.oid import ExtendedKeyUsageOID, NameOID

PEM = serialization.Encoding.PEM


def _name(cn: str) -> x509.Name:
    return x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, cn)])


def _key(kind: str = "ec256"):
    if kind == "rsa1024":
        return rsa.generate_private_key(65537, 1024)
    if kind == "rsa2048":
        return rsa.generate_private_key(65537, 2048)
    return ec.generate_private_key(ec.SECP256R1())


def _hash(kind: str = "sha256"):
    return {"sha256": hashes.SHA256(), "sha1": hashes.SHA1(), "md5": hashes.MD5()}[kind]  # noqa: S303


def _write(path: str, data: bytes) -> str:
    with open(path, "wb") as f:
        f.write(data)
    return path


def _builder(subject, issuer, pub, nb, na):
    now = datetime.datetime.now(datetime.timezone.utc)
    return (x509.CertificateBuilder().subject_name(subject).issuer_name(issuer).public_key(pub)
            .serial_number(x509.random_serial_number())
            .not_valid_before(now + datetime.timedelta(seconds=nb))
            .not_valid_after(now + datetime.timedelta(seconds=na)))


def _ca_cert(subject_cn, key, issuer_cn, issuer_key, path_length=None, ca=True, bc=True, sig="sha256",
             nb=-300, na=86400):
    b = _builder(_name(subject_cn), _name(issuer_cn), key.public_key(), nb, na)
    if bc:
        b = b.add_extension(x509.BasicConstraints(ca=ca, path_length=path_length if ca else None), critical=True)
    b = b.add_extension(x509.SubjectKeyIdentifier.from_public_key(key.public_key()), critical=False)
    if issuer_key is not key:
        b = b.add_extension(x509.AuthorityKeyIdentifier.from_issuer_public_key(issuer_key.public_key()),
                            critical=False)
    b = b.add_extension(x509.KeyUsage(digital_signature=True, content_commitment=False, key_encipherment=False,
                                      data_encipherment=False, key_agreement=False, key_cert_sign=True,
                                      crl_sign=True, encipher_only=False, decipher_only=False), critical=True)
    return b.sign(issuer_key, _hash(sig))


def _leaf_cert(spec, key, issuer_cert, issuer_key):
    nb, na = spec.get("nb", -300), spec.get("na", 86400)
    cn = spec.get("cn", "server")
    subject = _name(cn) if cn is not None else x509.Name([])
    b = _builder(subject, issuer_cert.subject, key.public_key(), nb, na)
    san = [x509.DNSName(d) for d in spec.get("dns", [])] + \
          [x509.IPAddress(ipaddress.ip_address(i)) for i in spec.get("ip", [])]
    if san:
        b = b.add_extension(x509.SubjectAlternativeName(san), critical=False)
    b = b.add_extension(x509.BasicConstraints(ca=False, path_length=None), critical=True)
    b = b.add_extension(x509.AuthorityKeyIdentifier.from_issuer_public_key(issuer_key.public_key()), critical=False)
    eku = spec.get("eku", "server")
    usage = {"server": [ExtendedKeyUsageOID.SERVER_AUTH], "client": [ExtendedKeyUsageOID.CLIENT_AUTH],
             "any": [x509.oid.ExtendedKeyUsageOID.ANY_EXTENDED_KEY_USAGE]}.get(eku)
    if usage is not None:
        b = b.add_extension(x509.ExtendedKeyUsage(usage), critical=False)
    return b.sign(issuer_key, _hash(spec.get("sig", "sha256")))


def forge(directory: str, spec: dict, label: str = "case") -> dict:
    """Build the chain ``spec`` describes under ``directory``.

    ``spec["chain"]`` is one of ``direct`` (root signs the leaf), ``int`` (a proper intermediate),
    ``int_not_ca`` (an intermediate whose basicConstraints say ``ca=False``), ``int_no_bc`` (one with no
    basicConstraints), ``pathlen0_deep`` (root, an intermediate with pathlen 0, a second intermediate,
    the leaf), ``pathlen0_ok`` (root, an intermediate with pathlen 0, the leaf), ``expired_int`` (an
    intermediate that expired), ``leaf_as_ca`` (the server's end-entity certificate signs another
    certificate, which is the one presented), ``self_signed`` (the leaf is its own anchor: the CA
    file is the leaf itself) or ``trust_leaf`` (the CA file is the leaf, signed by the root).

    Returns ``{"chain_file", "key_file", "ca_file"}``.
    """
    os.makedirs(directory, exist_ok=True)
    kind = spec.get("chain", "direct")
    root_key = _key()
    root = _ca_cert("root", root_key, "root", root_key)
    leaf_key = _key(spec.get("key", "ec256"))
    chain = []   # presented after the leaf, nearest issuer first
    issuer_cert, issuer_key = root, root_key

    def intermediate(name, path_length=None, ca=True, bc=True, na=86400):
        nonlocal issuer_cert, issuer_key
        k = _key()
        c = _ca_cert(name, k, issuer_cert.subject.rfc4514_string().removeprefix("CN="), issuer_key,
                     path_length=path_length, ca=ca, bc=bc, na=na)
        chain.insert(0, c)
        issuer_cert, issuer_key = c, k

    if kind == "int":
        intermediate("int1")
    elif kind == "int_not_ca":
        intermediate("int1", ca=False)
    elif kind == "int_no_bc":
        intermediate("int1", bc=False)
    elif kind == "pathlen0_ok":
        intermediate("int1", path_length=0)
    elif kind == "pathlen0_deep":
        intermediate("int1", path_length=0)
        intermediate("int2")
    elif kind == "expired_int":
        intermediate("int1", na=-60)
    elif kind == "leaf_as_ca":
        # The server's own end-entity certificate (no CA bit) signs the certificate it presents.
        ee_key = _key()
        ee = _leaf_cert({"cn": "ee", "dns": ["ee.example"]}, ee_key, root, root_key)
        chain.append(ee)
        issuer_cert, issuer_key = ee, ee_key
    leaf = _leaf_cert(spec, leaf_key, issuer_cert, issuer_key)
    if kind == "self_signed":
        leaf = _self_signed_leaf(spec, leaf_key)
    chain_pem = leaf.public_bytes(PEM) + b"".join(c.public_bytes(PEM) for c in chain)
    chain_file = _write(os.path.join(directory, f"{label}.chain.pem"), chain_pem)
    key_file = _write(os.path.join(directory, f"{label}.key"),
                      leaf_key.private_bytes(PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption()))
    anchor = leaf if kind in ("self_signed", "trust_leaf") else root
    ca_file = _write(os.path.join(directory, f"{label}.ca.pem"), anchor.public_bytes(PEM))
    return {"chain_file": chain_file, "key_file": key_file, "ca_file": ca_file}


def _self_signed_leaf(spec, key):
    cn = spec.get("cn", "server")
    subject = _name(cn) if cn is not None else x509.Name([])
    b = _builder(subject, subject, key.public_key(), spec.get("nb", -300), spec.get("na", 86400))
    san = [x509.DNSName(d) for d in spec.get("dns", [])] + \
          [x509.IPAddress(ipaddress.ip_address(i)) for i in spec.get("ip", [])]
    if san:
        b = b.add_extension(x509.SubjectAlternativeName(san), critical=False)
    b = b.add_extension(x509.BasicConstraints(ca=False, path_length=None), critical=True)
    return b.sign(key, hashes.SHA256())
