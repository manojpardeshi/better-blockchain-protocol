"""Writes ``tests/tls_file_cases.json``: the TLS certificate, key and CA files both daemons must take or
refuse alike (docs/WIRE.md "Files"). Run by hand when a case is added; the keys are throwaway test keys.

    python tests/gen_tls_file_cases.py

A ``server`` case is a ``--tls-cert``/``--tls-key`` pair, a ``ca`` case a ``--ca-file`` (or a directory's
``ca``). ``ok`` says whether a daemon or client must take it. A ``ca`` case that is taken also says which
of the two test servers, one under each root, it trusts.
"""

import base64
import datetime
import ipaddress
import json
import os
import textwrap

from cryptography import x509
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives import serialization as ser
from cryptography.hazmat.primitives.asymmetric import dsa, ec, ed448, ed25519, rsa
from cryptography.x509.oid import NameOID

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "tls_file_cases.json")
UTC = datetime.timezone.utc
LONG = (datetime.datetime(2020, 1, 1, tzinfo=UTC), datetime.datetime(2120, 1, 1, tzinfo=UTC))
PEM = ser.Encoding.PEM
NOCRYPT = ser.NoEncryption()


def name(cn):
    return x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, cn)])


def sign_hash(key):
    if isinstance(key, (ed25519.Ed25519PrivateKey, ed448.Ed448PrivateKey)):
        return None
    return hashes.SHA256()


def certificate(subject, key, issuer, issuer_key, *, ca, valid=LONG, serial=None):
    b = (x509.CertificateBuilder().subject_name(name(subject)).issuer_name(name(issuer))
         .public_key(key.public_key()).serial_number(serial or x509.random_serial_number())
         .not_valid_before(valid[0]).not_valid_after(valid[1])
         .add_extension(x509.BasicConstraints(ca=ca, path_length=None), critical=True)
         .add_extension(x509.SubjectKeyIdentifier.from_public_key(key.public_key()), critical=False)
         .add_extension(x509.AuthorityKeyIdentifier.from_issuer_public_key(issuer_key.public_key()), critical=False))
    if ca:
        b = b.add_extension(x509.KeyUsage(False, False, False, False, False, True, True, False, False), critical=True)
    else:
        b = b.add_extension(x509.SubjectAlternativeName(
            [x509.DNSName("localhost"), x509.IPAddress(ipaddress.ip_address("127.0.0.1"))]), critical=False)
    return b.sign(issuer_key, sign_hash(issuer_key)).public_bytes(PEM).decode()


def p8(key, password=None):
    enc = NOCRYPT if password is None else ser.BestAvailableEncryption(password)
    return key.private_bytes(PEM, ser.PrivateFormat.PKCS8, enc).decode()


def traditional(key, password=None):
    """PKCS#1 for RSA, SEC1 for EC."""
    enc = NOCRYPT if password is None else ser.BestAvailableEncryption(password)
    return key.private_bytes(PEM, ser.PrivateFormat.TraditionalOpenSSL, enc).decode()


def block(label, data: bytes):
    body = "\n".join(textwrap.wrap(base64.b64encode(data).decode(), 64))
    return f"-----BEGIN {label}-----\n{body}\n-----END {label}-----\n"


def relabel(pem, label):
    lines = pem.strip().split("\n")
    return "\n".join([f"-----BEGIN {label}-----", *lines[1:-1], f"-----END {label}-----"]) + "\n"


def main():
    root_key, other_key, inter_key = (ec.generate_private_key(ec.SECP256R1()) for _ in range(3))
    root = certificate("root A", root_key, "root A", root_key, ca=True)
    other = certificate("root B", other_key, "root B", other_key, ca=True)
    inter = certificate("intermediate", inter_key, "root A", root_key, ca=True)

    keys = {"p256": ec.generate_private_key(ec.SECP256R1()), "p384": ec.generate_private_key(ec.SECP384R1()),
            "p521": ec.generate_private_key(ec.SECP521R1()), "k256": ec.generate_private_key(ec.SECP256K1()),
            "rsa": rsa.generate_private_key(65537, 2048), "rsa1024": rsa.generate_private_key(65537, 1024),
            "rsa3000": rsa.generate_private_key(65537, 3000), "rsa4096": rsa.generate_private_key(65537, 4096),
            "rsa8192": rsa.generate_private_key(65537, 8192),
            "ed25519": ed25519.Ed25519PrivateKey.generate(), "ed448": ed448.Ed448PrivateKey.generate(),
            "dsa": dsa.generate_private_key(2048)}
    leaf = {n: certificate(f"server {n}", k, "root A", root_key, ca=False) for n, k in keys.items()}
    k = keys["p256"]
    crt, key = leaf["p256"], p8(k)
    spare = p8(keys["p384"])
    chained = certificate("server chained", k, "intermediate", inter_key, ca=False)
    past = (datetime.datetime(2000, 1, 1, tzinfo=UTC), datetime.datetime(2001, 1, 1, tzinfo=UTC))
    future = (datetime.datetime(2119, 1, 1, tzinfo=UTC), datetime.datetime(2120, 1, 1, tzinfo=UTC))
    expired = certificate("expired", k, "root A", root_key, ca=False, valid=past)
    early = certificate("not yet", k, "root A", root_key, ca=False, valid=future)
    expired_inter = certificate("intermediate", inter_key, "root A", root_key, ca=True, valid=past)
    params = "-----BEGIN EC PARAMETERS-----\nBggqhkjOPQMBBw==\n-----END EC PARAMETERS-----\n"
    crlf = lambda s: s.replace("\n", "\r\n")  # noqa: E731
    bad_der = block("CERTIFICATE", b"\x30\x03\x02\x01\x00")
    bad_b64 = "-----BEGIN CERTIFICATE-----\n!!!!\n-----END CERTIFICATE-----\n"
    open_block = crt.rsplit("-----END", 1)[0]

    server = []

    def s(case, ok, cert_text, key_text):
        server.append({"kind": "server", "name": case, "ok": ok, "cert": cert_text, "key": key_text})

    # key types and encodings
    s("P-256, PKCS#8", True, crt, key)
    s("P-256, SEC1", True, crt, traditional(k))
    s("P-256, SEC1 after EC PARAMETERS", True, crt, params + traditional(k))
    s("P-384, PKCS#8", True, leaf["p384"], p8(keys["p384"]))
    s("P-384, SEC1", True, leaf["p384"], traditional(keys["p384"]))
    s("P-521", False, leaf["p521"], p8(keys["p521"]))
    s("secp256k1", False, leaf["k256"], p8(keys["k256"]))
    s("RSA 2048, PKCS#8", True, leaf["rsa"], p8(keys["rsa"]))
    s("RSA 2048, PKCS#1", True, leaf["rsa"], traditional(keys["rsa"]))
    s("RSA 1024", False, leaf["rsa1024"], p8(keys["rsa1024"]))
    s("RSA 3000", False, leaf["rsa3000"], p8(keys["rsa3000"]))
    s("RSA 4096", True, leaf["rsa4096"], p8(keys["rsa4096"]))
    s("RSA 8192", False, leaf["rsa8192"], p8(keys["rsa8192"]))
    s("Ed448", False, leaf["ed448"], p8(keys["ed448"]))
    s("DSA", False, leaf["dsa"], p8(keys["dsa"]))
    s("OpenSSH private key", False, crt, k.private_bytes(PEM, ser.PrivateFormat.OpenSSH, NOCRYPT).decode())
    s("Ed25519", True, leaf["ed25519"], p8(keys["ed25519"]))
    s("encrypted PKCS#8", False, crt, p8(k, b"secret"))
    s("encrypted SEC1", False, crt, traditional(k, b"secret"))
    s("encrypted key after a plain one", False, crt, key + p8(k, b"secret"))
    s("plain key after an encrypted one", False, crt, p8(k, b"secret") + key)
    # one key
    s("two keys, the right one first", False, crt, key + spare)
    s("two keys, the right one second", False, crt, spare + key)
    s("the same key twice", False, crt, key + key)
    s("another certificate's key", False, crt, spare)
    s("RSA key for an EC certificate", False, crt, p8(keys["rsa"]))
    s("certificate and key in one file", True, crt + key, crt + key)
    # chain
    s("leaf, intermediate", True, chained + inter, key)
    s("leaf, intermediate, root", True, chained + inter + root, key)
    s("leaf, root, intermediate", True, chained + root + inter, key)
    s("intermediate first", False, inter + chained, key)
    s("leaf twice", True, crt + crt, key)
    s("expired certificate", False, expired, key)
    s("not yet valid certificate", True, early, key)
    s("expired intermediate after the leaf", True, chained + expired_inter, key)
    # text around and inside the blocks
    s("CRLF", True, crlf(chained + inter), crlf(key))
    s("no final newline", True, crt.rstrip("\n"), key.rstrip("\n"))
    s("blank lines around and between", True, "\n\n" + chained + "\n\n" + inter + "\n\n", "\n\n" + key + "\n\n")
    s("comments around and between", True, "# leaf\nsubject=x\n" + chained + "# issuer\n" + inter + "end\n",
      "# key\n" + key + "end\n")
    s("trailing blanks on every line", True, crt.replace("\n", " \n"), key.replace("\n", " \n"))
    one_line = lambda pem: "\n".join([pem.split("\n")[0], "".join(pem.strip().split("\n")[1:-1]),  # noqa: E731
                                     pem.strip().split("\n")[-1]]) + "\n"
    s("base64 on one line", True, one_line(crt), one_line(key))
    s("blank line inside a block", False, crt.replace("\n", "\n\n", 2), key)
    s("blank inside the base64", False, crt[:60] + " " + crt[60:], key)
    s("CR line endings", False, crt.replace("\n", "\r"), key)
    s("byte order mark", False, "\ufeff" + crt, key)
    s("byte order mark before the key", False, crt, "\ufeff" + key)
    s("indented blocks", False, "".join("  " + line + "\n" for line in crt.splitlines()), key)
    s("certificate block cut off", False, open_block, key)
    s("a cut-off block after the leaf", False, crt + open_block, key)
    s("broken base64 after the leaf", False, crt + bad_b64, key)
    s("broken certificate after the leaf", False, crt + bad_der, key)
    s("broken certificate as the leaf", False, bad_der + crt, key)
    s("TRUSTED CERTIFICATE label", False, relabel(crt, "TRUSTED CERTIFICATE"), key)
    s("X509 CERTIFICATE label", False, relabel(crt, "X509 CERTIFICATE"), key)
    s("empty certificate file", False, "", key)
    s("empty key file", False, crt, "")
    s("no certificate, only a key", False, key, key)
    s("no key, only a certificate", False, crt, crt)

    own = certificate("self-signed", k, "self-signed", k, ca=False)
    ca = []

    def c(case, text, trusts=None):
        ca.append({"kind": "ca", "name": case, "ok": trusts is not None, "text": text, "trusts": trusts or []})

    c("one root", root, ["a"])
    c("the other root", other, ["b"])
    c("two roots", root + other, ["a", "b"])
    c("two roots, other order", other + root, ["a", "b"])
    c("the same root twice", root + root, ["a"])
    c("root and intermediate", root + inter, ["a"])
    c("CRLF", crlf(root + other), ["a", "b"])
    c("comments and blank lines", "# A\n\n" + root + "\n\n# B\n" + other + "\n", ["a", "b"])
    c("no final newline", root.rstrip("\n"), ["a"])
    c("a key beside a root", key + root, ["a"])
    c("expired root beside a good one",
      certificate("root A", root_key, "root A", root_key, ca=True, valid=past) + other, ["b"])
    c("not yet valid root beside a good one",
      certificate("root A", root_key, "root A", root_key, ca=True, valid=future) + other, ["b"])
    c("only an expired root", certificate("root A", root_key, "root A", root_key, ca=True, valid=past))
    c("only a not yet valid root", certificate("root A", root_key, "root A", root_key, ca=True, valid=future))
    c("a self-signed server certificate", own, ["c"])
    c("another server's certificate", crt, [])
    c("base64 on one line", one_line(root), ["a"])
    c("CR line endings", root.replace("\n", "\r"))
    c("empty", "")
    c("only blank lines and comments", "# nothing here\n\n")
    c("only a key", key)
    c("cut off", root.rsplit("-----END", 1)[0])
    c("a cut-off block after a root", root + open_block)
    c("broken base64 beside a root", root + bad_b64)
    c("broken certificate beside a root", root + bad_der)
    c("only a broken certificate", bad_der)
    c("byte order mark", "\ufeff" + root)
    c("TRUSTED CERTIFICATE label", relabel(root, "TRUSTED CERTIFICATE"))
    c("a trusted-label root beside a root", root + relabel(other, "TRUSTED CERTIFICATE"))

    servers = {
        "c": {"cert": own, "key": key},
        "a": {"cert": crt, "key": key},
        "b": {"cert": certificate("server B", k, "root B", other_key, ca=False), "key": key},
    }
    with open(OUT, "w", encoding="utf-8") as f:
        f.write('{"servers": %s,\n"cases": [\n%s\n]}\n'
                % (json.dumps(servers), ",\n".join(json.dumps(x) for x in server + ca)))
    print(f"{len(server)} server and {len(ca)} CA cases in {OUT}")


if __name__ == "__main__":
    main()
