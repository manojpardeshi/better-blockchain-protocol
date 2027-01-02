"""Check what an operator and a client see of one running TLS witness (Rust or Python daemon).

    python deploy/tests/https_smoke.py --url https://localhost:7443 --ca config/ca.pem \
        --admin-url https://localhost:7900 --token-file secrets/admin-token [--constellation CID] [--pk HEX]

* GET /v0/info over HTTPS verifies against the CA, names the constellation (and the witness key if given);
* the same request with the system trust roots (no CA) is REFUSED: the certificate really is checked;
* an operator call (POST /v0/settled) on the public port is refused with 403, even with the token;
* the admin listener refuses it without the token and serves it with the token.

Prints the witness public key on success (the container smoke test compares it across restarts); exits
non-zero and says which check failed otherwise. Standard library only.
"""

import argparse
import json
import ssl
import sys
import urllib.error
import urllib.request


def request(url, path, ca=None, body=None, token=None, timeout=10):
    """``(status, parsed JSON)``; an HTTP error status is returned, a connection or TLS error raises."""
    headers = {"Content-Type": "application/json"}
    if token:
        headers["Authorization"] = f"Bearer {token}"
    data = None if body is None else json.dumps(body).encode()
    req = urllib.request.Request(url + path, data=data, headers=headers)
    ctx = ssl.create_default_context(cafile=ca) if url.startswith("https") else None
    try:
        with urllib.request.urlopen(req, timeout=timeout, context=ctx) as r:
            return r.status, json.loads(r.read())
    except urllib.error.HTTPError as e:
        return e.code, json.loads(e.read() or b"null")


def info(url, ca):
    code, out = request(url, "/v0/info", ca)
    if code != 200 or not isinstance(out, dict) or "ok" not in out:
        raise AssertionError(f"GET {url}/v0/info: {code} {out}")
    return out["ok"]


def check(url, ca, admin_url=None, token_file=None, constellation=None, pk=None):
    """Run the checks above; return the witness public key."""
    got = info(url, ca)
    if constellation is not None and got.get("constellation") != constellation:
        raise AssertionError(f"/v0/info names constellation {got.get('constellation')}, expected {constellation}")
    if pk is not None and got.get("pk") != pk:
        raise AssertionError(f"/v0/info names witness {got.get('pk')}, expected {pk}")
    if url.startswith("https"):
        try:
            request(url, "/v0/info", None)  # no CA: the system roots do not know the throwaway CA
        except (ssl.SSLError, urllib.error.URLError) as e:
            reason = e.reason if isinstance(e, urllib.error.URLError) else e
            if not isinstance(reason, ssl.SSLError):
                raise AssertionError(f"expected a certificate verification failure without the CA, got {e!r}")
        else:
            raise AssertionError(f"{url} was accepted without the constellation CA: the certificate is not verified")
    if admin_url:
        with open(token_file) as f:
            token = f.read().strip()
        code, out = request(url, "/v0/settled", ca, {}, token)
        if code != 403:
            raise AssertionError(f"POST {url}/v0/settled with the token: {code} {out}; the public port must refuse operator calls")
        for bad in (None, "wrong"):
            code, out = request(admin_url, "/v0/settled", ca, {}, bad)
            if code != 403:
                raise AssertionError(f"POST {admin_url}/v0/settled with token {bad!r}: {code} {out}, expected 403")
        code, out = request(admin_url, "/v0/settled", ca, {}, token)
        if code != 200:
            raise AssertionError(f"POST {admin_url}/v0/settled with the token: {code} {out}, expected 200")
    return got.get("pk")


def main(argv=None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--url", required=True)
    p.add_argument("--ca", help="CA bundle (PEM) that signed the server certificate")
    p.add_argument("--admin-url")
    p.add_argument("--token-file")
    p.add_argument("--constellation")
    p.add_argument("--pk")
    a = p.parse_args(argv)
    if bool(a.admin_url) != bool(a.token_file):
        p.error("--admin-url and --token-file go together")
    try:
        print(check(a.url, a.ca, a.admin_url, a.token_file, a.constellation, a.pk))
    except (AssertionError, OSError, ValueError) as e:
        print(f"FAIL: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
