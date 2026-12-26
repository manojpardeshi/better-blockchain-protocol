"""Read-only checks of a published testnet directory against its charter registry.

    python -m testnet.preflight --registry registry.json --directory directory.json

Only GET /v0/info and GET /v0/charters/<cid> are sent, plus (for a member that advertises stamps) one
tokenless POST /v0/sell_stamp, which must be refused. For a member that advertises a stamp desk, the desk
is checked too: GET /v0/desk/info must answer and agree with the advertisement (key, witness, price,
stamp key), and one POST /v0/desk/quote for one stamp must return a quote signed by the advertised desk key
at the advertised price (``--no-desk-quote`` skips it: a quote leaves an unpaid row at the desk, which
expires by itself and is counted against this client's open-quote cap meanwhile). This is a configuration
and reachability check, not a safety proof or a replacement for operator drills.

With ``--require-tls`` (release gate A2, docs/RELEASE_GATES.md) the check also
fails when a public endpoint is not ``https://``, when its certificate does not
verify (system trust, or the directory's top-level ``"ca"``: a path relative to
the directory file, or PEM text), and when an unauthenticated operator call on
the public endpoint is not refused (one harmless POST per endpoint, see
``_operator_call_refused``).
"""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import http.client
import math
import os
import secrets
import socket
import ssl
import tempfile
from urllib.parse import urlsplit

from sigil.charter import Registry
from sigil.encoding import load_unique_json
from sigil.desk import verify_quote
from sigil.server import RemoteStandby, RemoteWitness, Unreachable, split_member_url, tls_client_context
from sigil.stampdesk_client import DeskClient, DeskRefusal
from sigil.witness import Rejected


def _url_error(url, allow_http: bool) -> str | None:
    if not isinstance(url, str):
        return "URL must be a string"
    try:
        parsed = urlsplit(url)
        port = parsed.port  # validates the port before attempting a request
    except ValueError:
        return "malformed URL"
    if (parsed.scheme not in ("http", "https") or not parsed.hostname or parsed.username is not None
            or parsed.password is not None or parsed.path not in ("", "/") or parsed.query or parsed.fragment
            or port == 0):
        return "expected a root http(s) URL without credentials, path, query or fragment"
    try:
        split_member_url(url)  # the clients' own parser: backslash, zone id, whitespace, empty port
    except ValueError:
        return "expected a root http(s) URL without credentials, path, query or fragment"
    if parsed.scheme == "http" and not allow_http:
        return "public directory URL must use HTTPS (use --allow-http for a local or protected testnet)"
    return None


def _tls_problem(url: str, cafile: str | None, timeout: float) -> str | None:
    """Why a TLS handshake with ``url`` fails verification (chain or host name), else ``None``.

    A connection failure is not reported here: the info read reports an unreachable endpoint.
    """
    parsed = urlsplit(url)
    try:
        raw = socket.create_connection((parsed.hostname, parsed.port or 443), timeout)
    except OSError:
        return None
    try:
        with tls_client_context(cafile).wrap_socket(raw, server_hostname=parsed.hostname):
            return None
    except ssl.SSLCertVerificationError as exc:
        return f"certificate does not verify: {exc.verify_message or exc}"
    except (ssl.SSLError, OSError) as exc:
        return f"TLS handshake failed: {getattr(exc, 'reason', None) or exc}"
    finally:
        raw.close()


# The unauthenticated operator probe. ``settled`` is an operator call on both daemons
# (ADMIN_METHODS and STANDBY_ADMIN_METHODS) whose only effect is to *read* the settled-record
# list (``Witness.settled_records``), so even a misconfigured server that accepted it without
# authentication would change no state; ``freeze``, ``adopt``, ``standby``, ``succeed`` and
# ``probe`` would all mutate. It is sent with no ``Authorization`` header and an empty object:
# the daemons check the operator token (or refuse on a deployment with a separate admin
# listener) before reading the body, so a correct deployment answers 403 either way.
_OPERATOR_PROBE_PATH = "/v0/settled"


def _operator_call_refused(url: str, cafile: str | None, timeout: float) -> str | None:
    """``None`` if an unauthenticated operator call on the public ``url`` is refused (HTTP 401
    or 403), else what was seen instead. An unreachable endpoint is reported by the info read."""
    parsed = urlsplit(url)
    if parsed.scheme == "https":
        conn = http.client.HTTPSConnection(parsed.hostname, parsed.port, timeout=timeout,
                                           context=tls_client_context(cafile))
    else:
        conn = http.client.HTTPConnection(parsed.hostname, parsed.port, timeout=timeout)
    try:
        conn.request("POST", _OPERATOR_PROBE_PATH, body=b"{}", headers={"Content-Type": "application/json"})
        status = conn.getresponse().status  # redirects are not followed
    except (OSError, http.client.HTTPException):
        return None
    finally:
        conn.close()
    if status in (401, 403):
        return None
    return f"HTTP {status}"


def _desk_errors(client, info: dict, label: str, *, timeout: float, cafile: str | None, quote: bool,
                 require_tls: bool) -> list[str]:
    """Problems with the stamp desk a witness advertises: reachable, same as advertised, a quote obtainable.

    Messages carry only fixed phrases and the exception class, never text from the desk.
    """
    adv = getattr(client, "desk", None)
    if info.get("desk") is not None and adv is None:
        return [f"{label}: malformed desk advertisement in /v0/info"]
    if adv is None:
        return []
    label = f"{label} desk {adv['url']}"
    if require_tls and not adv["url"].startswith("https://"):
        return [f"{label}: TLS required: public endpoint is not https"]
    desk = DeskClient(adv["url"], timeout, cafile=cafile)
    try:
        dinfo = desk.info()
    except (Unreachable, DeskRefusal, ValueError) as exc:
        return [f"{label}: desk unreachable ({type(exc).__name__})"]
    key = client.stamps.public if getattr(client, "stamps", None) is not None else None
    stamp_key = {"n": format(key["n"], "x"), "e": format(key["e"], "x")} if key else None
    if not (dinfo.get("pk") == adv["pk"] and dinfo.get("witness_pk") == client.pk
            and dinfo.get("price") == {"asset": adv["asset"], "amount": adv["amount"]}
            and dinfo.get("max_batch") == adv["max_batch"] and dinfo.get("stamp_key") == stamp_key):
        return [f"{label}: desk advertisement mismatch: its own description differs from what its witness advertises"]
    if not quote:
        return []
    try:
        q = desk.call("quote", {"purchase_id": secrets.token_hex(32), "count": 1})
    except (Unreachable, DeskRefusal, ValueError) as exc:
        return [f"{label}: desk quote not obtainable ({type(exc).__name__})"]
    if not (isinstance(q, dict) and verify_quote(q, adv["pk"]) and q.get("asset") == adv["asset"]
            and q.get("amount") == adv["amount"] and q.get("count") == 1):
        return [f"{label}: desk quote not obtainable: not signed by the advertised key or not at the advertised price"]
    return []


def check(directory: dict, registry: Registry, *, timeout: float = 3.0,
          allow_http: bool = False, require_tls: bool = False, cafile: str | None = None,
          desk_quote: bool = True) -> list[str]:
    """Return every configuration or endpoint mismatch; only the harmless, unauthenticated
    operator probe of ``require_tls`` (see ``_operator_call_refused``) is ever a POST."""
    errors = []
    if not isinstance(directory, dict) or not isinstance(directory.get("constellations"), dict):
        return ["directory must contain a constellations object"]
    groups = directory["constellations"]
    committees = directory.get("committees", {})
    if not isinstance(committees, dict):
        return ["directory committees must be an object"]
    if not groups:
        errors.append("directory has no constellations")
    for cid in committees:
        if cid not in groups:
            errors.append(f"{cid}: committee has no constellation entry")

    used_endpoints = set()
    for cid, urls in groups.items():
        if not isinstance(cid, str) or not cid.isalnum():
            errors.append(f"{cid!r}: invalid constellation ID")
            continue
        charter = registry.latest(cid)
        if charter is None:
            errors.append(f"{cid}: missing verified registry chain")
            continue
        expected_chain = registry.chain(cid)
        checkpoint_required = any("checkpoint" in entry["body"] for entry in expected_chain)
        expected = [("witness", charter["witnesses"], urls)]
        committee_keys = charter.get("successor", {}).get("committee", [])
        committee_urls = committees.get(cid, [])
        if cid in committees and not committee_keys:
            errors.append(f"{cid}: directory lists a committee absent from the current charter")
        if committee_keys or cid in committees:
            expected.append(("standby", committee_keys, committee_urls))
        for role, keys, endpoints in expected:
            if not isinstance(endpoints, list):
                errors.append(f"{cid} {role}: URLs must be a list")
                continue
            if len(endpoints) != len(keys):
                errors.append(f"{cid} {role}: expected {len(keys)} URLs, got {len(endpoints)}")
            found = []
            for url in endpoints:
                bad = _url_error(url, allow_http)
                if bad:
                    errors.append(f"{cid} {role} {url!r}: {bad}")
                    continue
                parsed = urlsplit(url)
                # Root URLs with a slash, host case changes, or an explicit
                # default port still address the same daemon.
                endpoint = (parsed.scheme, parsed.hostname,
                            parsed.port or (443 if parsed.scheme == "https" else 80))
                if endpoint in used_endpoints:
                    errors.append(f"{cid} {role} {url}: URL reused in directory")
                    continue
                used_endpoints.add(endpoint)
                if require_tls:
                    if parsed.scheme != "https":
                        errors.append(f"{cid} {role} {url}: TLS required: public endpoint is not https")
                        continue
                    problem = _tls_problem(url, cafile, timeout)
                    if problem:
                        errors.append(f"{cid} {role} {url}: {problem}")
                        continue
                    rejected = _operator_call_refused(url, cafile, timeout)
                    if rejected:
                        errors.append(f"{cid} {role} {url}: unauthenticated operator call on the public "
                                      f"endpoint was not refused ({rejected})")
                try:
                    tls = {} if cafile is None else {"cafile": cafile}
                    client = (RemoteStandby if role == "standby" else RemoteWitness)(url, timeout=timeout, **tls)
                    info = client._info()
                    chain = client.chain(cid)
                except Exception as exc:
                    errors.append(f"{cid} {role} {url}: unreachable or malformed reply ({exc})")
                    continue
                if (info.get("role") == "standby") != (role == "standby"):
                    errors.append(f"{cid} {role} {url}: wrong daemon role")
                if info.get("constellation") != cid or info.get("version") != charter["version"]:
                    errors.append(f"{cid} {role} {url}: advertised constellation/version differs from registry")
                if info.get("pk") != client.pk:
                    errors.append(f"{cid} {role} {url}: public key changed between info reads")
                if info.get("frozen") or info.get("fenced"):
                    errors.append(f"{cid} {role} {url}: member is frozen or fenced")
                features = info.get("features")
                if checkpoint_required and ("checkpoint" not in client.features
                                            or not isinstance(features, list) or "checkpoint" not in features):
                    errors.append(f"{cid} {role} {url}: checkpointed charter requires checkpoint feature")
                if client.pk not in keys:
                    errors.append(f"{cid} {role} {url}: public key is not in current charter")
                if info.get("stamps") is not None:
                    try:  # stamps are sold only to the operator or a desk (docs/design/PAID_STAMPS.md)
                        client.sell_stamp(2)
                        errors.append(f"{cid} {role} {url}: sells stamps without a token")
                    except Unreachable:
                        pass
                    except Rejected as exc:
                        if "admin" not in str(exc):
                            errors.append(f"{cid} {role} {url}: sell_stamp refused for another reason than the token ({exc})")
                if role == "witness":
                    errors.extend(_desk_errors(client, info, f"{cid} {role} {url}", timeout=timeout, cafile=cafile,
                                               quote=desk_quote, require_tls=require_tls))
                found.append(client.pk)
                if chain != expected_chain:
                    errors.append(f"{cid} {role} {url}: served charter chain differs from registry")
            if len(found) != len(set(found)):
                errors.append(f"{cid} {role}: duplicate public key among endpoints")
            if set(found) != set(keys):
                errors.append(f"{cid} {role}: endpoint keys do not match current charter")
    return errors


_ERROR_CODES = (
    ("directory must contain", "invalid_directory"),
    ("directory committees must be", "invalid_committees"),
    ("directory has no constellations", "empty_directory"),
    ("TLS required: public endpoint", "tls_required"),
    ("certificate does not verify", "certificate_not_verified"),
    ("TLS handshake failed", "tls_handshake_failed"),
    ("unauthenticated operator call", "public_operator_call_not_refused"),
    ("malformed desk advertisement", "desk_advertisement_malformed"),
    ("desk unreachable", "desk_unreachable"),
    ("desk advertisement mismatch", "desk_advertisement_mismatch"),
    ("desk quote not obtainable", "desk_quote_failed"),
    ("committee has no constellation entry", "orphan_committee"),
    ("invalid constellation ID", "invalid_constellation_id"),
    ("missing verified registry chain", "missing_registry_chain"),
    ("directory lists a committee absent", "unexpected_committee"),
    ("URLs must be a list", "invalid_endpoint_list"),
    (" URLs, got ", "endpoint_count_mismatch"),
    ("URL reused in directory", "reused_endpoint_url"),
    ("unreachable or malformed reply", "endpoint_unreachable_or_malformed"),
    ("wrong daemon role", "wrong_daemon_role"),
    ("advertised constellation/version differs", "wrong_constellation_or_version"),
    ("public key changed between info reads", "unstable_public_key"),
    ("member is frozen or fenced", "frozen_or_fenced_member"),
    ("checkpointed charter requires checkpoint feature", "missing_checkpoint_feature"),
    ("public key is not in current charter", "unexpected_public_key"),
    ("sells stamps without a token", "open_stamp_sales"),
    ("sell_stamp refused for another reason", "stamp_gate_unexpected"),
    ("served charter chain differs", "charter_chain_mismatch"),
    ("duplicate public key among endpoints", "duplicate_public_key"),
    ("endpoint keys do not match", "endpoint_keys_mismatch"),
)


def _report_error(error: str) -> str:
    """Reduce a diagnostic to a code; never copy untrusted URLs or replies."""
    if "URL must be a string" in error or "malformed URL" in error or "expected a root http(s) URL" in error or "public directory URL must use HTTPS" in error:
        return "invalid_endpoint_url"
    return next((code for marker, code in _ERROR_CODES if marker in error), "check_failed")


def _write_report(path: str, *, registry_hash: str | None, directory_hash: str | None,
                  errors: list[str]) -> None:
    report = {
        "schema_version": 1,
        "checked_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z"),
        "success": not errors,
        "errors": errors,
        "registry_sha256": registry_hash,
        "directory_sha256": directory_hash,
    }
    # Replace atomically so an interrupted run cannot leave a partial report.
    directory = os.path.dirname(os.path.abspath(path))
    temp_path = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=directory,
                                         prefix=".preflight-", suffix=".json", delete=False) as stream:
            temp_path = stream.name
            json.dump(report, stream, indent=2)
            stream.write("\n")
        os.replace(temp_path, path)
    finally:
        if temp_path is not None and os.path.exists(temp_path):
            os.unlink(temp_path)


def _directory_ca(directory, directory_path: str) -> str | None:
    """The directory's ``"ca"`` (PEM text, or a path relative to the directory file), else ``None``."""
    ca = directory.get("ca") if isinstance(directory, dict) else None
    if ca is None:
        return None
    if not isinstance(ca, str) or not ca:
        raise ValueError('directory "ca" must be a path or PEM text')
    if "-----BEGIN" in ca:
        return ca
    path = ca if os.path.isabs(ca) else os.path.join(os.path.dirname(os.path.abspath(directory_path)), ca)
    if not os.path.isfile(path):
        raise ValueError(f'directory "ca": no such file: {path}')
    return path


def _read_inputs_with_hashes(registry_path: str, directory_path: str):
    """Parse the same bytes whose hashes are recorded in the evidence report."""
    hashes = [None, None]
    contents = []
    first_error = None
    for index, path in enumerate((registry_path, directory_path)):
        try:
            with open(path, "rb") as stream:
                data = stream.read()
            hashes[index] = hashlib.sha256(data).hexdigest()
            contents.append(load_unique_json(data))
        except (OSError, ValueError, TypeError) as exc:
            contents.append(None)
            if first_error is None:
                first_error = exc
    return contents, hashes, first_error


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(prog="python -m testnet.preflight")
    parser.add_argument("--registry", required=True, help="agreed charter registry JSON")
    parser.add_argument("--directory", required=True, help="published network directory JSON")
    parser.add_argument("--timeout", type=float, default=3.0, help="per socket timeout in seconds")
    parser.add_argument("--allow-http", action="store_true", help="allow HTTP for a local or protected testnet")
    parser.add_argument("--require-tls", action="store_true",
                        help="also fail unless every public endpoint is https with a verifying certificate "
                             "(system trust or the directory's \"ca\") and refuses an unauthenticated operator call")
    parser.add_argument("--no-desk-quote", action="store_true",
                        help="do not ask an advertised stamp desk for a quote (a quote leaves an unpaid row at the desk)")
    parser.add_argument("--report-json", metavar="PATH", help="write a redacted JSON evidence report")
    args = parser.parse_args(argv)
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("--timeout must be a positive finite number")
    if args.require_tls and args.allow_http:
        parser.error("--require-tls contradicts --allow-http")
    if args.report_json and os.path.exists(args.report_json):
        if any(os.path.samefile(args.report_json, path)
               for path in (args.registry, args.directory) if os.path.exists(path)):
            parser.error("--report-json must not overwrite an input file")
    hashes = [None, None]
    try:
        if args.report_json:
            contents, hashes, read_error = _read_inputs_with_hashes(args.registry, args.directory)
            if read_error is not None:
                raise read_error
        else:
            contents = []
            for path in (args.registry, args.directory):
                with open(path, "rb") as stream:
                    contents.append(load_unique_json(stream.read()))
        registry = Registry()
        for cid, chain in contents[0].items():
            registry.add_chain(cid, chain)
        directory = contents[1]
        cafile = _directory_ca(directory, args.directory)
    except (OSError, ValueError, TypeError, KeyError, AttributeError, IndexError) as exc:
        print(f"preflight: invalid input: {exc}")
        if args.report_json:
            try:
                _write_report(args.report_json, registry_hash=hashes[0],
                              directory_hash=hashes[1], errors=["invalid_input"])
            except OSError as report_exc:
                print(f"preflight: report write failed: {report_exc}")
        return 1
    errors = check(directory, registry, timeout=args.timeout, allow_http=args.allow_http,
                   require_tls=args.require_tls, cafile=cafile, desk_quote=not args.no_desk_quote)
    for error in errors:
        print(f"FAIL {error}")
    if args.report_json:
        try:
            _write_report(args.report_json, registry_hash=hashes[0],
                          directory_hash=hashes[1], errors=[_report_error(error) for error in errors])
        except OSError as exc:
            print(f"preflight: report write failed: {exc}")
            return 1
    if errors:
        print(f"preflight: {len(errors)} problem(s)")
        return 1
    print("preflight: directory endpoints match the verified registry")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
