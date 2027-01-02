"""The stamp desk daemon: sells stamps for Sigil payments (docs/design/PAID_STAMPS.md, docs/WIRE.md "Stamp desk").

    python -m sigil.deskd init --wallet DIR --directory dir.json --home CID --key desk.key --db desk.db \\
                               --public-url URL --price ASSET:AMOUNT [--max-batch N] [--passphrase-file F]
    python -m sigil.deskd run  --wallet DIR --directory dir.json --key desk.key --db desk.db \\
                               --witness URL --witness-token FILE [--witness-admin-url URL] \\
                               --public-url URL --price ASSET:AMOUNT [--host H --port P] [--passphrase-file F]
                               [--tls-cert F --tls-key F | --insecure-http] [--ca-file F] [--trusted-proxy CIDR ...]
                               [--require-refund-key]

``init`` creates the desk's wallet, its Ed25519 key and its database, and prints the ``desk``
object the witness advertises (``witnessd run --desk-config``). ``run`` serves quotes and
purchases; it holds the wallet and the key unattended, so give it ``--passphrase-file``. The
witness token is the scoped ``--stamp-token`` of the witness (it can sell stamps and nothing
else); with the witness's ``--admin-port`` the desk needs ``--witness-admin-url`` too.
"""

import argparse
import fcntl
import json
import os
import signal
import sys
import time

from . import cli, configfiles, wallet_store
from .desk import PAY_GRACE, Desk, DeskConfigError, DeskServer, DeskStore
from .ratelimit import DEFAULT_BURST
from .server import RemoteWitness, require_secure_exposure
from .witnessd import _proxy_cidr, _rate, generate_key, load_key

LOCK = ".desk.lock"


def _price(text: str) -> tuple[str, int]:
    asset, sep, amount = text.rpartition(":")
    if not sep or not asset or not amount.isdigit() or int(amount) <= 0:
        raise argparse.ArgumentTypeError("must be ASSET:AMOUNT with a positive integer amount")
    return asset, int(amount)


def _read_token(path: str) -> str:
    try:
        return configfiles.load(path, configfiles.parse_token)
    except (OSError, ValueError) as e:
        raise SystemExit(f"sigil.deskd: {e}") from None


def init(args) -> dict:
    ns = argparse.Namespace(wallet=args.wallet, directory=args.directory, home=args.home, name=args.name,
                            deep_threshold=None, no_encrypt=args.no_encrypt, passphrase_file=args.passphrase_file)
    out = cli.cmd_init(ns)
    kp = generate_key(args.key)
    DeskStore(args.db).close()
    asset, amount = args.price
    out["desk"] = {"url": args.public_url.rstrip("/"), "pk": kp.pk, "asset": asset, "amount": amount,
                   "max_batch": args.max_batch}
    return out


def _check_flags(args) -> None:
    if bool(args.tls_cert) != bool(args.tls_key):
        raise SystemExit("sigil.deskd: --tls-cert and --tls-key go together")
    try:
        require_secure_exposure([("--host", args.host)], bool(args.tls_cert), args.insecure_http)
    except ValueError as e:
        raise SystemExit(f"sigil.deskd: {e}") from None


def build_desk(args) -> tuple[Desk, str]:
    """Open the wallet (passphrase from the usual sources), the key, the database and the witness client."""
    pw = cli._passphrase(args) if wallet_store.keys_encrypted(args.wallet) else None
    if wallet_store.keys_encrypted(args.wallet) and pw is None:
        raise SystemExit("sigil.deskd: the wallet is encrypted: give --passphrase-file (or SIGIL_WALLET_PASSPHRASE)")
    wallet = wallet_store.load(args.wallet, cli._network(args.directory), pw)
    wallet.on_pledge = lambda w: wallet_store.save(w, args.wallet)
    for cid in args.trust:
        if cid not in wallet.network.registry:
            raise SystemExit(f"sigil.deskd: --trust {cid[:12]}: not in the directory (or its charter could not be verified)")
        wallet.trust(cid)
    wallet_store.save(wallet, args.wallet)
    asset, amount = args.price
    try:
        key = load_key(args.key)
    except (OSError, ValueError) as e:
        raise SystemExit(f"sigil.deskd: {e}") from None
    witness = RemoteWitness(args.witness, admin_token=_read_token(args.witness_token), cafile=args.ca_file,
                            admin_url=args.witness_admin_url)
    desk = Desk(wallet, args.wallet, DeskStore(args.db), witness, key, asset=asset, price=amount,
                payment_home=args.payment_home or wallet.home, public_url=args.public_url, max_batch=args.max_batch,
                quote_ttl=args.quote_ttl, pay_grace=args.pay_grace, starter_count=args.starter_count,
                starter_window=args.starter_window, require_refund_key=args.require_refund_key)
    desk.check_witness()
    return desk, args.wallet


def run(args) -> None:
    _check_flags(args)
    lock = os.open(os.path.join(args.wallet, LOCK), os.O_RDWR | os.O_CREAT, 0o600)
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        raise SystemExit("sigil.deskd: another desk is running on this wallet") from None
    try:
        with wallet_store.wallet_lock(args.wallet):  # the desk is the wallet's one writer while it runs
            try:
                desk, _ = build_desk(args)
            except DeskConfigError as e:
                raise SystemExit(f"sigil.deskd: {e}") from None
            recovered = desk.recover()
            server = DeskServer(desk, args.host, args.port, rate_limit=args.rate_limit, rate_burst=args.rate_burst,
                                tls_cert=args.tls_cert, tls_key=args.tls_key,
                                trusted_proxies=args.trusted_proxy)
            stopping = []
            signal.signal(signal.SIGTERM, lambda *_: stopping.append(1))
            signal.signal(signal.SIGINT, lambda *_: stopping.append(1))
            server.start()
            print(f"desk {desk.key.pk[:12]} for witness {desk.witness.pk[:12]} listening on {server.url} "
                  f"(recovered {recovered})", flush=True)
            while not stopping:
                time.sleep(0.1)
            print("stopping", flush=True)
            server.stop()
            desk.store.close()
            print("stopped", flush=True)
    finally:
        os.close(lock)


def main(argv=None) -> None:
    p = argparse.ArgumentParser(prog="python -m sigil.deskd", description="Sigil stamp desk")
    sub = p.add_subparsers(dest="cmd", required=True)

    def common(s):
        s.add_argument("--wallet", required=True)
        s.add_argument("--directory", required=True)
        s.add_argument("--key", required=True, help="the desk's Ed25519 key file")
        s.add_argument("--db", required=True, help="the desk's database (desk.db)")
        s.add_argument("--public-url", required=True, help="where buyers reach this desk (advertised by the witness)")
        s.add_argument("--price", type=_price, required=True, metavar="ASSET:AMOUNT", help="price of one stamp")
        s.add_argument("--max-batch", type=int, default=64)
        s.add_argument("--passphrase-file", metavar="FILE")

    i = sub.add_parser("init", help="create the desk wallet, key and database")
    common(i)
    i.add_argument("--home", required=True, help="constellation where the desk is paid")
    i.add_argument("--name", default="desk")
    i.add_argument("--no-encrypt", action="store_true")

    r = sub.add_parser("run", help="serve the desk")
    common(r)
    r.add_argument("--witness", required=True, metavar="URL", help="the witness whose stamps are sold")
    r.add_argument("--witness-token", required=True, metavar="FILE", help="its scoped --stamp-token")
    r.add_argument("--witness-admin-url", metavar="URL", help="its --admin-port listener, if it has one")
    r.add_argument("--payment-home", metavar="CID", help="home of the quote addresses (default: the wallet's home)")
    r.add_argument("--trust", action="append", default=[], metavar="CID",
                   help="also accept payments made of coins of this constellation (repeatable); a desk must "
                        "trust the constellations its buyers pay from, e.g. its witness's own")
    r.add_argument("--quote-ttl", type=int, default=900)
    r.add_argument("--pay-grace", type=int, default=PAY_GRACE,
                   help="seconds after a quote expired during which a payment for it is still honoured (default 12 h)")
    r.add_argument("--starter-count", type=int, default=3, help="free stamps per client per window (0: none)")
    r.add_argument("--starter-window", type=int, default=86_400)
    r.add_argument("--require-refund-key", action="store_true",
                   help="refuse to refund a payment that does not commit to a refund key (buyers from before it get "
                        "their stamps but no refund; PAID_STAMPS 15.6)")
    r.add_argument("--host", default="127.0.0.1")
    r.add_argument("--port", type=int, default=7200)
    r.add_argument("--rate-limit", type=_rate, default=None)
    r.add_argument("--rate-burst", type=int, default=DEFAULT_BURST)
    r.add_argument("--tls-cert", metavar="FILE")
    r.add_argument("--tls-key", metavar="FILE")
    r.add_argument("--insecure-http", action="store_true")
    r.add_argument("--trusted-proxy", metavar="CIDR", action="append", default=[], type=_proxy_cidr,
                   help="a reverse proxy (an IP network, repeatable) whose X-Forwarded-For names the client "
                        "for the rate limit and the starter allowance; ignored from any other peer")
    r.add_argument("--ca-file", metavar="FILE", help="CA bundle for an https:// witness")

    args = p.parse_args(argv)
    if args.cmd == "init":
        try:
            print(json.dumps(init(args), indent=1))
        except (cli.CliError, wallet_store.PassphraseError, FileExistsError) as e:
            raise SystemExit(f"sigil.deskd: {e}") from None
    else:
        run(args)


if __name__ == "__main__":
    main(sys.argv[1:])
