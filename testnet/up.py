"""Create (on first use) and start a local testnet.

    python -m testnet.up --dir ./tn --constellations 2 --witnesses 4 [--stamps [--no-desks] [--stamp-price N]]

Witness processes are detached and keep running after this command exits;
stop them with ``python -m testnet.down --dir ./tn``. Running ``up`` again on
the same directory restarts the same witnesses on their stores and ports.

``--stamps`` on two or more constellations makes the first an unstamped payment home and every other
constellation stamp-requiring, with a ``python -m sigil.deskd`` process per witness (docs/OPERATOR_TESTNET.md,
"Paid stamps drill"); ``--no-desks`` keeps the older flavour in which every constellation requires stamps and
only the holder of ``stamp.token`` can buy them.
"""

import argparse
import json

from .launcher import Testnet


def main(argv=None) -> None:
    p = argparse.ArgumentParser(prog="python -m testnet.up")
    p.add_argument("--dir", default="./tn")
    p.add_argument("--constellations", type=int, default=2)
    p.add_argument("--witnesses", type=int, default=4)
    p.add_argument("--host", default="127.0.0.1")
    p.add_argument("--stamps", action="store_true", help="witnesses require a stamp per spend; with two or more "
                   "constellations the first is the payment home and every other one has a stamp desk per witness")
    p.add_argument("--no-desks", action="store_true", help="with --stamps: no desks, every constellation requires stamps")
    p.add_argument("--stamp-price", type=int, default=5, help="price of one stamp, in the testnet's price asset")
    args = p.parse_args(argv)

    tn = Testnet(args.dir, args.host)
    if not tn.witnesses:
        try:
            tn.create(args.constellations, args.witnesses, args.stamps, desks=False if args.no_desks else None,
                      stamp_price=args.stamp_price)
        except ValueError as exc:
            p.error(str(exc))
    tn.stop_all()  # in case a previous run left processes behind
    try:
        tn.start_all(detach=True)
    except Exception:
        tn.stop_all()
        raise
    for cid, urls in tn.directory().items():
        print(cid)
        for u in urls:
            print("  " + u)
    for i in tn.desks():
        print(f"desk {tn.witnesses[i]['desk']['name']}: {tn.witnesses[i]['desk']['url']}")
    if tn.desk_state:
        print(f"price asset: {tn.desk_state['asset']} ({tn.desk_state['price']} a stamp); "
              f"treasury wallet: {tn.desk_state['treasury']} (passphrase file {tn.desk_state['passphrase']})")
    print(f"directory: {tn.path('directory.json')}")
    print(f"registry:  {tn.path('registry.json')}")
    print(json.dumps({"pids": [w["pid"] for w in tn.witnesses],
                      "desk_pids": [tn.witnesses[i]["desk"]["pid"] for i in tn.desks()]}))


if __name__ == "__main__":
    main()
