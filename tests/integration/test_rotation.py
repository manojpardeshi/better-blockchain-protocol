"""Scenario 5: rotating a live mixed constellation (admin token), with CLI wallets on both sides.

The operator rotates R from four old members (Rust and Python) to four new ones,
one of which re-uses an old Rust member's key in a Python process. Wallets keep
paying across the rotation and deep-confirm history sealed by both versions.
"""

import json
import os
import signal
import time
from unittest.mock import patch

from sigil import KeyPair, locks, model, wallet_store
from sigil.charter import taken_over, verify_chain
from sigil.server import RemoteNetwork, RemoteStandby, RemoteWitness
from sigil.swap import propose_swap
from sigil.wallet import SealFailed, Wallet, mirror_acks, request_seal
from sigil.witness import Rejected
from tests.integration.harness import MIXED, IntegrationCase, manual_spend


class RotationTests(IntegrationCase):
    def test_rotation_avoids_partial_checkpoint_when_settled_replies_are_lost(self):
        """Real witness processes can finish a handover after partial SETTLED loss."""
        c = self.c
        R, old = c.constellation("partial-checkpoint", ["python"] * 4)
        net = self.net({R: c.urls(old)})
        owner = KeyPair.generate()
        parcel = model.parcel(R, "x", 1, locks.sig(owner.pk), "partial-checkpoint")
        sigil = model.sigil_of(parcel)
        header = {"inputs": [[sigil, 0]], "body": "c" * 64}
        tid = model.transition_id(header)
        unlock = locks.empty_unlock(int(time.time()) + 1000)
        unlock["sigs"][owner.pk] = locks.sign_unlock(owner, sigil, tid, unlock["expires"])
        req = {"sigil": sigil, "header": header, "home": R, "lock": parcel["lock"],
               "salt": parcel["salt"], "unlock": unlock}
        seal = model.seal_from_votes([w.spend(req) for w in net.witnesses(R)])
        cert = {"header": header, "inputs": [{"parcel": {"home": R, "lock": parcel["lock"],
                                                 "salt": parcel["salt"]}, "seal": seal}]}
        for w in net.witnesses(R)[:2]:
            w.settle(cert)
        new = c.add_members(R, ["python"] * 4, c.admin())
        c.start_all(new)
        for i in new:
            c.witnesses[i]["pending"] = False
        old_urls = c.urls(old)
        original = RemoteWitness.settled_records

        def unreliable_settled(member):
            if member.url in old_urls[2:]:
                raise Rejected("SETTLED reply lost")
            return original(member)

        with patch.object(RemoteWitness, "settled_records", unreliable_settled):
            self.assertEqual(net.rotate(R, c.urls(new), c.token), 1)
        self.assertIsNone(net.registry.latest(R).get("checkpoint"))
        self.assertEqual({RemoteWitness(u).version for u in c.urls(new)}, {1})

    def test_rotation_of_a_live_constellation(self):
        c = self.c
        R, old = c.constellation("rotor", MIXED, start=False)
        H, h_idx = c.constellation("haven", ["python", "rust", "python", "rust"], start=False)
        c.start_all(old + h_idx)
        old_urls, h_urls = c.urls(old), c.urls(h_idx)
        self.write_directory({R: old_urls, H: h_urls})

        for who, home in (("alice", R), ("bob", H), ("carol", R), ("dave", R)):
            self.cli(who, "init", "--home", home, "--name", who)
        usd = self.cli("alice", "issue", "USD", "1000")["asset"]
        for payee, amount in (("bob", 100), ("carol", 50), ("dave", 30), ("dave", 10)):
            pay, _ = self.cli_pay("alice", payee, usd, amount)
            self.cli(payee, "receive", pay, "--deep")
        first_input = self.load_wallet("bob").dossier.transitions
        v0_sigils = {s for tx in first_input.values() for s, _g in tx["header"]["inputs"]}

        # Without the admin token nobody can rotate, and no member freezes.
        new_urls = self._new_members(R, old[0])
        operator = RemoteNetwork({R: old_urls}, timeout=10)
        with self.assertRaises(RuntimeError):
            operator.rotate(R, new_urls, "wrong-token")
        self.assertFalse(any(RemoteWitness(u)._get("info")["frozen"] for u in old_urls))
        # The operator rotates R; payments in flight elsewhere are unaffected.
        self.assertEqual(operator.rotate(R, new_urls, c.token), 1)
        c.write_chain(R, operator.registry.chain(R))
        for u in old_urls:
            info = RemoteWitness(u)._get("info")
            self.assertTrue(info["frozen"] and info["version"] == 0, u)
        for u in new_urls:
            self.assertEqual(RemoteWitness(u).version, 1)

        # A wallet still pointed at the old members cannot pay (they are frozen), and loses nothing.
        stale = self.write_directory({R: old_urls, H: h_urls}, self.file("stale-directory.json"))
        self.write_directory({R: new_urls, H: h_urls})
        err = self.cli("dave", "pay", self.address_file("bob"), usd, 25, "--out", self.file("x.json"),
                       directory=stale, ok=False)
        self.assertEqual(err["error"], "SealFailed")
        self.assertEqual(self.cli_balance("dave", usd), 40)

        # After the rotation: v1 seals, with history sealed by v0 deep-confirmed against v1.
        pay, _ = self.cli_pay("alice", "bob", usd, 70)                  # alice's change: sealed by v0, spent in v1
        self.cli("bob", "receive", pay, "--deep")
        pay, _ = self.cli_pay("carol", "bob", usd, 50)                  # a parcel made under v0, spent under v1
        self.cli("bob", "receive", pay, "--deep")
        pay, _ = self.cli_pay("dave", "carol", usd, 5)                  # dave's other parcel
        self.cli("carol", "receive", pay, "--deep")
        self.cli("erin", "init", "--home", R, "--name", "erin")         # a wallet born after the rotation
        pay, _ = self.cli_pay("alice", "erin", usd, 20)
        self.cli("erin", "receive", pay, "--deep")
        erin = self.load_wallet("erin")
        # alice's change chain runs through seals of both versions; v1's members confirmed them all.
        self.assertEqual({s["version"] for s in erin.dossier.seals.values()}, {0, 1})
        self.assertEqual(len(erin._confirmed), len(erin.dossier.seals))
        self.assertEqual(len(erin.network.registry.chain(R)), 2)

        # The re-used key (a Python process now) brought its Rust predecessor's votes: for every
        # input sealed under v0 it holds the same binding, and no other.
        reused = RemoteWitness(new_urls[0])
        self.assertEqual(reused.pk, RemoteWitness(old_urls[0]).pk)
        for s in v0_sigils:
            st = reused.status(s)
            if st["votes"]:
                self.assertEqual({v["tid"] for v in st["votes"]}, {st["tid"]}, s)
        self.assertTrue(any(v["version"] == 0 for s in v0_sigils for v in reused.status(s)["votes"]))

        balances = {w: self.cli_balance(w, usd) for w in ("alice", "bob", "carol", "dave", "erin")}
        self.assertEqual(balances, {"alice": 720, "bob": 220, "carol": 5, "dave": 35, "erin": 20})
        self.check_invariants({w: self.load_wallet(w) for w in ("alice", "bob", "carol", "dave", "erin")})

    def test_cooperative_rotation_of_a_home_with_a_committee(self):
        """A rotation of a version with a successor committee: the members freeze and sign, the
        committee co-signs (the authority over the successor), the new members adopt both the
        members' and the committee's evidence, and a new committee stands by for version 1."""
        c = self.c
        S, old = c.constellation("heir", MIXED, committee=["rust", "python", "python", "rust"],
                                 dead_man=86400, start=False)
        ks = c.indices(S, role="standby")
        c.start_all(old + ks)
        committee = c.urls(ks)
        net = self.net({S: c.urls(old)}, committees={S: committee})
        alice, bob = Wallet("alice", net, S), Wallet("bob", net, S)
        carol = Wallet("carol", net, S, deep_threshold=1)
        usd = alice.issue("USD", 1000)
        alice.pay(bob, usd, 100)
        # A payment in flight during the rotation: mirrored, and voted by two members only.
        header, body, _ = alice.prepare(*alice.payment_outputs(usd, 25, carol.address()))
        unlocks = alice.authorise(header, body)
        s = header["inputs"][0][0]
        p = alice.dossier.output(body["inputs"][0])
        req = {"sigil": s, "header": header, "home": S, "lock": p["lock"], "salt": p["salt"], "unlock": unlocks[s]}
        req["mirror"] = mirror_acks(net, req)
        for w in net.witnesses(S)[:2]:
            w.spend(req)

        new = c.add_members(S, ["python", "rust", "rust", "python"], c.admin())
        nk = c.add_standbys(S, ["python", "rust", "python", "rust"], c.admin())
        c.start_all(new + nk)
        for i in new:
            c.witnesses[i]["pending"] = False
        self.assertEqual(net.rotate(S, c.urls(new), c.token, committee_urls=c.urls(nk), dead_man=86400), 1)
        chain = net.registry.chain(S)
        self.assertTrue(verify_chain(S, chain))
        self.assertFalse(taken_over(chain, 0), "a cooperative rotation is not a takeover")
        self.assertTrue(all(RemoteWitness(u)._get("info")["frozen"] for u in c.urls(old)))
        self.assertTrue(all(RemoteStandby(u).info()["fenced"] for u in committee))
        self.assertEqual({RemoteStandby(u).version for u in c.urls(nk)}, {1})

        # The registry file still holds version 0 only. Killed and restarted now, the new members
        # and standby members still know version 1: each kept the chain it learned (by gossip,
        # ADOPT or STANDBY) in its store. Before, a new member refused to vote ("own charter
        # version unknown") until someone gossiped the chain to it again.
        for i in new + nk:
            c.restart(i)
        for u in c.urls(new) + c.urls(nk):
            self.assertEqual(len(RemoteStandby(u).charters()[S]), 2, u)
        self.assertEqual({RemoteStandby(u).version for u in c.urls(nk)}, {1})

        # The in-flight payment completes under version 1 (re-authorising the same tid), with
        # acks from the new committee; history sealed by v0 is deep-confirmed against v1.
        again = alice.authorise(header, body)
        alice.seal(header, body, again)
        tid = alice.finalise(header, body, again)
        self.assertEqual(alice.dossier.seals[model.seal_key(s, tid)]["version"], 1)
        carol.receive(alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        bob.pay(carol, usd, 40)
        alice.pay(bob, usd, 5)
        self.assertEqual({w.name: w.balance(usd) for w in (alice, bob, carol)},
                         {"alice": 870, "bob": 65, "carol": 65})
        self.check_invariants({w.name: w for w in (alice, bob, carol)})

    def test_deep_confirmation_settles_a_contested_record_after_rotation(self):
        """An owner bound two transitions of one parcel at different members (one sealed); after
        a rotation the new members cannot tell which one sealed (SPEC §5.4: contested). A holder
        paid with the sealed one deep-confirms, presenting its seal, which settles the record."""
        c = self.c
        R, old = c.constellation("rotor", MIXED)
        net = self.net({R: c.urls(old)})
        mallory, bob, carol = (Wallet(n, net, R) for n in ("mallory", "bob", "carol"))
        dave = Wallet("dave", net, R, deep_threshold=1)
        coin = mallory.issue("C", 5)
        refs, _ = mallory.select(coin, 5)
        b, cc = bob.address(), carol.address()
        h1, b1, u1, r1 = manual_spend(mallory, refs, [model.parcel(R, coin, 5, b["lock"], b["salt"])])
        h2, _b2, _u2, r2 = manual_spend(mallory, refs, [model.parcel(R, coin, 5, cc["lock"], cc["salt"])])
        ws = net.witnesses(R)
        seal1 = model.seal_from_votes([w.spend(r1[0]) for w in ws[:3]])   # T1 sealed by three members
        ws[3].spend(r2[0])                                                # T2 bound at the fourth
        tid1 = mallory.dossier.add_transition(h1, b1, u1)
        mallory.dossier.add_seal(seal1)
        bob.receive(mallory.dossier.ancestry([tid1]), [model.ref(tid1, 0)])

        new = c.add_members(R, ["python", "rust", "rust", "python"], c.admin())
        c.start_all(new)
        for i in new:
            c.witnesses[i]["pending"] = False
        self.assertEqual(net.rotate(R, c.urls(new), c.token), 1)
        s = r1[0]["sigil"]
        self.assertEqual({w.status(s)["tid"] for w in net.witnesses(R)}, {"!contested"})
        # bob pays dave; dave deep-confirms T1 and, finding the record contested, presents T1's
        # seal: every new member (Rust and Python) settles on T1.
        bob.pay(dave, coin, 3)
        self.assertEqual({(w.status(s)["gen"], w.status(s)["tid"]) for w in net.witnesses(R)}, {(0, tid1)})
        with self.assertRaises(SealFailed):
            request_seal(net, r2[0])
        self.check_invariants({w.name: w for w in (mallory, bob, carol, dave)}, headers=[h1, h2],
                              stale={"mallory": 1})

    def test_a_resend_settles_a_payment_contested_after_a_rotation(self):
        """Issue #85, the payer's side, with CLI wallets and Rust and Python members: only one
        (Rust) member bound alice's aborted swap, and it is down during the abort and the payment.
        After a rotation every new member finds the coin contested. carol, who was paid, and dave,
        whom carol paid since, cannot confirm until alice runs ``resend``."""
        c = self.c
        R, old = c.constellation("resend", MIXED)
        lagging = next(i for i in old if c.witnesses[i]["kind"] == "rust")
        net = self.net()
        alice, bob = Wallet("alice", net, R), Wallet("bob", net, R)
        usd, eur = alice.issue("USD", 100), bob.issue("EUR", 10)
        header, body, _ = propose_swap(alice, usd, 100, bob, eur, 10)
        unlocks = alice.authorise(header, body)
        (s, _g), p = header["inputs"][0], alice.dossier.output(body["inputs"][0])
        RemoteWitness(c.url(lagging)).spend({"sigil": s, "header": header, "home": R, "lock": p["lock"],
                                             "salt": p["salt"], "unlock": unlocks[s]})
        c.kill(lagging, signal.SIGKILL)
        self.assertEqual(alice.abort(header), [s])      # alice's kill switch, sealed elsewhere, is the proof
        wallet_store.save(alice, self.wpath("alice"))
        self.write_directory({R: c.urls(old)})
        for who in ("carol", "dave"):
            self.cli(who, "init", "--home", R, "--name", who, "--deep-threshold", "1")
        pay_b, _ = self.cli_pay("alice", "carol", usd, 30)      # B, at generation 1
        self.cli("carol", "receive", pay_b)
        pay_late, _ = self.cli_pay("alice", "dave", usd, 20)    # from B's change; received too late
        c.start(lagging)
        c.wait_ready(lagging)

        # The live members refuse nothing, but one of the signers is the lagging one.
        new = c.add_members(R, ["python", "rust", "rust", "python"], c.admin())
        c.start_all(new)
        for i in new:
            c.witnesses[i]["pending"] = False
        self.assertEqual(net.rotate(R, c.urls(new), c.token), 1)
        self.write_directory({R: c.urls(new)})
        self.assertEqual({w.status(s)["tid"] for w in net.witnesses(R)}, {"!contested"})

        with open(pay_b) as f:
            b = json.load(f)["refs"][0]["tx"]
        pay_c, _ = self.cli_pay("carol", "dave", usd, 30)       # built on the stuck coin
        for stuck in (pay_late, pay_c):
            self.assertIn("contested", self.cli("dave", "receive", stuck, ok=False)["message"])
        self.assertEqual(self.cli("carol", "resend", pay_c), {"coins": []})     # not hers to settle
        bad = self.file("bad.json")
        with open(bad, "w") as f:
            json.dump({"dossier": {"transitions": {"x": {"header": {"inputs": [[[], 0]]}}}, "seals": {},
                                   "charters": {}}}, f)
        self.assertIn("malformed", self.cli("alice", "resend", bad, ok=False)["message"])
        with open(bad, "w") as f:
            f.write('{"dossier": ' + "[" * 200_000 + "]" * 200_000 + "}")
        self.assertIn("malformed", self.cli("alice", "resend", bad, ok=False)["message"])
        for _ in range(2):                                                      # safe to repeat
            self.assertEqual(self.cli("alice", "resend", pay_c),
                             {"coins": [{"sigil": s, "tid": b, "confirmed": True}]})
        self.assertEqual({(w.status(s)["gen"], w.status(s)["tid"]) for w in net.witnesses(R)}, {(1, b)})
        for stuck in (pay_late, pay_c):
            self.assertFalse(self.cli("dave", "receive", stuck)["already"])
        self.assertEqual([self.cli_balance(who, usd) for who in ("alice", "carol", "dave")], [50, 0, 50])

    def _new_members(self, cid: str, reuse: int) -> list:
        """Start four witnesses waiting for ADOPT; the first re-uses the key of witness ``reuse``."""
        c = self.c
        kinds = ["python", "rust", "rust", "python"]
        idx = c.add_members(cid, kinds, c.admin(), keys=[c.witnesses[reuse]["key"], None, None, None])
        c.start_all(idx)
        for i in idx:
            c.witnesses[i]["pending"] = False
        self.assertTrue(all(RemoteWitness(c.url(i)).cid is None for i in idx), "new members wait for ADOPT")
        self.assertTrue(os.path.exists(c.witnesses[idx[0]]["store"]))
        return c.urls(idx)
