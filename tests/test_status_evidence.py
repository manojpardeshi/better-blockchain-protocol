"""STATUS evidence: a faulty member cannot freeze a coin by inventing a binding (SPEC §4 rule 3b).

Rule 3a only set aside reports of transitions the wallet itself released. A member could still
*fabricate* a binding or vote for a transition nobody signed, and the wallet could not tell that
from an honest member bound by an authorisation it had lost. Witnesses now return, with a STATUS
for a generation (``{sigil, gen}``), the owner authorisation behind each binding or vote they
report (``auths``), and the wallet verifies it: valid evidence = a real authorisation exists and
the report blocks as before; evidence that does not verify = a faulty member, the report counts
for nothing; no evidence blocks unless the home is in ``Wallet.evidence_required``, where it is
set aside under rule 3a's count (at most f members that reported or are silent).
"""

import unittest

from sigil import Network, Wallet, model
from sigil.crypto import KeyPair
from sigil.charter import faults, quorum
from sigil.witness import CONTESTED, MAX_STATUS_AUTHS, MAX_STATUS_SCAN, Record, Witness, status_auths
from tests.adversary import fabricator


class Scene:
    """A home of ``n`` members (``byz``: index -> witness class), alice with one coin."""

    def __init__(self, n=4, byz=None, required=False):
        self.net = Network()
        self.X = self.net.create_constellation("x", n, byzantine=byz or {})
        self.members = self.net.all_witnesses(self.X)
        self.alice, self.bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        h = next(iter(self.alice.holdings.values()))
        self.sigil, self.parcel = h["sigil"], h["parcel"]
        self.refs = [h["ref"] for h in self.alice.holdings.values()]
        if required:
            self.alice.evidence_required.add(self.X)
        for m in self.members:
            if hasattr(m, "coin"):
                m.coin = {"home": self.X, "lock": self.parcel["lock"], "salt": self.parcel["salt"]}

    def authorise(self, amount=10, w=None):
        w = w or self.alice
        refs, outs = w.payment_outputs(self.usd, amount, self.bob.address())
        header, body, tid = w.prepare(refs, outs)
        unlocks = w.authorise(header, body)
        req = {"sigil": self.sigil, "header": header, "home": self.X, "unlock": unlocks[self.sigil],
               **{k: w.dossier.output(refs[0])[k] for k in ("lock", "salt")}}

        def deliver(members):
            for m in members:
                try:
                    m.spend(req)
                except Exception:  # noqa: BLE001
                    pass
        return tid, deliver, req

    def lose_pledge(self):
        self.alice.pledged.clear()
        self.alice.pending.clear()

    def next_payment(self, w=None, amount=5):
        w = w or self.alice
        return w.prepare(*w.payment_outputs_many(self.usd, [(self.bob.address(), amount)], refs=self.refs))[:2]

    def pays(self):
        """Does alice's next payment of 10 complete, end to end?"""
        self.alice.pay(self.bob, self.usd, 10)
        return self.bob.balance(self.usd) == 10


BLOCKED = "already bound to another transition"


class FabricationNoLongerFreezes(unittest.TestCase):
    def test_a_fabricated_binding_and_vote_without_evidence_do_not_freeze_a_required_home(self):
        for mode in ("none", "legacy"):
            with self.subTest(mode=mode):
                sc = Scene(4, {0: fabricator(mode)}, required=True)
                self.assertTrue(sc.pays())

    def test_evidence_that_does_not_verify_is_not_counted_in_any_mode(self):
        for mode in ("badsig", "wronggen", "wrongtid", "othercoin"):
            with self.subTest(mode=mode):
                sc = Scene(4, {0: fabricator(mode)})
                other = Wallet("carol", sc.net, sc.X)
                # a real authorisation, of another transition of this coin / of another coin
                refs, outs = other.payment_outputs(other.issue("EUR", 1), 1, sc.bob.address())
                hd, bd, _ = other.prepare(refs, outs)
                other_req = {**{k: other.dossier.output(refs[0])[k] for k in ("lock", "salt")}, "home": sc.X,
                             "unlock": other.authorise(hd, bd)[next(s for s, _ in hd["inputs"])], "header": hd}
                _, _, real = sc.authorise(7)
                sc.lose_pledge()
                sc.alice.released.clear()
                # alice's own authorisation is real but unbound on honest members: nothing blocks them
                m = sc.members[0]
                m.coin = {"home": sc.X, "lock": sc.parcel["lock"], "salt": sc.parcel["salt"]}
                m.replayed = {k: real[k] for k in ("home", "lock", "salt", "unlock", "header")}
                m.other = other_req
                self.assertFalse(sc.alice._bound_elsewhere(next(iter(sc.alice.holdings.values())), "f" * 64))
                self.assertTrue(sc.alice.false_reports)
                self.assertEqual({r["witness"] for r in sc.alice.false_reports}, {m.pk})

    def test_evidence_less_reports_block_until_the_home_is_required(self):
        # the documented residual: a faulty member that claims "unavailable" still freezes a coin
        sc = Scene(4, {0: fabricator("none")})
        with self.assertRaisesRegex(ValueError, BLOCKED):
            sc.alice.authorise(*sc.next_payment())
        sc.alice.evidence_required.add(sc.X)
        sc.alice.authorise(*sc.next_payment())

    def test_a_fabrication_by_f_members_and_a_silent_member_blocks_a_required_home(self):
        sc = Scene(4, {0: fabricator("none")}, required=True)
        sc.net.down.add(sc.members[3].pk)             # f + 1 uncounted
        with self.assertRaisesRegex(ValueError, BLOCKED):
            sc.alice.authorise(*sc.next_payment())
        sc.net.down.discard(sc.members[3].pk)
        sc.alice.authorise(*sc.next_payment())

    def test_more_than_f_fabricators_block_a_required_home(self):
        sc = Scene(4, {0: fabricator("none"), 1: fabricator("none")}, required=True)
        with self.assertRaisesRegex(ValueError, BLOCKED):
            sc.alice.authorise(*sc.next_payment())

    def test_fabricators_of_every_size_in_the_fault_budget_pay_end_to_end(self):
        for n in (4, 7, 10):
            with self.subTest(n=n):
                f = faults(n)
                sc = Scene(n, {i: fabricator("none" if i % 2 else "badsig") for i in range(f)}, required=True)
                self.assertTrue(sc.pays())


class GenuineEvidenceStillBlocks(unittest.TestCase):
    def test_a_lost_pledge_blocks_whatever_the_mode(self):
        for required in (False, True):
            with self.subTest(required=required):
                sc = Scene(4, required=required)
                tid, deliver, _ = sc.authorise()
                deliver(sc.members)                         # honest members bind it
                sc.lose_pledge()
                with self.assertRaisesRegex(ValueError, BLOCKED):
                    sc.alice.authorise(*sc.next_payment())
                self.assertFalse(sc.alice.false_reports)

    def test_a_lost_pledge_known_to_one_honest_member_blocks_a_required_home(self):
        # the case rule 3b exists for: one honest member bound, the rest not (yet), and the report
        # is not set aside because it carries the evidence, even though it is a single report
        sc = Scene(4, {0: fabricator("none")}, required=True)
        _tid, deliver, _ = sc.authorise()
        deliver(sc.members[1:2])                            # one honest member binds it
        sc.lose_pledge()
        with self.assertRaisesRegex(ValueError, BLOCKED):
            sc.alice.authorise(*sc.next_payment())

    def test_an_expired_lost_authorisation_still_blocks(self):
        sc = Scene(4, required=True)
        _tid, deliver, _ = sc.authorise()
        deliver(sc.members)
        sc.lose_pledge()
        sc.net.clock.advance(10_000)                        # a member bound before it expired stays bound
        with self.assertRaisesRegex(ValueError, BLOCKED):
            sc.alice.authorise(*sc.next_payment())

    def test_the_evidence_of_a_released_transition_is_set_aside_by_rule_3a(self):
        sc = Scene(4)
        tid, deliver, req = sc.authorise()
        sc.net.clock.advance(10_000)
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
        sc.members[0].__class__ = fabricator("replay")      # a member that replays the real authorisation
        sc.members[0].replayed = {k: req[k] for k in ("home", "lock", "salt", "unlock", "header")}
        sc.alice.authorise(*sc.next_payment())              # a valid report of a released tid: one member

    def test_a_valid_report_of_an_unreleased_transition_blocks_even_beside_a_released_one(self):
        sc = Scene(4, {0: fabricator("replay")}, required=True)
        _tid, _deliver, req = sc.authorise()
        sc.lose_pledge()                                    # no release record
        sc.members[0].replayed = {k: req[k] for k in ("home", "lock", "salt", "unlock", "header")}
        with self.assertRaisesRegex(ValueError, BLOCKED):
            sc.alice.authorise(*sc.next_payment())


class EvidenceOnTheWire(unittest.TestCase):
    def test_status_without_gen_is_unchanged(self):
        sc = Scene(4)
        _t, deliver, _ = sc.authorise()
        deliver(sc.members)
        st = sc.members[0].status(sc.sigil)
        self.assertEqual(sorted(st), ["frozen", "gen", "tid", "version", "votes"])
        self.assertEqual(sorted(sc.members[0].status(sc.sigil, 0)),
                         ["auths", "frozen", "gen", "tid", "version", "votes"])

    def test_the_evidence_is_the_stored_authorisation(self):
        sc = Scene(4)
        tid, deliver, req = sc.authorise()
        deliver(sc.members)
        (a,) = sc.members[0].status(sc.sigil, 0)["auths"]
        self.assertEqual((a["gen"], a["tid"]), (0, tid))
        self.assertEqual(a["auth"], {k: req[k] for k in ("home", "lock", "salt", "unlock", "header")})
        self.assertEqual(sc.members[0].status(sc.sigil, 1)["auths"], [])    # another generation: nothing
        self.assertEqual(sc.members[0].status("nope", 0)["auths"], [])

    def test_a_released_vote_keeps_its_evidence(self):
        sc = Scene(4)
        tid, deliver, _ = sc.authorise()
        deliver(sc.members)
        st = sc.members[0].status(sc.sigil, 0)
        self.assertEqual([a["tid"] for a in st["auths"]], [tid])

    def test_a_bad_gen_is_a_bad_request(self):
        sc = Scene(4)
        for bad in (-1, 1 << 62, "0", 1.5, True):
            with self.assertRaises(TypeError):
                sc.members[0].status(sc.sigil, bad)

    def test_at_most_the_cap_and_a_bounded_scan(self):
        # A record with many bindings and votes at one generation (what ADOPT evidence from a
        # Byzantine predecessor can build): MAX_STATUS_AUTHS entries, in report order, found among the
        # first MAX_STATUS_SCAN bind entries; the entry's own ``gen`` key is a hint nobody trusts.
        from sigil import model
        from sigil.witness import MAX_STATUS_AUTHS, MAX_STATUS_SCAN, Record
        sigil = "ab" * 32
        hs = [{"inputs": [[sigil, 0]], "body": f"{k:064x}"} for k in range(MAX_STATUS_SCAN + 10)]
        rec = Record(log=[{"kind": "bind", "gen": 7, "auth": {"header": h}} for h in hs],
                     votes=[{"gen": 0, "tid": model.transition_id(h)} for h in hs])
        out = status_auths(sigil, rec, 0)
        self.assertEqual([a["tid"] for a in out], [model.transition_id(h) for h in hs[:MAX_STATUS_AUTHS]])
        late = Record(log=rec.log, votes=[{"gen": 0, "tid": model.transition_id(hs[-1])}])
        self.assertEqual(status_auths(sigil, late, 0), [])      # beyond the scanned prefix: unavailable

    def test_an_old_witness_without_gen_support_is_asked_the_plain_question(self):
        sc = Scene(4)
        for m in sc.members[:1]:
            real = m.status
            m.status = lambda s, _real=real: _real(s)       # an older implementation: no gen
        _t, deliver, _ = sc.authorise()
        deliver(sc.members)
        sc.lose_pledge()
        with self.assertRaisesRegex(ValueError, BLOCKED):
            sc.alice.authorise(*sc.next_payment())

    def test_a_contested_record_is_judged_by_the_evidence_of_its_candidates(self):
        sc = Scene(4, required=True)
        tid, deliver, _ = sc.authorise()
        deliver(sc.members)
        sc.lose_pledge()
        rec = sc.members[1].records[sc.sigil]
        rec.candidates = [[0, rec.tid, rec.header]]
        rec.tid = CONTESTED
        st = sc.members[1].status(sc.sigil, 0)
        self.assertEqual([a["tid"] for a in st["auths"]][:1], [tid])
        with self.assertRaisesRegex(ValueError, BLOCKED):
            sc.alice.authorise(*sc.next_payment())


class RedTeam(unittest.TestCase):
    """f faulty members, delay and replay of authorisations returned by STATUS: never two seals, and
    never a signature over a transition that may still seal."""

    @staticmethod
    def seals(sc, tids):
        q = quorum(len(sc.members))
        return [t for t in tids
                if sum(any(v["tid"] == t for v in m.status(sc.sigil)["votes"]) for m in sc.members) >= q]

    @staticmethod
    def replay(sc, source, targets):
        """What any third party can do: read the evidence from ``source`` and send it to ``targets``."""
        (a,) = source.status(sc.sigil, 0)["auths"]
        for m in targets:
            try:
                m.spend({"sigil": sc.sigil, **a["auth"]})
            except Exception:  # noqa: BLE001
                pass
        return a["tid"]

    def test_a_live_authorisation_read_from_status_binds_others_only_to_the_owners_transition(self):
        sc = Scene(4, {0: fabricator("none")}, required=True)
        tid, deliver, _ = sc.authorise()
        deliver(sc.members[1:2])                       # one honest member binds it
        self.assertEqual(self.replay(sc, sc.members[1], sc.members[2:]), tid)
        with self.assertRaisesRegex(ValueError, "already pledged"):
            sc.alice.authorise(*sc.next_payment())     # the live pledge still holds
        self.assertEqual(self.seals(sc, [tid]), [tid])
        sc.net.clock.advance(10_000)                   # expired: the binding exists, so it is not released
        self.assertFalse(sc.alice.unpledge_if_unbound(sc.sigil))

    def test_an_authorisation_replayed_after_the_release_binds_nobody(self):
        sc = Scene(4, required=True)
        tid, _deliver, req = sc.authorise()           # never delivered: nobody holds it
        sc.net.clock.advance(10_000)
        self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))   # expired with margin, every member answered
        evidence = {k: req[k] for k in ("home", "lock", "salt", "unlock", "header")}
        for m in sc.members:                           # anyone holding the authorisation replays it
            with self.assertRaises(Exception):
                m.spend({"sigil": sc.sigil, **evidence})
        sc.alice.authorise(*sc.next_payment())
        self.assertEqual(self.seals(sc, [tid]), [])

    def test_f_faulty_members_delay_and_replay_never_make_two_seals(self):
        for n in (4, 7, 10):
            f = faults(n)
            with self.subTest(n=n):
                sc = Scene(n, {i: fabricator("none") for i in range(f)}, required=True)
                t1, deliver1, _ = sc.authorise()
                sc.net.clock.advance(10_000)
                self.assertTrue(sc.alice.unpledge_if_unbound(sc.sigil))
                deliver1(sc.members)                   # delayed: honest members refuse, expired
                refs, outs = sc.alice.payment_outputs(sc.usd, 5, sc.bob.address())
                header, body, t2 = sc.alice.prepare(refs, outs)
                unlocks = sc.alice.authorise(header, body)      # fabricated reports do not freeze the coin
                sc.alice.seal(header, body, unlocks)
                deliver1(sc.members)
                self.assertEqual(self.seals(sc, [t1, t2]), [t2])

    def test_a_wallet_never_signs_over_an_authorisation_an_honest_member_holds(self):
        # Any non-empty set of honest members bound by a lost authorisation, beside f fabricators: refuse.
        import itertools
        for n in (4, 7):
            f = faults(n)
            honest = list(range(f, n))
            for k in range(1, len(honest) + 1):
                for subset in itertools.islice(itertools.combinations(honest, k), 6):
                    sc = Scene(n, {i: fabricator("none") for i in range(f)}, required=True)
                    _t, deliver, _ = sc.authorise()
                    deliver([sc.members[i] for i in subset])
                    sc.lose_pledge()
                    with self.assertRaisesRegex(ValueError, BLOCKED, msg=f"n={n} bound={subset}"):
                        sc.alice.authorise(*sc.next_payment())


class StoreMigration(unittest.TestCase):
    """No schema change: the evidence is the ``bind`` entry every record log has always held."""

    def test_evidence_survives_a_restart_and_a_legacy_record_reports_none(self):
        import json
        import os
        import tempfile
        from sigil.store import WitnessStore
        with tempfile.TemporaryDirectory() as d:
            net = Network()
            X = net.create_constellation("x", 4)
            kp = net.members[X][0].kp
            path = os.path.join(d, "w.db")
            w = Witness(kp, net.registry, net.clock, store=WitnessStore(path))
            w.join(X, 0)
            net.members[X][0] = w
            alice = Wallet("alice", net, X)
            usd = alice.issue("USD", 10)
            sigil = next(h["sigil"] for h in alice.holdings.values())
            refs = [h["ref"] for h in alice.holdings.values()]
            hd, bd, tid = alice.prepare(*alice.payment_outputs(usd, 3, Wallet("bob", net, X).address()))
            u = alice.authorise(hd, bd)
            alice.seal(hd, bd, u)
            self.assertIn(sigil, w.records)
            before = w.status(sigil, 0)
            self.assertEqual([a["tid"] for a in before["auths"]], [tid])
            w.store.close()
            w2 = Witness(kp, net.registry, net.clock, store=WitnessStore(path))     # restarted
            self.assertEqual(w2.status(sigil, 0), before)
            w2.store.close()
            # A store as an older version wrote it: the same record without its log.
            db = WitnessStore(path)
            row = db.db.execute("SELECT seq, value FROM log WHERE kind = 'record' AND key = ? ORDER BY seq DESC",
                                (sigil,)).fetchone()
            rec = json.loads(row[1])
            del rec["log"]
            db.db.execute("UPDATE log SET value = ? WHERE seq = ?", (json.dumps(rec), row[0]))
            db.db.commit()
            db.close()
            w3 = Witness(kp, net.registry, net.clock, store=WitnessStore(path))
            st = w3.status(sigil, 0)
            self.assertEqual(st["tid"], before["tid"])
            self.assertEqual(st["votes"], before["votes"])
            self.assertEqual(st["auths"], [])           # unavailable: never invented
            w3.store.close()
            del refs


class Wire(unittest.TestCase):
    """STATUS over HTTP: ``{sigil}`` is the old call and gets the old reply; ``{sigil, gen}`` adds ``auths``."""

    def setUp(self):
        from sigil.server import RemoteNetwork, WitnessServer
        self.sim = Network()
        self.X = self.sim.create_constellation("orion")
        self.servers = [WitnessServer(w).start() for w in self.sim.all_witnesses(self.X)]
        self.addCleanup(lambda: [s.stop() for s in self.servers])
        self.net = RemoteNetwork({self.X: [s.url for s in self.servers]})

    def _post(self, url, body):
        import json
        import urllib.error
        import urllib.request
        req = urllib.request.Request(url + "/v0/status", json.dumps(body).encode(), {"Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req) as r:
                return r.status, r.read()
        except urllib.error.HTTPError as e:
            return e.code, e.read()

    def test_the_old_call_gets_the_old_reply_and_the_new_call_the_evidence(self):
        import json
        alice = Wallet("alice", self.net, self.X)
        usd = alice.issue("USD", 10)
        sigil = next(h["sigil"] for h in alice.holdings.values())
        alice.pay(Wallet("bob", self.net, self.X), usd, 3)
        url = self.servers[0].url
        code, raw = self._post(url, {"sigil": sigil})
        self.assertEqual(code, 200)
        self.assertEqual(sorted(json.loads(raw)["ok"]), ["frozen", "gen", "tid", "version", "votes"])
        code, raw = self._post(url, {"sigil": sigil, "gen": 0})
        self.assertEqual(sorted(json.loads(raw)["ok"]),
                         ["auths", "frozen", "gen", "tid", "version", "votes"])
        self.assertEqual(len(json.loads(raw)["ok"]["auths"]), 1)
        for bad in (-1, "0", True, 1.5, 1 << 62):
            self.assertEqual(self._post(url, {"sigil": sigil, "gen": bad})[0], 400, bad)
        self.assertEqual(self._post(url, {"sigil": sigil, "gen": None})[0], 200)   # null counts as absent
        rw = self.net.witnesses(self.X)[0]
        self.assertNotIn("auths", rw.status(sigil))
        self.assertEqual(len(rw.status(sigil, 0)["auths"]), 1)

    def test_a_reply_without_or_with_junk_evidence_is_read_as_none(self):
        import json
        from http.server import BaseHTTPRequestHandler, HTTPServer
        from threading import Thread
        from sigil.server import RemoteWitness
        from sigil.witness import MAX_STATUS_AUTHS
        replies = []

        class H(BaseHTTPRequestHandler):
            def log_message(self, *a):
                pass

            def do_GET(self):
                self.reply({"pk": "p" * 64, "constellation": None, "version": None, "frozen": False})

            def do_POST(self):
                self.rfile.read(int(self.headers["Content-Length"]))
                self.reply(replies[0])

            def reply(self, ok):
                data = json.dumps({"ok": ok}).encode()
                self.send_response(200)
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)

        srv = HTTPServer(("127.0.0.1", 0), H)
        Thread(target=srv.serve_forever, daemon=True).start()
        self.addCleanup(srv.server_close)
        self.addCleanup(srv.shutdown)
        rw = RemoteWitness(f"http://127.0.0.1:{srv.server_address[1]}")
        base = {"gen": 0, "tid": None, "votes": []}
        good = {"gen": 0, "tid": "a" * 64, "auth": {}}
        for name, extra, want in (
                ("an older witness: no auths", {}, None),
                ("auths that is not a list", {"auths": "x"}, None),
                ("junk entries are dropped", {"auths": [1, "x", good, {"gen": 0, "tid": 5, "auth": {}}, {"gen": "0"}]}, [good]),
                ("at most the cap", {"auths": [good] * 50}, [good] * MAX_STATUS_AUTHS)):
            with self.subTest(name):
                replies[:] = [dict(base, **extra)]
                st = rw.status("s" * 64, 0)
                self.assertEqual(st.get("auths"), want)
        replies[:] = [dict(base, auths=[good])]
        self.assertNotIn("auths", rw.status("s" * 64))     # asked without a gen: never any


class Compat(unittest.TestCase):
    def test_quorum_arithmetic_is_unchanged(self):
        self.assertEqual((faults(4), quorum(4)), (1, 3))


class PaddedLog(unittest.TestCase):
    """A record an earlier build adopted can hold any number of distinct entries around one old
    authorisation (ADOPT then kept every verified ``bind`` entry, keys it does not read included; now it
    keeps one per binding, ``tests/test_evidence_bounds.py``). The evidence of the binding the member
    holds must not be lost behind them (SPEC §5.3)."""

    @staticmethod
    def padded_scene():
        """A coin at generation 1 (one aborted transition behind it), rotated to four honest members
        whose records repeat the dead bind ``MAX_STATUS_SCAN`` times, as a store written by an earlier
        build holds it."""
        sc = Scene(4)
        alice = sc.alice
        coins = {h["sigil"]: h["ref"] for h in alice.holdings.values()}
        alice.issue("EUR", 100)
        other = next(s for s in (h["sigil"] for h in alice.holdings.values()) if s not in coins)
        other_ref = next(h["ref"] for h in alice.holdings.values() if h["sigil"] == other)
        refs = [sc.refs[0], other_ref]
        outs = [{"asset": sc.usd, "amount": 100, "lock": (a := sc.bob.address())["lock"], "home": sc.X,
                 "salt": a["salt"]}]
        eur = alice.dossier.output(other_ref)["asset"]
        outs.append({**outs[0], "asset": eur, "salt": sc.bob.address()["salt"]})
        header, body, tid = alice.prepare(refs, outs)
        unlocks = alice.authorise(header, body)
        req = {"sigil": sc.sigil, "header": header, "home": sc.X, "unlock": unlocks[sc.sigil],
               **{k: alice.dossier.output(refs[0])[k] for k in ("lock", "salt")}}
        for m in sc.members:
            m.spend(req)                   # the first input binds; the request for the second is lost
        del alice.pledged[other]
        rival = [{**outs[1], "salt": sc.bob.address()["salt"]}]
        h2, b2, _ = alice.prepare([other_ref], rival)
        alice.seal(h2, b2, alice.authorise(h2, b2))
        assert alice.abort(header) == [sc.sigil]     # an ordinary recovery: the coin is now at generation 1
        sc.net.rotate(sc.X, [KeyPair.generate() for _ in range(4)])
        sc.members = sc.net.all_witnesses(sc.X)
        for m in sc.members:
            log = m.records[sc.sigil].log
            old = next(e for e in log if e["kind"] == "bind")
            m.records[sc.sigil].log = [dict(old, pad=i) for i in range(MAX_STATUS_SCAN)] + log
        alice.evidence_required.add(sc.X)
        return sc

    def test_the_binding_behind_a_padded_log_still_carries_its_evidence_and_blocks(self):
        sc = self.padded_scene()
        live, deliver, _ = sc.authorise()
        deliver(sc.members[:1])            # the other three requests are lost
        rec = sc.members[0].records[sc.sigil]
        self.assertGreater(sum(e["kind"] == "bind" for e in rec.log), MAX_STATUS_SCAN)
        st = sc.members[0].status(sc.sigil, 1)
        self.assertEqual(st["tid"], live)
        self.assertEqual([a["tid"] for a in st["auths"]], [live])
        sc.lose_pledge()
        with self.assertRaisesRegex(ValueError, BLOCKED):
            sc.alice.authorise(*sc.next_payment())

    def test_a_holder_keeps_its_pledge_while_a_member_behind_a_padded_log_holds_it(self):
        # Releasing a pledge (rule 3) reads bindings and votes, which no reply cap cuts, never evidence.
        sc = self.padded_scene()
        live, deliver, _ = sc.authorise()
        deliver(sc.members[:1])
        sc.net.clock.advance(sc.alice.pledge_ttl + sc.alice.max_skew + 1)
        self.assertFalse(sc.alice.unpledge_if_unbound(sc.sigil))
        self.assertEqual(sc.alice.pledged[sc.sigil][1], live)


class TheReplyCap(unittest.TestCase):
    """More transitions with evidence than a reply carries (a contested record): what the member
    voted for at the asked generation is not the part left out."""

    def test_the_voted_transition_is_not_crowded_out_by_candidates(self):
        sigil = "ab" * 32

        def header(gen, k):
            return {"inputs": [[sigil, gen]], "body": f"{k:064x}"}
        candidates = [header(1, k) for k in range(MAX_STATUS_AUTHS + 2)]
        voted = header(0, 99)
        tid = model.transition_id
        rec = Record(gen=1, tid=CONTESTED, candidates=[[1, tid(h), h] for h in candidates],
                     log=[{"kind": "bind", "auth": {"header": h}} for h in candidates + [voted]],
                     votes=[{"gen": 0, "tid": tid(voted)}])
        out = status_auths(sigil, rec, 0)
        # still the report order, with the last candidate that fitted making room
        self.assertEqual([a["tid"] for a in out], [tid(h) for h in candidates[:MAX_STATUS_AUTHS - 1] + [voted]])

if __name__ == "__main__":
    unittest.main()
