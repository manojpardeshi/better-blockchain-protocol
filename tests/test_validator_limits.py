"""Holder-side validator limits and adversarial shapes (docs/V1_SCOPE.md §5.1).

Two kinds of test. Real dossiers (a small in-process network) check that each limit is
enforced with a clear ``InvalidDossier`` before the signature work it bounds, that honest
history passes, and that history the verifier already holds is not counted. Synthetic
dossiers (real ids, no signatures; ``Verifier._check`` is replaced by a counter) check the
traversal alone on shapes that would time out or crash if it were super-linear or recursive:
a wide diamond, a chain deeper than Python's recursion limit, duplicated references.
"""

import copy
import io
import json
import sys
import tempfile
import time
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

from sigil import InvalidDossier, Network, Wallet, locks, model
from sigil.charter import MAX_WITNESSES, Registry
from sigil.validate import DEFAULT_LIMITS, Dossier, Limits, TrustPolicy, Verifier
from sigil.verify_payment import main as verify_payment_main
from sigil.verify_payment import verify_payment


def verifier(limits=None, registry=None):
    return Verifier(TrustPolicy(registry or Registry(), limits=limits))


class Fixture:
    @classmethod
    def setUpClass(cls):
        net = Network()
        cls.X = net.create_constellation("orion")
        alice, bob = Wallet("alice", net, cls.X), Wallet("bob", net, cls.X)
        cls.asset = alice.issue("USD", 10_000)
        cls.tids = []
        payer, payee = alice, bob
        for i in range(6):  # a six-hop chain bouncing between two wallets
            cls.tids.append(payer.pay(payee, cls.asset, 100 - 10 * i))
            payer, payee = payee, payer
        cls.net, cls.alice, cls.bob = net, alice, bob
        cls.dossier = bob.dossier.merge(alice.dossier)  # holds the whole history
        cls.ref = model.ref(cls.tids[-1], 0)
        cls.raw = json.loads(cls.dossier.ancestry([cls.tids[-1]]).to_json())


class Real(Fixture, unittest.TestCase):
    def fresh(self, **limits):
        # a registry that already knows the charters, as a payee with an agreed registry would
        return verifier(Limits(**limits), self.net.registry), Dossier._from_obj(copy.deepcopy(self.raw))

    def reject(self, match, **limits):
        v, d = self.fresh(**limits)
        with self.assertRaisesRegex(InvalidDossier, match):
            v.verify_parcel(d, self.ref)

    def test_defaults_accept_honest_history(self):
        v, d = self.fresh()
        self.assertEqual(v.verify_parcel(d, self.ref)["amount"], 50)

    def test_defaults_are_the_documented_ones(self):
        lim = DEFAULT_LIMITS
        self.assertEqual((lim.max_bytes, lim.max_transitions, lim.max_depth, lim.max_signature_checks),
                         (16 << 20, 2000, 2000, 50_000))
        self.assertEqual((lim.max_charter_chains, lim.max_charter_versions, lim.max_votes_per_seal),
                         (64, 1024, MAX_WITNESSES))

    def test_limits_are_per_policy_not_global(self):
        a = TrustPolicy(Registry(), limits=Limits(max_transitions=1))
        b = TrustPolicy(Registry())
        self.assertEqual((a.limits.max_transitions, b.limits.max_transitions), (1, 2000))

    def test_max_transitions(self):
        self.reject("max_transitions", max_transitions=3)
        v, d = self.fresh(max_transitions=len(self.raw["transitions"]))
        v.verify_parcel(d, self.ref)  # exactly at the limit is fine

    def test_max_depth(self):
        self.reject("max_depth", max_depth=3)
        v, d = self.fresh(max_depth=len(self.raw["transitions"]))
        v.verify_parcel(d, self.ref)

    def test_history_already_held_is_not_counted(self):
        # A payee that verified the history so far pays only for what is new: with a limit
        # of 4 it can receive a six-hop coin in two steps, never both at once.
        v, d = self.fresh(max_transitions=4, max_depth=4)
        v.verify_transition(d, self.tids[2])  # the genesis and three payments: four new
        v.verify_parcel(d, self.ref)          # three more
        v2, d2 = self.fresh(max_transitions=4, max_depth=4)
        with self.assertRaises(InvalidDossier):
            v2.verify_parcel(d2, self.ref)

    def test_max_inputs_and_outputs(self):
        self.reject("max_inputs", max_inputs=0)
        self.reject("max_outputs", max_outputs=1)

    def test_max_votes_per_seal_is_checked_before_any_signature(self):
        raw = copy.deepcopy(self.raw)
        seal = next(s for k, s in raw["seals"].items() if k.endswith(self.tids[-1]))
        seal["votes"] = seal["votes"] * 100  # a stuffed seal
        with mock.patch("sigil.validate.verify_seal") as vs:
            v = verifier(Limits(max_votes_per_seal=8), self.net.registry)
            with self.assertRaisesRegex(InvalidDossier, "max_votes_per_seal"):
                v.verify_parcel(Dossier._from_obj(raw), self.ref)
            self.assertTrue(all(len(c.args[0]["votes"]) < 100 for c in vs.call_args_list))  # the stuffed seal never got there

    def test_signature_budget_is_charged_before_verifying(self):
        with mock.patch("sigil.validate.verify_seal") as vs:
            v, d = self.fresh(max_signature_checks=1)
            with self.assertRaisesRegex(InvalidDossier, "max_signature_checks"):
                v.verify_parcel(d, self.ref)
            self.assertTrue(all(len(c.args[0]["votes"]) < 100 for c in vs.call_args_list))  # the stuffed seal never got there

    def test_signature_budget_is_per_receive(self):
        v, d = self.fresh(max_signature_checks=10_000)
        v.verify_parcel(d, self.ref)
        v.verify_parcel(d, self.ref)  # the budget was refilled, and the history is cached anyway

    def test_charter_limits(self):
        v, d = self.fresh(max_charter_chains=0)
        with self.assertRaisesRegex(InvalidDossier, "max_charter_chains"):
            v.verify_parcel(d, self.ref)
        raw = copy.deepcopy(self.raw)
        cid = next(iter(raw["charters"]))
        raw["charters"][cid] = raw["charters"][cid] * 3
        with self.assertRaisesRegex(InvalidDossier, "max_charter_versions"):
            verifier(Limits(max_charter_versions=2), Registry()).verify_parcel(Dossier._from_obj(raw), self.ref)

    def test_charter_signatures_count_against_the_budget(self):
        with self.assertRaisesRegex(InvalidDossier, "max_signature_checks"):
            v = verifier(Limits(max_signature_checks=1), Registry())  # empty registry: chains are new
            v.verify_parcel(Dossier._from_obj(copy.deepcopy(self.raw)), self.ref)

    def test_from_json_size_limit_is_checked_before_parsing(self):
        with mock.patch("sigil.validate.json.loads") as loads:
            with self.assertRaisesRegex(InvalidDossier, "max_bytes"):
                Dossier.from_json("x" * 101, Limits(max_bytes=100))
            loads.assert_not_called()
        self.assertEqual(len(Dossier.from_json(self.dossier.to_json(), DEFAULT_LIMITS)), len(self.dossier))

    def test_from_json_hostile_text_is_an_invalid_dossier(self):
        for text in ("[" * 200_000, "{", "null", '{"transitions": 1}', "x"):
            with self.assertRaises(InvalidDossier):
                Dossier.from_json(text, DEFAULT_LIMITS)

    def test_duplicate_seal_entries_cost_one_check(self):
        # Seals are keyed, so a payer cannot make us verify one seal twice by repeating it.
        raw = copy.deepcopy(self.raw)
        raw["seals"].update({k + "x": s for k, s in raw["seals"].items()})  # unreferenced duplicates
        v = verifier(Limits(), self.net.registry)
        with mock.patch("sigil.validate.verify_seal", wraps=__import__("sigil.proofs", fromlist=["x"]).verify_seal) as vs:
            v.verify_parcel(Dossier._from_obj(raw), self.ref)
        self.assertEqual(vs.call_count, len(self.raw["seals"]))


class Payment(Fixture, unittest.TestCase):
    """The payment-file verifier and its CLI."""

    def payment(self):
        return {"dossier": copy.deepcopy(self.raw), "refs": [self.ref]}

    def chains(self):
        return {c: self.net.registry.chain(c) for c in (self.X,)}

    def test_verify_payment_honours_limits(self):
        self.assertEqual(verify_payment(self.chains(), self.payment())["verified"][0]["amount"], 50)
        with self.assertRaisesRegex(InvalidDossier, "max_transitions"):
            verify_payment(self.chains(), self.payment(), Limits(max_transitions=2))
        pay = self.payment()
        pay["refs"] = [model.ref(self.tids[-1], 0)] * 3
        with self.assertRaises(InvalidDossier):
            verify_payment(self.chains(), pay, Limits(max_outputs=2))

    def test_cli_refuses_oversize_file_before_reading_it(self):
        with tempfile.TemporaryDirectory() as tmp:
            reg, pay = Path(tmp, "r.json"), Path(tmp, "p.json")
            reg.write_text(json.dumps(self.chains()))
            with open(pay, "wb") as f:
                f.truncate(DEFAULT_LIMITS.max_bytes + 1)  # sparse: nothing is written
            err = io.StringIO()
            with redirect_stdout(io.StringIO()), redirect_stderr(err):
                code = verify_payment_main(["--registry", str(reg), str(pay)])
            self.assertEqual(code, 1)
            self.assertIn("max_bytes", err.getvalue())


# ------------------------------------------------------------ synthetic shapes

def tx(n_inputs_from: list, memo: str, outputs: int = 1) -> tuple[str, dict]:
    """A transition with real ids that consumes output 0 of each parent (checks are mocked out)."""
    refs = [model.ref(p, 0) for p in n_inputs_from]
    outs = [model.parcel("c", "a", 1, locks.never(), f"{memo}{i}") for i in range(outputs)]
    b = model.body(refs, outs, memo=memo)
    h = model.header([[f"s{memo}{i}", 0] for i in range(len(refs))], b)
    t = model.transition_id(h)
    return t, {"header": h, "body": b, "unlocks": {}}


def synthetic(layers: list[list[list[int]]]):
    """``layers[k][j]`` lists the indices of layer k-1 that node j of layer k consumes."""
    d, prev, count = Dossier(), [], 0
    for k, layer in enumerate(layers):
        cur = []
        for j, parents in enumerate(layer):
            t, x = tx([prev[i] for i in parents], f"{k}.{j}")
            d.transitions[t] = x
            cur.append(t)
            count += 1
        prev = cur
    return d, prev, count


class SyntheticShapes(unittest.TestCase):
    def run_shape(self, layers, limits=None):
        d, tips, n = synthetic(layers)
        v = verifier(limits)
        calls = []
        with mock.patch.object(Verifier, "_check", lambda self, dd, tid, t: calls.append(tid)):
            t0 = time.monotonic()
            for tip in tips:
                v.verify_transition(d, tip)
            elapsed = time.monotonic() - t0
        return calls, n, elapsed

    def test_wide_diamond_is_verified_once_per_node(self):
        # 30 layers of 32 nodes, each consuming all 32 of the layer before: 32**30 paths, 960 nodes.
        layers = [[[] for _ in range(32)]] + [[list(range(32)) for _ in range(32)] for _ in range(29)]
        calls, n, elapsed = self.run_shape(layers, Limits(max_transitions=2000))
        self.assertEqual((len(calls), len(set(calls))), (n, n))
        self.assertLess(elapsed, 10)

    def test_deep_chain_beyond_the_recursion_limit(self):
        depth = sys.getrecursionlimit() + 500
        layers = [[[]]] + [[[0]] for _ in range(depth)]
        calls, n, _ = self.run_shape(layers, Limits(max_transitions=depth + 10, max_depth=depth + 10))
        self.assertEqual(len(calls), n)

    def test_chain_over_the_limits_is_refused_not_walked(self):
        layers = [[[]]] + [[[0]] for _ in range(2500)]
        d, tips, _ = synthetic(layers)
        for limits, match in ((Limits(), "max_transitions|max_depth"), (Limits(max_transitions=10**6), "max_depth")):
            with mock.patch.object(Verifier, "_check", lambda *a: None):
                with self.assertRaisesRegex(InvalidDossier, match):
                    verifier(limits).verify_transition(d, tips[0])

    def test_duplicate_inputs_to_one_parent(self):
        t0, x0 = tx([], "g")
        t1, x1 = tx([t0] * 256, "dup")
        d = Dossier()
        d.transitions.update({t0: x0, t1: x1})
        calls = []
        with mock.patch.object(Verifier, "_check", lambda self, dd, tid, t: calls.append(tid)):
            verifier().verify_transition(d, t1)
        self.assertEqual(calls, [t0, t1])

    def test_inputs_and_outputs_are_capped_before_work(self):
        t0, x0 = tx([], "g")
        t1, x1 = tx([t0] * 257, "wide")
        d = Dossier()
        d.transitions.update({t0: x0, t1: x1})
        with self.assertRaisesRegex(InvalidDossier, "max_inputs"):
            verifier().verify_transition(d, t1)
        t2, x2 = tx([], "fat", outputs=300)
        d.transitions[t2] = x2
        with self.assertRaisesRegex(InvalidDossier, "max_outputs"):
            verifier().verify_transition(d, t2)

    def test_deeply_nested_body_is_invalid_not_a_crash(self):
        t0, x0 = tx([], "g")
        nest = {}
        for _ in range(100_000):
            nest = {"a": nest}
        x0["body"]["memo"] = nest
        d = Dossier()
        d.transitions[t0] = x0
        with self.assertRaises(InvalidDossier):
            verifier().verify_transition(d, t0)

    def test_cycle_in_a_wide_graph_terminates(self):
        t0, x0 = tx([], "g")
        a, xa = tx([t0], "a")
        d = Dossier()
        d.transitions.update({t0: x0, a: xa})
        # make a consume itself through a second node that consumes a
        b_body = model.body([model.ref(a, 0)], xa["body"]["outputs"], memo="b")
        xb = {"header": model.header([["sb", 0]], b_body), "body": b_body, "unlocks": {}}
        b = model.transition_id(xb["header"])
        d.transitions[b] = xb
        xa["body"]["inputs"].append(model.ref(b, 0))  # now a <-> b; the ids no longer match, so it is refused either way
        with self.assertRaises(InvalidDossier):
            verifier().verify_transition(d, b)


if __name__ == "__main__":
    unittest.main()
