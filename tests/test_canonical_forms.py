"""Canonical forms (docs/WIRE.md): one spelling per value, refused alike by both witnesses.

The helpers, and the places in the reference that once took another spelling. The Rust witness is
held to the same answers by ``tests/integration/test_wire_strict.py``.
"""

import json
import unittest

from sigil.charter import Registry, charter_body, charter_hash, constellation_id
from sigil.crypto import KeyPair, verify
from sigil.encoding import (decode_hex, hash_preimage, is_hash, is_hex, is_int, load_wire_json, parse_hex_int,
                            portable)
from sigil.gossip import GossipStore


class HelperTests(unittest.TestCase):
    def test_hex(self):
        for good, size in (("", None), ("00", 1), ("0123456789abcdef", 8), ("ab" * 32, 32)):
            self.assertEqual(decode_hex(good, size), bytes.fromhex(good))
        for bad in ("0", "AB", "aB", " ab", "ab ", "a b", "ab\n", "0xab", "ag", "\uff11\uff11", None, 5, b"ab", ["ab"]):
            self.assertFalse(is_hex(bad), repr(bad))
            with self.assertRaises(ValueError, msg=repr(bad)):
                decode_hex(bad)
        for bad, size in (("ab", 2), ("abab", 1), ("", 32)):
            with self.assertRaises(ValueError):
                decode_hex(bad, size)
        self.assertTrue(is_hash("0f" * 32))
        self.assertFalse(is_hash("0F" * 32))
        with self.assertRaises(ValueError):
            hash_preimage("ab cd")

    def test_hex_numbers(self):
        for n in (0, 1, 15, 16, 2 ** 4096 - 1):
            self.assertEqual(parse_hex_int(format(n, "x")), n)
        for bad in ("", "00", "01", "A", "0x1", "+1", "-1", " 1", "1 ", "1_0", "\u0661", None, 1, b"1"):
            with self.assertRaises(ValueError, msg=repr(bad)):
                parse_hex_int(bad)

    def test_integers(self):
        self.assertTrue(all(map(is_int, (0, -1, 2 ** 130))))
        self.assertFalse(any(map(is_int, (True, False, 1.0, "1", None))))

    def test_wire_json(self):
        self.assertEqual(load_wire_json(b'{"a":1,"a":[2]}'), {"a": [2]})
        for bad in (b"\xef\xbb\xbf{}", "{}".encode("utf-16"), "{}".encode("utf-32-le"), b'"\xed\xa0\x80"'):
            with self.assertRaises(ValueError, msg=repr(bad)):
                load_wire_json(bad)
        # A value a repeated key overwrote is judged like any other.
        for hidden in (b"NaN", b"1e400", str(2 ** 127).encode(), b'"\\ud800"', b"[" * 300 + b"]" * 300):
            for raw in (b'{"a":' + hidden + b',"a":1}', b'[{"b":{"a":' + hidden + b',"a":1}}]'):
                self.assertFalse(portable(load_wire_json(raw)), raw[:40])
        self.assertTrue(portable(load_wire_json(b'{"a":[1.5],"a":1}')))
        many = json.dumps({str(i): i for i in range(20000)})[:-1] + ',"0":1}'
        self.assertTrue(portable(load_wire_json(many.encode())))


class OtherSpellingTests(unittest.TestCase):
    def test_signature_and_key_spellings_do_not_verify(self):
        k = KeyPair.from_seed(b"\x01" * 32)
        sig = k.sign("t", 1)
        self.assertTrue(verify(k.pk, "t", 1, sig))
        for pk, s in ((k.pk.upper(), sig), (k.pk, sig.upper()), (" " + k.pk, sig), (k.pk, sig + " "),
                      (k.pk[:2] + " " + k.pk[2:], sig)):
            self.assertFalse(verify(pk, "t", 1, s))

    def test_a_charter_version_is_an_integer(self):
        k = KeyPair.from_seed(b"\x01" * 32)
        for change in ({"version": 0.0}, {"version": False}, {"witnesses": "ab"}, {"witnesses": {k.pk: 1}},
                       {"witnesses": [1, 2]}):
            body = {**charter_body("c", 0, [k.pk], None), **change}
            with self.assertRaises(ValueError, msg=repr(change)):
                Registry().add_chain(constellation_id(body), [{"body": body, "sigs": {}}])
        reg = Registry()
        body = charter_body("c", 0, [k.pk], None)
        reg.add_chain(constellation_id(body), [{"body": body, "sigs": {}}])
        for version in (0.0, False, "0", None):
            self.assertIsNone(reg.charter(constellation_id(body), version))

    def test_gossip_takes_no_other_number_for_the_same_body(self):
        k = KeyPair.from_seed(b"\x01" * 32)
        body = {**charter_body("c", 0, [k.pk], None), "extra": 1}
        cid = constellation_id(body)
        store = GossipStore()
        self.assertTrue(store.add_chain(cid, [{"body": body, "sigs": {}}]))
        nxt = charter_body("c", 1, [k.pk], charter_hash(body))
        chain = [{"body": {**body, "extra": True}, "sigs": {}}, {"body": nxt, "sigs": {k.pk: k.sign("charter", nxt)}}]
        self.assertFalse(store.add_chain(cid, chain))
        self.assertEqual(len(store.registry.chain(cid)), 1)


if __name__ == "__main__":
    unittest.main()
