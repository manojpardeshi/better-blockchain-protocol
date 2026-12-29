"""OPEN HOLE in release certificates (SPEC 5.8), against the real code: two payments of one coin are sealed
and both payees accept. One faulty key (z) in a constellation of four (f = 1) and a hostile owner; versions
v0 -> v1 -> v2. The certificate is stored at ONE member, after the first payment sealed.

    PYTHONPATH=. python formal/repro_cert_double_seal.py

Exit status 0 means the double spend REPRODUCED. The TLA+ form of it is formal/MC_lrotd.tla. Not run by CI.
Once fixed this script must fail; then it belongs in tests/ with its assertions inverted.
"""
from sigil import KeyPair, Network, Wallet, model
from sigil.charter import charter_body, charter_hash
from sigil.proofs import release_cert_key, verify_seal
from sigil.witness import Witness

net = Network()
X = net.create_constellation("x", 4)
alice, bob, carol = (Wallet(n, net, X) for n in ("alice", "bob", "carol"))
usd = alice.issue("USD", 100)
sigil = next(h["sigil"] for h in alice.holdings.values())

def payment(to):
    refs, outs = alice.payment_outputs(usd, 100, to.address())
    return alice.prepare(refs, outs)

A, B = payment(bob), payment(carol)

def sign(tx):
    hd, body, tid = tx
    unlocks = alice.authorise(hd, body)
    alice.pledged.pop(sigil, None)            # hostile owner: keeps no pledge
    parcel = alice.dossier.output(body["inputs"][0])
    return unlocks, {"sigil": sigil, "header": hd, "home": X, "lock": parcel["lock"],
                     "salt": parcel["salt"], "unlock": unlocks[sigil]}

unlocksA, reqA = sign(A)
bindA = {"kind": "bind", "gen": 0, "auth": {k: reqA[k] for k in ("home", "lock", "salt", "unlock", "header")}}
a, b, c, z = net.members[X]                   # v0
net.clock.advance(10_000)                     # A's authorisation expires; no member ever saw it

# 1. every v0 member signs UNHELD (true); the certificate is complete but NOT stored anywhere
stm = {w.pk: w.unheld(dict(reqA, version=0))["sig"] for w in (a, b, c, z)}
cert = {"kind": "expired", "version": 0, "gen": 0, "tid": A[2], "expires": reqA["unlock"]["expires"],
        "sigs": stm, "standby": {}}
assert release_cert_key(sigil, cert, X, net.registry) == (0, A[2], reqA["unlock"]["expires"])

def rotate(signers, keys):
    chain = net.registry.chain(X)
    cur = chain[-1]["body"]
    nxt = charter_body(cur["name"], cur["version"] + 1, [k.pk for k in keys], charter_hash(cur))
    sigs, snaps = {}, []
    for w in signers:
        sig, snap = w.freeze(nxt)
        sigs[w.pk] = sig
        snaps.append(snap)
    net.registry.add_chain(X, chain + [{"body": nxt, "sigs": sigs}])
    return nxt["version"], snaps

def member(kp, version, snaps):
    w = Witness(kp, net.registry, net.clock)
    w.adopt(X, version, snaps)
    return w

# 2. v0 -> v1 = {d, e, g, z}: a, b, z freeze; z adds the expired authorisation to its snapshot
d_, e_, g_ = KeyPair.generate(), KeyPair.generate(), KeyPair.generate()
v1, (sa, sb, sz) = rotate((a, b, z), (d_, e_, g_, z.kp))
poison = {sigil: [bindA]}
d, e, z1 = (member(k, v1, [sa, sb, poison]) for k in (d_, e_, z.kp))
votesA = [w.spend(reqA) for w in (d, e, z1)]  # a re-vote of a binding held: allowed after expiry
sealA = model.seal_from_votes(votesA)
assert verify_seal(sealA, net.registry)
net.members[X] = [d, e, z1]

def give(wallet, tx, unlocks, seal):
    tid = alice.dossier.add_transition(tx[0], tx[1], unlocks)
    alice.dossier.add_seal(seal)
    alice.dossier.add_charters(net.registry, [X])
    got = wallet.receive(alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
    del alice.dossier.transitions[tid]
    return got

print("bob accepts A in v1:", [p["amount"] for p in give(bob, A, unlocksA, sealA)])

# 3. only now is the certificate stored, and only at c (still unfrozen in v0)
assert c.expire(sigil, cert)
sig_c, sc = c.freeze(net.registry.charter(X, 1))
g = member(g_, v1, [sa, sc, poison])          # g adopts late: the certificate voids z's copy
print("g holds A:", g.records[sigil].tid == A[2], "| g's log kinds:", [x["kind"] for x in g.records[sigil].log])

# 4. v1 -> v2: d (who VOTED A), g and z freeze
new = [KeyPair.generate() for _ in range(4)]
v2, (sd, sg, sz1) = rotate((d, g, z1), new)
print("d's snapshot holds A:", [x["kind"] for x in sd[sigil]])
ws = [member(k, v2, [sd, sg, {}]) for k in new]
print("v2 members' record of the coin:", {w.records[sigil].tid for w in ws if sigil in w.records} or "nothing")
net.members[X] = ws

# 5. the rival payment
unlocksB, reqB = sign(B)
sealB = model.seal_from_votes([w.spend(reqB) for w in ws])
assert verify_seal(sealB, net.registry)
print("carol accepts B in v2:", [p["amount"] for p in give(carol, B, unlocksB, sealB)])
print("DOUBLE SPEND: sigil", sigil[:12], "gen", sealA["gen"], sealB["gen"], "tids", A[2][:12], B[2][:12],
      "| seals verify:", verify_seal(sealA, net.registry), verify_seal(sealB, net.registry))
