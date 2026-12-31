"""KNOWN DEFECT (not fixed): a final release certificate can drop a SEALED binding and lead to a double spend.

    PYTHONPATH=. python formal/repro_cert_dead_drop.py               reproduces the double spend, exit 1
    PYTHONPATH=. python formal/repro_cert_dead_drop.py --all-know    same run, every member knows y: exit 0
    PYTHONPATH=. python formal/repro_cert_dead_drop.py --no-cert     same run, no certificate: exit 0

Model: formal/MC_lrotm_defect_witness.cfg. No witness is faulty. The owner signs conflicting spends.

1. A spends s (home x) and s2 (home y). x's version 0 seals (s, 0, A); y seals (s2, 0, U), so A is dead.
2. Members of x release s with that proof. x rotates to fresh members (version 1): they inherit the release
   entry, hold nothing of (s, 0, A), and make a final certificate for it once A's authorisation expired.
3. x rotates to version 2, whose members do not know y's charter. witness.classify_evidence cannot verify the
   release entry's death proof, so A is not "dead" to them, the final certificate drops the bind of the SEALED
   (s, 0, A), and the release entry goes with it. (Without the certificate they keep A bound: safe.)
4. Version 2 seals (s, 0, R) for R spending s and s3 (home y), and y seals (s3, 0, R): R is complete.
5. The old seal of A is a valid death proof of R (SPEC 3.9). y's members release s3 and seal it again.

SPEC 5.5 asks whoever drives a handover to gossip the charters its death proofs cite, and the reference driver
(server.RemoteNetwork._install) does so best-effort: only chains it knows itself, failures ignored.
"""
import sys
from sigil import KeyPair, Network, Wallet, model
from sigil.charter import Registry, charter_body, charter_hash
from sigil.proofs import proves_dead, release_cert_key, verify_seal
from sigil.witness import Witness, Rejected

CERT = "--no-cert" not in sys.argv
LAG = "--all-know" not in sys.argv

net = Network()
X = net.create_constellation("x", 4)
Y = net.create_constellation("y", 4)
alice, bob, carol = (Wallet(n, net, X) for n in ("alice", "bob", "carol"))
usd = alice.issue("USD", 100)
eur = alice.issue("EUR", 100, home=Y)
gbp = alice.issue("GBP", 100, home=Y)
def sig(asset):
    return next(h["sigil"] for h in alice.holdings.values() if h["parcel"]["asset"] == asset)
s, s2, s3 = sig(usd), sig(eur), sig(gbp)
a, b, c, z = net.members[X]
ym = net.members[Y]

def build(to, *assets):
    refs, outs = [], []
    for x in assets:
        r, o = alice.payment_outputs(x, 100, to.address())
        refs += r; outs += o
    return alice.prepare(refs, outs)

def sign(tx):
    header, body, tid = tx
    alice.pledged.clear()
    alice._bound_elsewhere = lambda *a: False      # a hostile owner: signs two spends of one coin
    alice.unpledge_if_unbound = lambda *a: False
    unlocks = alice.authorise(header, body)
    reqs = {}
    for r in body["inputs"]:
        p = alice.dossier.output(r)
        sg = model.sigil_of(p)
        reqs[sg] = {"sigil": sg, "header": header, "home": p["home"], "lock": p["lock"],
                    "salt": p["salt"], "unlock": unlocks[sg]}
    return tid, unlocks, reqs

def seal(members, req):
    votes = []
    for w in members:
        try:
            votes.append(w.spend(req))
        except Rejected as e:
            print("    refused:", e)
    if len(votes) < 3:
        return None
    sl = model.seal_from_votes(votes)
    assert verify_seal(sl, net.registry)
    return sl

A, U = build(bob, usd, eur), build(carol, eur)
tidA, _, reqA = sign(A)
tidU, _, reqU = sign(U)
sealA = seal([a, b, c], reqA[s]);  print("v0 seals (s,0,A):", bool(sealA))
sealU = seal(ym[:3], reqU[s2]);    print("Y seals (s2,0,U): A is dead:", bool(sealU))
s2_parcel = alice.dossier.output(U[1]["inputs"][0])
proof = {"kind": "seal", "sigil": s2, "gen": 0, "parcel": s2_parcel, "seal": sealU}
for w in (a, b, c):
    assert w.release(s, proof) == 1
net.clock.advance(10_000)                          # A's authorisation expires

def rotate(signers, keys):
    chain = net.registry.chain(X)
    cur = chain[-1]["body"]
    nxt = charter_body(cur["name"], cur["version"] + 1, [k.pk for k in keys], charter_hash(cur))
    sigs, snaps = {}, []
    for w in signers:
        sigs[w.pk], sn = w.freeze(nxt)
        snaps.append(sn)
    net.registry.add_chain(X, chain + [{"body": nxt, "sigs": sigs}])
    return nxt["version"], snaps

k1 = [KeyPair.generate() for _ in range(4)]
v1, snaps = rotate((a, b, c), k1)
m1 = []
for k in k1:
    w = Witness(k, net.registry, net.clock); w.adopt(X, v1, snaps); m1.append(w)
net.members[X] = m1
if CERT:
    req = dict(reqA[s], version=v1)
    cert = {"kind": "expired", "version": v1, "gen": 0, "tid": tidA, "expires": req["unlock"]["expires"],
            "sigs": {w.pk: w.unheld(req)["sig"] for w in m1}, "standby": {}}
    assert release_cert_key(s, cert, X, net.registry)
    final = dict(cert, stored=True, sigs={w.pk: w.receipt(s, cert)["sig"] for w in m1})
    assert release_cert_key(s, final, X, net.registry)
    for w in m1:
        w.expire(s, final)
    print("v1 members (they hold nothing of A) made a final certificate for (s,0,A)")

k2 = [KeyPair.generate() for _ in range(4)]
v2, snaps = rotate(m1[:3], k2)
if LAG:                                            # v2's members know x's chain, not y's
    reg = Registry(); reg.add_chain(X, net.registry.chain(X))
else:
    reg = net.registry
m2 = []
for k in k2:
    w = Witness(k, reg, net.clock); w.adopt(X, v2, snaps); m2.append(w)
net.members[X] = m2
rec = m2[0].records.get(s)
print("v2 record for s:", None if rec is None else (rec.gen, None if rec.tid is None else rec.tid[:8]),
      "(A =", tidA[:8] + ")")

R = build(carol, usd, gbp)                         # spends s and a third coin s3 (home y)
tidR, unlR, reqR = sign(R)
sealR = seal(m2[:3], reqR[s]);                     print("v2 seals (s,0,R):", bool(sealR))
if not sealR:
    print("no second seal: safe in this run")
    sys.exit(0)
assert sealA["tid"] == tidA and sealR["tid"] == tidR and sealA["gen"] == sealR["gen"] == 0
print("TWO SEALS OF (s, 0): A and R")
sealR3 = seal(ym[:3], reqR[s3]);                   print("y seals (s3,0,R): R is COMPLETE:", bool(sealR3))
s_parcel = alice.dossier.output(R[1]["inputs"][0])
bad = {"kind": "seal", "sigil": s, "gen": 0, "parcel": s_parcel, "seal": sealA}
print("old seal of A is a valid death proof of the complete R:", proves_dead(R[0], tidR, bad, net.registry))
for w in ym[:3]:
    w.release(s3, bad)
gref = next(r for r in R[1]["inputs"] if model.sigil_of(alice.dossier.output(r)) == s3)
addr = bob.address(Y)
h3 = next(h for h in alice.holdings.values() if h["sigil"] == s3)
h3["gen"] = 1
out = model.parcel(Y, h3["parcel"]["asset"], 100, addr["lock"], addr["salt"])
V = alice.prepare([gref], [out])
tidV, unlV, reqV = sign(V)
sealV = seal(ym[:3], reqV[s3]);                    print("y seals (s3,1,V):", bool(sealV))
if not sealV:
    sys.exit("no second spend of s3")
assert sealR3["tid"] == tidR and sealV["tid"] == tidV != tidR and sealR3["sigil"] == sealV["sigil"] == s3
def accepts(wallet, tx, unlocks, seals):
    """Does ``wallet`` take the outputs of ``tx`` with ``seals``, by the reference verification?"""
    tid = alice.dossier.add_transition(tx[0], tx[1], unlocks)
    for sl in seals:
        alice.dossier.add_seal(sl)
    alice.dossier.add_charters(net.registry, [X, Y])
    mine = [i for i, o in enumerate(tx[1]["outputs"])]
    return bool(wallet.receive(alice.dossier.ancestry([tid]), [model.ref(tid, i) for i in mine]))
assert accepts(carol, R, unlR, [sealR, sealR3]), "carol refused R"
assert accepts(bob, V, unlV, [sealV]), "bob refused V"
print("both payees accept: carol took R's outputs, bob took V's")
print("DOUBLE SPEND: coin s3 is consumed by the complete R and by the complete V")
sys.exit(1)
