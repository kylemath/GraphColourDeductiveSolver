#!/usr/bin/env python3
"""collab_trap_explore4.py -- list the bonds S of all alternating cycles of a blocked state (scratch, TRAP mission)."""
import sys
import collab_s5 as s5
from collab_trap_explore1 import load_hits

path = sys.argv[1] if len(sys.argv) > 1 else "collab_certs/c51_hits_m5c4_26.txt"
k = int(sys.argv[2]) if len(sys.argv) > 2 else 0
gi, cls, G, mate = load_hits(path)[k]
faces = G.faces()
nf = len(faces)
cyc = s5.ref_cycles(G, mate)
odd = [set(c) for c in cyc if len(c) & 1]
fs = {frozenset(f): i for i, f in enumerate(faces)}
vv = [fs[frozenset(c)] for c in odd]
print("pentagon T-vertices:", vv, "pot", G.potential(mate))
acs = s5.ref_alt_cycles(G, mate)
rows = []
for c in acs:
    S = G.bond_mask(c)
    side = [f for f in range(nf) if (S >> f) & 1]
    other = [f for f in range(nf) if not (S >> f) & 1]
    t = tuple(int(bool(o & set(c))) for o in odd)
    p2 = G.potential(s5.flip(mate, c))
    # report the side not containing vv[0] if cycle touches P1, else the side not containing vv[1]
    ref = vv[0] if t[0] else vv[1]
    rep = other if ref in side else side
    rows.append((t, len(c), p2, rep))
for t, L, p2, rep in sorted(rows):
    print(t, "len=%2d" % L, "new pot=%s" % (p2,), "S(not containing its pentagon vertex)=", rep)
