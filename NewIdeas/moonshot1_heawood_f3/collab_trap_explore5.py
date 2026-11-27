#!/usr/bin/env python3
"""collab_trap_explore5.py -- zones of alternating cycles through each pentagon (scratch, TRAP mission)."""
import sys
import collab_s5 as s5
from collab_trap_explore1 import load_hits

path = sys.argv[1] if len(sys.argv) > 1 else "collab_certs/c51_hits_m5c4_26.txt"
hits = load_hits(path)
sel = [int(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else range(len(hits))
for k in sel:
    gi, cls, G, mate = hits[k]
    faces = G.faces()
    nf = len(faces)
    cyc = s5.ref_cycles(G, mate)
    odd = [set(c) for c in cyc if len(c) & 1]
    acs = s5.ref_alt_cycles(G, mate)
    Z = [set(), set()]
    ZM = [set(), set()]
    allv = set()
    for c in acs:
        cs = set(c)
        allv |= cs
        for j in (0, 1):
            if odd[j] & cs:
                Z[j] |= cs
                L = len(c)
                for t in range(L):
                    a, b = c[t], c[(t + 1) % L]
                    if mate[a] == b:
                        f1, f2 = G.edge_faces(a, b)
                        ZM[j].add((min(f1, f2), max(f1, f2)))
    print("[%d] g=%d n=%d #altcycles=%d |Z1|=%d |Z2|=%d |Z1&Z2|=%d  |union all alt cycles|=%d  mono T-edges crossed: |ZM1|=%d |ZM2|=%d common=%s"
          % (k, gi, G.n, len(acs), len(Z[0]), len(Z[1]), len(Z[0] & Z[1]), len(allv), len(ZM[0]), len(ZM[1]),
             sorted(ZM[0] & ZM[1])))
