#!/usr/bin/env python3
"""collab_trap_explore3.py -- chord diagram of the big F-cycle(s) of a blocked state (scratch tool, TRAP mission)."""
from __future__ import annotations

import sys

import collab_s5 as s5
from collab_trap_explore1 import load_hits, tri_nbrs, link_cycle


def chord_diagram(G, mate):
    cyc = s5.ref_cycles(G, mate)
    cid = {}
    for i, c in enumerate(cyc):
        for v in c:
            cid[v] = i
    faces = G.faces()
    nf = len(faces)
    code = G.pm_to_code(mate)
    col = [(code >> f) & 1 for f in range(nf)]
    lines = []
    order = sorted(range(len(cyc)), key=lambda i: len(cyc[i]))
    names = {}
    for rank, i in enumerate(order):
        names[i] = "P%d" % (rank + 1) if len(cyc[i]) & 1 else "H%d" % (rank + 1)
    for i in order:
        c = cyc[i]
        lab = []
        for pos, v in enumerate(c):
            m = mate[v]
            # side of the matched edge: the common colour of the two faces at edge (v, m)
            f1, f2 = G.edge_faces(v, m)
            side = col[f1]
            if cid[m] == i:
                lab.append("%d:%s%d(c%d)" % (pos, "ch", c.index(m), side))
            else:
                lab.append("%d:%s.%d(c%d)" % (pos, names[cid[m]], cyc[cid[m]].index(m), side))
        lines.append("  %s len=%d: %s" % (names[i], len(c), " ".join(lab)))
    return "\n".join(lines)


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "collab_certs/c51_hits_m5c4_26.txt"
    idx = [int(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [0]
    hits = load_hits(path)
    for k in idx:
        gi, cls, G, mate = hits[k]
        print("[%d] g=%d pot=%s" % (k, gi, G.potential(mate)))
        print(chord_diagram(G, mate))
        tri, nb = tri_nbrs(G)
        faces = G.faces()
        code = G.pm_to_code(mate)
        col = [(code >> f) & 1 for f in range(len(faces))]
        print("  T adjacency (vertex: colour deg | link in rotation order with colours):")
        for f in range(len(faces)):
            l = link_cycle(G, f)
            print("   %2d: c%d d%2d | %s" % (f, col[f], len(l), " ".join("%d%s" % (x, "*" if col[x] == col[f] else "") for x in l)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
