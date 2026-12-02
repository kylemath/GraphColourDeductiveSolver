#!/usr/bin/env python3
"""collab_trap_explore2.py -- M xor M* structure for the blocked states (scratch tool of the TRAP mission)."""
from __future__ import annotations

import sys
from collections import Counter

import collab_s5 as s5
from collab_trap_explore1 import load_hits


def sym_components(G, m1, m2):
    """Components (alternating cycles, as vertex lists) of m1 xor m2."""
    n = G.n
    seen = [False] * n
    comps = []
    for s in range(n):
        if seen[s] or m1[s] == m2[s]:
            continue
        cyc = []
        cur = s
        while not seen[cur]:
            seen[cur] = True
            cyc.append(cur)
            a = m1[cur]
            seen[a] = True
            cyc.append(a)
            cur = m2[a]
        comps.append(cyc)
    return comps


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "collab_certs/c51_hits_m5c4_26.txt"
    hits = load_hits(path)
    lim = int(sys.argv[2]) if len(sys.argv) > 2 else len(hits)
    for k, (gi, cls, G, mate) in enumerate(hits[:lim]):
        pms = G.all_pms()
        pots = [G.potential(m) for m in pms]
        tait = [m for m, p in zip(pms, pots) if p[0] == 0]
        cyc = s5.ref_cycles(G, mate)
        odd = [set(c) for c in cyc if len(c) & 1]
        hist = Counter()
        best = None
        types = Counter()
        for ms in tait:
            comps = sym_components(G, mate, ms)
            hist[len(comps)] += 1
            sig = tuple(sorted((len(c), tuple(int(bool(o & set(c))) for o in odd)) for c in comps))
            if best is None or len(comps) < best[0]:
                best = (len(comps), sig)
            if len(comps) <= 3:
                types[sig] += 1
        print("[%d] g=%d n=%d pms=%d tait=%d pot=%s  #components of M^M* histogram=%s"
              % (k, gi, G.n, len(pms), len(tait), G.potential(mate), dict(sorted(hist.items()))))
        for sig, c in sorted(types.items(), key=lambda x: (len(x[0]), x[0]))[:12]:
            print("      %3d x  %s" % (c, sig))
        # all alternating cycles of M and what they do
        acs = s5.ref_alt_cycles(G, mate)
        kinds = Counter()
        for c in acs:
            t = tuple(int(bool(o & set(c))) for o in odd)
            p2 = G.potential(s5.flip(mate, c))
            kinds[(t, p2[0])] += 1
        print("      all alternating cycles: %d ; by (touch P1,P2 ; new n_odd): %s" % (len(acs), dict(sorted(kinds.items()))))
    return 0


if __name__ == "__main__":
    sys.exit(main())
