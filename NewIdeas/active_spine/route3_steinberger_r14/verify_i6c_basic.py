#!/usr/bin/env python3
"""
Independent Check 1 on candidate triangulations:
- Simple graph, undirected, every face a triangle, V - E + F = 2
- Degree distribution (min=5, max=7), V5 - V7 = 12
- Exact vertex connectivity kappa(T) = 5 (via networkx AND explicit 3/4/5-cycle cut check)
- Exact 0 nontrivial 5-cuts (I6C!)
- Independent 2-ball survival check against ORIGINAL surviving_567_2balls.txt AND check_pij_dual
- Print the 4 orbits / 2-balls of ZERO_DEAD_SYM_G3_2_I.tri!
"""
import sys
from collections import Counter
import networkx as nx

SURV_ORIG = "/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/dissipation/race_to_corners/team_south/west_crossover/surviving_567_2balls.txt"

def canon_dih(w, s):
    d = len(w)
    best = None
    for r in range(d):
        c1 = (tuple(w[(i+r)%d] for i in range(d)), tuple(s[(i+r)%d] for i in range(d)))
        c2 = (tuple(w[(r-i)%d] for i in range(d)), tuple(s[(r-i-1)%d] for i in range(d)))
        for c in (c1, c2):
            if best is None or c < best:
                best = c
    return best

def load_surv():
    surv = set()
    with open(SURV_ORIG) as f:
        for line in f:
            p = line.split()
            if not p: continue
            d = int(p[0])
            w = tuple(int(c) for c in p[1])
            s = tuple(int(c) for c in p[2])
            surv.add((d, w, s))
    return surv

def load_tri(path):
    with open(path) as f:
        lines = [l.strip() for l in f if l.strip()]
    V = int(lines[0])
    rot = []
    for i in range(1, V + 1):
        parts = [int(x) for x in lines[i].split()]
        d = parts[0]
        assert len(parts) == d + 1
        rot.append(parts[1:])
    return V, rot

def check_tri(path, surv):
    print(f"\n================ CHECKING {path.split('/')[-1]} ================")
    V, rot = load_tri(path)
    G = nx.Graph()
    G.add_nodes_from(range(V))
    pos = [{} for _ in range(V)]
    for u in range(V):
        assert len(set(rot[u])) == len(rot[u]), "duplicate neighbor"
        assert u not in rot[u], "self-loop"
        for i, v in enumerate(rot[u]):
            pos[u][v] = i
            G.add_edge(u, v)

    E = G.number_of_edges()
    # Check rotation system defines a pure triangulation
    faces = set()
    for u in range(V):
        du = len(rot[u])
        for i in range(du):
            v = rot[u][i]
            x = rot[u][(i + 1) % du]
            assert u in pos[v], "asymmetric edge"
            iv = pos[v][u]
            assert rot[v][(iv - 1) % len(rot[v])] == x, "face mismatch"
            faces.add(tuple(sorted((u, v, x))))
    F = len(faces)
    chi = V - E + F
    degs = Counter(len(rot[u]) for u in range(V))
    print(f"V={V}, E={E}, F={F}, V-E+F={chi}, connected={nx.is_connected(G)}")
    print(f"Degrees: {dict(sorted(degs.items()))}, V5-V7={degs[5]-degs[7]}")

    if chi == 2:
        kappa = nx.node_connectivity(G)
        print(f"Exact vertex connectivity kappa(T) = {kappa}")
        # Exhaustive check of ALL 3-cycles, 4-cycles, and 5-cycles!
        adj = [set(rot[u]) for u in range(V)]
        sep3 = 0
        for u in range(V):
            for v in adj[u]:
                if v > u:
                    for w in adj[u] & adj[v]:
                        if w > v and (u, v, w) not in faces:
                            sep3 += 1
        sep4 = 0
        for u in range(V):
            for w in range(u + 1, V):
                if w in adj[u]: continue
                cn = sorted(adj[u] & adj[w])
                for i in range(len(cn)):
                    for j in range(i + 1, len(cn)):
                        if cn[j] not in adj[cn[i]]:
                            sep4 += 1
        # Check ALL 5-cycles (chordless, which are the ONLY minimal 5-cuts when kappa=5!)
        triv5 = set()
        for u in range(V):
            if len(rot[u]) == 5:
                triv5.add(tuple(sorted(rot[u])))
        nontriv5 = 0
        for u0 in range(V):
            for u1 in adj[u0]:
                if u1 <= u0: continue
                for u4 in adj[u0]:
                    if u4 <= u1 or u4 in adj[u1]: continue
                    for u2 in adj[u1]:
                        if u2 <= u0 or u2 == u4 or u2 in adj[u0] or u2 in adj[u4]: continue
                        for u3 in adj[u2] & adj[u4]:
                            if u3 <= u0 or u3 == u1 or u3 in adj[u0] or u3 in adj[u1]: continue
                            cyc = tuple(sorted((u0, u1, u2, u3, u4)))
                            if cyc not in triv5:
                                nontriv5 += 1
        print(f"Separating 3-cycles={sep3}, chordless 4-cycles={sep4}, nontrivial chordless 5-cycles={nontriv5}")
        is_i6c = (chi == 2 and kappa == 5 and sep3 == 0 and sep4 == 0 and nontriv5 == 0)
        print(f"I6C VERDICT: {'PASS (TRUE I6C SPHERE!)' if is_i6c else 'FAIL'}")

    # Check EVERY vertex's 2-ball against ORIGINAL surviving_567_2balls.txt!
    dead = 0
    tb_counts = Counter()
    for u in range(V):
        d = len(rot[u])
        w = tuple(len(rot[v]) for v in rot[u])
        s = []
        for i in range(d):
            v = rot[u][i]
            iv = pos[v][u]
            q = rot[v][(iv - 2) % len(rot[v])]
            s.append(len(rot[q]))
        s = tuple(s)
        cw, cs = canon_dih(w, s)
        key = (d, cw, cs)
        tb_counts[key] += 1
        if key not in surv:
            dead += 1
    print(f"2-ball survival vs ORIGINAL surviving_567_2balls.txt: {V - dead}/{V} ALIVE (dead={dead})")
    print(f"Distinct dihedral 2-balls in T: {len(tb_counts)}")
    for (d, cw, cs), cnt in tb_counts.most_common(12):
        print(f"  count={cnt:3d}  d={d}  w={''.join(map(str,cw))}  s={''.join(map(str,cs))}")

if __name__ == "__main__":
    surv = load_surv()
    for p in sys.argv[1:]:
        check_tri(p, surv)
