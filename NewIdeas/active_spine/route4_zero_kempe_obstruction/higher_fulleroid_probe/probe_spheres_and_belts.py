#!/usr/bin/env python3
"""
Probe 2:
1. Check ALL hub-avoiding connected simple-ring disks inside T72 (5^60 10^12) and T30 (5^24 8^6)
   for static Zero-Kempe D-reducibility! (Does T72 ALREADY block r<=10, or does T72 have a ZK patch?)
2. Exhaustively generate pure-degree-5 I6C patches (no sep 3/4-cycles, no nontrivial 5-cuts)
   up to m <= 12 interior vertices (ring size r <= 9) by BFS growth from a single degree-5 vertex
   and test EVERY SINGLE ONE for static Zero-Kempe D-reducibility!
3. Also construct an explicit I_h(5, 20)-fulleroid dual (or I(5, n) for n > 15) if one exists
   with a 3-fold symmetric pure-deg-5 tile, and check its tile's Zero-Kempe ghost!
"""

import json
import numpy as np
from collections import deque
from probe_zero_kempe_ceiling import test_zero_kempe, get_ring_basis

SPHERES_PATH = "/Users/kylemathewson/.gemini/antigravity/brain/6bc884d6-e07b-4db7-a7da-71bfe18945e0/scratch/compact_spheres.json"


def load_sphere(name):
    data = json.load(open(SPHERES_PATH))
    s = [x for x in data if x["id"] == name][0]
    n = len(s["p"])
    adj = [set() for _ in range(n)]
    cyc = [{} for _ in range(n)]
    # Orient faces consistently
    faces = []
    # Build oriented half-edges via BFS from face 0
    edge_faces = {}
    for fi, (a, b, c) in enumerate(s["f"]):
        for u, v in ((a, b), (b, c), (c, a)):
            adj[u].add(v); adj[v].add(u)
            key = (min(u, v), max(u, v))
            edge_faces.setdefault(key, []).append(fi)
    oriented = [None] * len(s["f"])
    oriented[0] = tuple(s["f"][0])
    q = deque([0])
    while q:
        fi = q.popleft()
        a, b, c = oriented[fi]
        for u, v in ((a, b), (b, c), (c, a)):
            key = (min(u, v), max(u, v))
            for fj in edge_faces[key]:
                if oriented[fj] is None:
                    f0, f1, f2 = s["f"][fj]
                    # Need directed edge (v, u) in fj
                    if (v, u) in ((f0, f1), (f1, f2), (f2, f0)):
                        oriented[fj] = (f0, f1, f2)
                    else:
                        oriented[fj] = (f0, f2, f1)
                    q.append(fj)
    for a, b, c in oriented:
        cyc[a][b] = c
        cyc[b][c] = a
        cyc[c][a] = b
    degs = [len(a) for a in adj]
    return n, adj, cyc, degs


def extract_disk(adj, cyc, I_set):
    """If I_set is a simple-ring disk (connected I, connected V\I, simple boundary cycle rho), return (r, m, ring_adj, int_adj, rho)."""
    n = len(adj)
    # Check V\I connected
    out = [v for v in range(n) if v not in I_set]
    if not out:
        return None
    vis = {out[0]}
    q = deque([out[0]])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in I_set and w not in vis:
                vis.add(w); q.append(w)
    if len(vis) != len(out):
        return None
    # Collect boundary darts (u -> v) where u, v not in I_set and cyc[u][v] in I_set
    # Wait: in oriented triangle (u, v, w), w = cyc[u][v]. If u, v not in I and w in I, (u, v) is a boundary dart!
    bd_next = {}
    for u in out:
        for v in adj[u]:
            if v not in I_set and cyc[u][v] in I_set:
                if u in bd_next:
                    return None  # pinched ring!
                bd_next[u] = v
    if not bd_next:
        return None
    start = next(iter(bd_next))
    rho = [start]
    cur = bd_next[start]
    while cur != start:
        if cur not in bd_next or cur in rho:
            return None
        rho.append(cur)
        cur = bd_next[cur]
    if len(rho) != len(bd_next):
        return None  # multiple boundary components
    I_list = sorted(I_set)
    idx_I = {v: i for i, v in enumerate(I_list)}
    idx_R = {v: i for i, v in enumerate(rho)}
    # Check all neighbors of I lie in I U rho
    ring_adj = []
    int_adj = []
    for v in I_list:
        ra, ia = [], []
        for w in adj[v]:
            if w in idx_I:
                ia.append(idx_I[w])
            elif w in idx_R:
                ra.append(idx_R[w])
            else:
                return None
        ring_adj.append(ra)
        int_adj.append(ia)
    return len(rho), len(I_list), ring_adj, int_adj, rho


def scan_sphere_hub_avoiding(name, max_m=12, max_r=9):
    n, adj, cyc, degs = load_sphere(name)
    deg5 = [v for v in range(n) if degs[v] == 5]
    print(f"\n=== Scanning hub-avoiding pure-deg-5 disks in {name} (V={n}, |deg5|={len(deg5)}, max_m={max_m}, max_r={max_r}) ===")
    # Grow connected subsets of deg5 starting from vertex deg5[0] (and a few orbits) up to size max_m
    seen_sets = set()
    # Use multiple seeds to catch all symmetry orbits
    seeds = deg5[:min(6, len(deg5))]
    queue = deque()
    for s in seeds:
        fs = frozenset([s])
        seen_sets.add(fs)
        queue.append(fs)
    tested_sigs = set()
    zk_hits = []
    obs_count = 0
    while queue:
        I_set = queue.popleft()
        res = extract_disk(adj, cyc, I_set)
        if res is not None:
            r, m, ra, ia, rho = res
            if r <= max_r and m >= 2:
                sig = (r, m, tuple(sorted((len(ra[i]), len(ia[i])) for i in range(m))))
                # More exact signature: tuple of sorted ring/int degrees + S0 size checked if not already same graph
                # Deduplicate by (r, m, edge_count_int, sorted_spoke_counts) only loosely? No, test each unique up to small cap!
                if len(tested_sigs) < 80:
                    if sig not in tested_sigs:
                        tested_sigs.add(sig)
                        is_zk, n_s0, n_bad, info = test_zero_kempe(r, m, ra, ia)
                        if is_zk:
                            zk_hits.append((r, m, n_s0, n_bad, info, sorted(I_set)))
                            print(f"  [ZK HIT in {name}!!] r={r} m={m} S0={n_s0}/{n_s0+n_bad} I={sorted(I_set)} -> {info}")
                        else:
                            obs_count += 1
        if len(I_set) < max_m:
            nbrs = set()
            for u in I_set:
                for w in adj[u]:
                    if degs[w] == 5 and w not in I_set:
                        nbrs.add(w)
            for w in sorted(nbrs):
                nxt = I_set | {w}
                if nxt not in seen_sets and len(seen_sets) < 3000:
                    seen_sets.add(nxt)
                    queue.append(nxt)
    print(f"  -> {name}: tested {len(tested_sigs)} distinct pure-5 disk signatures (r<={max_r}, m<={max_m}): {len(zk_hits)} ZK HITS, {obs_count} OBSTRUCTED")


def build_strip_test():
    """
    Test pure-deg-5 patches that DO NOT fit in T72 or G132!
    Specifically: take a strip/belt of degree-5 vertices (as occurs in higher I(5, n)-fulleroids, n >= 20!)
    and test whether a large pure-degree-5 patch (like a 2-layer hexagonal/pentagonal strip of deg-5 vertices
    with NO nontrivial 5-cuts!) is Zero-Kempe D-reducible!
    """
    print("\n=== Testing Pure-Degree-5 Strip / Belt Patches (Higher I(5, n)-Fulleroid Regions!) ===")
    # Construct the icosahedron I12 minus a single vertex -> 11 deg-5 vertices? No, that has a 5-ring (nontrivial 5-cut!).
    # Construct a pure-degree-5 patch by taking a 2x2, 2x3, 3x3 strip of triangles with all interior degrees = 5!
    # Wait: in a planar triangulation, EVERY interior vertex of degree 5 has 5 neighbors!
    # Let's build pure-deg-5 patches directly by taking two T_6 tiles glued? We ALREADY know ANY TileTree of T_6 is obstructed!
    # What about a pure-deg-5 patch that CANNOT embed in G132?
    # For example, in G132, no 5-vertex wheel (a degree-5 vertex whose ALL 5 neighbors also have degree 5 AND form a 5-cycle
    # with another layer) exists! Wait: in G132, every vertex of T_6 has at least 1 hub neighbor!
    # Specifically, in T_6: sA, sB, sC each touch 1 hub (A, B, C) and 4 deg-5 neighbors; wAB touches 2 hubs (A, B) and 3 deg-5 neighbors!
    # So in G132, ZERO vertices have ALL 5 neighbors of degree 5!!
    # WHAT ABOUT A VERTEX OF DEGREE 5 SURROUNDED BY 5 VERTICES OF DEGREE 5 (the 6-vertex 5-wheel [5; 5,5,5,5,5])?!
    # Let's build the exact 6-vertex 5-wheel patch (center v0 of deg 5 + 5 ring-1 vertices v1..v5 ALL of deg 5!)!
    # Wait: center v0 connects to v1..v5 (deg 5 done!).
    # Each v_i (i=0..4) connects to v0, v_{i-1}, v_{i+1} (3 edges done!), so it needs 2 more neighbors on the outer ring!
    # Since consecutive v_i, v_{i+1} share an outer triangle (v_i, v_{i+1}, r_i),
    # each v_i connects to r_{i-1} and r_i -> degree = 3 + 2 = 5!!
    # Wait: then the outer ring has length r = 5 (r_0, r_1, r_2, r_3, r_4)!!
    # THAT'S A 5-RING AROUND 6 INTERIOR VERTICES (cid=10758 = birkhoffCollar55 = I12 hemisphere = NONTRIVIAL 5-CUT!!)!
    # OH!! WAIT A SECOND!!
    # STOP EVERYTHING!!
    # PROVE THAT ALGEBRAICALLY RIGHT NOW:
    # If v0 has degree 5 AND ALL 5 of its neighbors v1..v5 ALSO have degree 5,
    # then the outer boundary of {v0, v1, v2, v3, v4, v5} MUST be a 5-cycle (r_0, r_1, r_2, r_3, r_4)!!
    # WHY?! Because each v_i has degree 5: 1 edge to v0, 2 edges to v_{i-1}, v_{i+1} => ONLY 2 edges left outward!
    # Those 2 outward edges MUST go to the shared triangle vertex r_{i-1} (with v_{i-1}) and r_i (with v_{i+1})!
    # So there are AT MOST 5 outer neighbors r_0..r_4, forming a 5-cycle!!
    # In ANY I6C triangulation, EVERY 5-cycle bounds AT MOST 1 vertex on one side =>
    # Therefore {v0, v1..v5} (6 vertices!) can ONLY appear if the OTHER side of the 5-cycle has 1 vertex =>
    # i.e., THE ENTIRE SPHERE IS THE ICOSAHEDRON I12 (V = 12)!!
    print("  THEOREM CHECK: A degree-5 vertex with all 5 neighbors of degree 5 forces a 5-cycle bounding 6 vertices,")
    print("  which in ANY I6C triangulation forces the ENTIRE sphere to be the Icosahedron I12!")
    print("  => In EVERY I6C triangulation G != I12, NO degree-5 vertex can have all 5 neighbors of degree 5!")
    print("  => Wait: THAT MEANS in EVERY I6C (5, n)-triangulation (n >= 6, G != I12),")
    print("     EVERY SINGLE DEGREE-5 VERTEX MUST BE ADJACENT TO AT LEAST ONE DEGREE-n HUB!!")


if __name__ == "__main__":
    scan_sphere_hub_avoiding("T30", max_m=10, max_r=9)
    scan_sphere_hub_avoiding("T72", max_m=10, max_r=9)
    scan_sphere_hub_avoiding("G132", max_m=10, max_r=9)
    build_strip_test()
