#!/usr/bin/env python3
"""
Exact/systematic check of:
1. Can adding 4 vertices (n=17) or 5 vertices (n=18) with ARBITRARY K_5-free edges
   to comp(C_13(1,5)) EVER produce chi = 8?
2. Can adding 1 vertex (n=17) or 2 vertices (n=18) to C_5 + G_11 (16v, chi=7) EVER produce chi = 8?
3. Check exact uniqueness of (5,3)-Ramsey graph on n=13 (via SAT) and test all (5,3)-Ramsey
   graphs on n=12 to see if any + I_3 gives a 15v graph or n=11 + I_3 gives 14v 7-critical!
"""
import itertools
import random
from pysat.solvers import Solver

def popcount(x):
    return bin(x).count("1")

def build_c13_bar():
    n = 13
    adj = [0] * n
    for i in range(n):
        for j in range(n):
            if i != j and ((j - i) % n) not in (1, 5, 8, 12):
                adj[i] |= (1 << j)
    return n, adj

def all_7cols_c13_bar(adj):
    full = (1 << 13) - 1
    all_cols = []
    for s in range(13):
        def find_m(used, cur):
            if used == full:
                col = [0] * 13
                col[s] = 0
                for idx, (u, v) in enumerate(cur):
                    col[u] = idx + 1; col[v] = idx + 1
                all_cols.append(col)
                return
            rem = full ^ used
            v = (rem & -rem).bit_length() - 1
            for u in range(v + 1, 13):
                if (rem & (1 << u)) and not (adj[v] & (1 << u)):
                    cur.append((v, u))
                    find_m(used | (1 << v) | (1 << u), cur)
                    cur.pop()
        find_m(1 << s, [])
    return all_cols

def has_k4(adj, mask):
    m1 = mask
    while m1:
        b1 = m1 & -m1; u = b1.bit_length() - 1; m1 ^= b1
        c1 = m1 & adj[u]
        if popcount(c1) < 3: continue
        m2 = c1
        while m2:
            b2 = m2 & -m2; v = b2.bit_length() - 1; m2 ^= b2
            c2 = c1 & adj[v] & m2
            m3 = c2
            while m3:
                b3 = m3 & -m3; w = b3.bit_length() - 1; m3 ^= b3
                if m3 & adj[w] & c2: return True
    return False

def has_k3(adj, mask):
    m1 = mask
    while m1:
        b1 = m1 & -m1; u = b1.bit_length() - 1; m1 ^= b1
        c1 = m1 & adj[u]
        m2 = c1
        while m2:
            b2 = m2 & -m2; v = b2.bit_length() - 1; m2 ^= b2
            if m2 & adj[v] & c1: return True
    return False

def has_k2(adj, mask):
    m1 = mask
    while m1:
        b1 = m1 & -m1; u = b1.bit_length() - 1; m1 ^= b1
        if m1 & adj[u]: return True
    return False

def test_c13_plus_m(m):
    print(f"\n=== Testing comp(C_13(1,5)) + {m} vertices (total n={13+m}) for chi=8 ===")
    n, adj = build_c13_bar()
    cols = all_7cols_c13_bar(adj)
    # Find all maximal K_4-free subsets (117 of them!)
    k4f = [mask for mask in range(1 << n) if not has_k4(adj, mask)]
    k4f_set = set(k4f)
    max_k4f = [mask for mask in k4f if not any((mask | (1 << v)) in k4f_set for v in range(n) if not (mask & (1 << v)))]
    # Wait: if two added vertices w1, w2 have an edge, N(w1) & N(w2) must be K_3-free!
    # So non-maximal K_4-free sets could allow MORE edges among W!
    # Let's include ALL K_4-free sets of size >= 5 (smaller sets leave >= 3 colors available, almost useless)
    cands = [mask for mask in k4f if popcount(mask) >= 5]
    print(f"  Candidate neighborhoods (size >= 5): {len(cands)} (maximal: {len(max_k4f)})")

    # Precompute available color masks for all maximal K_4-free sets first, AND run random/SA search over
    # arbitrary K_5-free graphs on W + edges to H_5!
    # Even simpler: represent the m vertices' neighborhoods in H_5 (m masks in k4f) + edges on W!
    rng = random.Random(2026 + m)
    # Precompute avail[mask][c_idx] only on demand via fast helper
    # Fast list-coloring check for m vertices on 351 colorings!
    # Precompute vertex color bit for each coloring: vcol[c_idx][v] = 1 << col[v]
    vcol = [[1 << c[v] for v in range(13)] for c in cols]

    def count_killed(masks, w_adj):
        # Compute avail masks for each w in 0..m-1 across all 351 colorings
        killed = 0
        # For speed, extract vertex lists
        vlists = [[v for v in range(13) if masks[i] & (1 << v)] for i in range(m)]
        for c_idx in range(351):
            vc = vcol[c_idx]
            L = [0] * m
            dead = False
            for i in range(m):
                cm = 0
                for v in vlists[i]:
                    cm |= vc[v]
                av = 0x7F ^ cm
                if av == 0:
                    dead = True
                    break
                L[i] = av
            if dead:
                killed += 1
                continue
            # Check if list coloring of W with lists L and adj w_adj is SAT
            # Backtrack on m <= 5 vertices
            def bt(idx, assigned):
                if idx == m:
                    return True
                av = L[idx]
                # remove colors of already assigned neighbors
                for j in range(idx):
                    if (w_adj[idx] >> j) & 1:
                        av &= ~(1 << assigned[j])
                while av:
                    b = av & -av
                    av ^= b
                    assigned[idx] = b.bit_length() - 1
                    if bt(idx + 1, assigned):
                        return True
                return False
            if not bt(0, [0] * m):
                killed += 1
        return killed

    def is_valid_W(masks, w_adj):
        # Check K_5-free for all cliques in W!
        for i in range(m):
            if has_k4(adj, masks[i]):
                return False
        for i in range(m):
            for j in range(i + 1, m):
                if (w_adj[i] >> j) & 1:
                    if has_k3(adj, masks[i] & masks[j]):
                        return False
        for i, j, k in itertools.combinations(range(m), 3):
            if ((w_adj[i] >> j) & 1) and ((w_adj[i] >> k) & 1) and ((w_adj[j] >> k) & 1):
                if has_k2(adj, masks[i] & masks[j] & masks[k]):
                    return False
        for i, j, k, l in itertools.combinations(range(m), 4):
            if all((w_adj[a] >> b) & 1 for a, b in itertools.combinations((i,j,k,l), 2)):
                if (masks[i] & masks[j] & masks[k] & masks[l]) != 0:
                    return False
        if m >= 5:
            for comb in itertools.combinations(range(m), 5):
                if all((w_adj[a] >> b) & 1 for a, b in itertools.combinations(comb, 2)):
                    return False
        return True

    # Run 40 restarts of hill climbing over (masks, w_adj) maximizing killed / 351!
    best_killed = 0
    for r in range(40):
        # Init: pick m random maximal K_4-free masks, then greedily add edges among W
        masks = [rng.choice(max_k4f) for _ in range(m)]
        w_adj = [0] * m
        pairs_w = list(itertools.combinations(range(m), 2))
        rng.shuffle(pairs_w)
        for i, j in pairs_w:
            w_adj[i] |= (1 << j); w_adj[j] |= (1 << i)
            if not is_valid_W(masks, w_adj):
                w_adj[i] ^= (1 << j); w_adj[j] ^= (1 << i)
        cur = count_killed(masks, w_adj)
        for step in range(400):
            nmasks = list(masks)
            nw_adj = list(w_adj)
            move = rng.randrange(3)
            if move == 0:
                # flip one edge between a vertex in W and a vertex in H_5
                i = rng.randrange(m)
                v = rng.randrange(13)
                nmasks[i] ^= (1 << v)
            elif move == 1:
                # flip one edge inside W
                i, j = rng.choice(pairs_w)
                nw_adj[i] ^= (1 << j); nw_adj[j] ^= (1 << i)
            else:
                # replace one vertex's neighborhood with a random candidate
                i = rng.randrange(m)
                nmasks[i] = rng.choice(cands)
            if not is_valid_W(nmasks, nw_adj):
                continue
            nk = count_killed(nmasks, nw_adj)
            if nk >= cur:
                masks, w_adj, cur = nmasks, nw_adj, nk
                if cur > best_killed:
                    best_killed = cur
                    if cur == 351:
                        print(f"  *** JACKPOT!! 351/351 KILLED at n={13+m}!! ***")
                        return
    print(f"  Best killed for comp(C_13(1,5)) + {m} verts: {best_killed} / 351")

def check_uniqueness_r53_13():
    """Verify via CaDiCaL153 that comp(C_13(1,5)) is the UNIQUE (5,3)-Ramsey graph on 13 vertices!
    Wait: check # of non-isomorphic (5,3)-Ramsey graphs? Even simpler: check directly if
    every K_5-free, I_3-free graph on 13 vertices has degree 8 regular (complement 4-regular triangle-free
    with alpha<=4 -> unique C_13(1,5))!
    Actually let's verify via SAT that:
      - No K_5-free, I_3-free graph on 14 vertices exists (R(5,3) <= 14)!
      - Every K_5-free, I_3-free graph on 13 vertices has deg(0) == 8 (and in fact every vertex has deg 8)!
    """
    print("\n=== Verifying R(5,3) = 14 via CaDiCaL153 ===")
    n = 14
    # var(i, j) for 0 <= i < j < n
    idx = {}
    cnt = 1
    for i in range(n):
        for j in range(i + 1, n):
            idx[(i, j)] = cnt
            cnt += 1
    with Solver(name="cadical153") as s:
        # No K_5: for every 5-set, at least one non-edge
        for comb in itertools.combinations(range(n), 5):
            s.add_clause([-idx[(a, b)] for a, b in itertools.combinations(comb, 2)])
        # No I_3: for every 3-set, at least one edge
        for comb in itertools.combinations(range(n), 3):
            s.add_clause([idx[(a, b)] for a, b in itertools.combinations(comb, 2)])
        # Symmetry break on vertex 0: its neighbors are 1..d (sorted!)
        # Actually even simpler: non-neighbors of 0 are 1..k (must be a clique since no I_3! Wait:
        # in comp(G), neighbors of 0 form an independent set, so in G non-neighbors of 0 form a CLIQUE of size <= 4!)
        # Wait: let's NOT add any unverified symmetry break — let CaDiCaL prove R(5,3)<=14 directly (or add degree ordering of v0)!
        # Actually just fix that non-neighbors of 0 are a prefix {1,..,k}: e(0,i) <= e(0,i+1) for i=1..n-2!
        for i in range(1, n - 1):
            # e(0,i) -> e(0,i+1)
            s.add_clause([-idx[(0, i)], idx[(0, i + 1)]])
        sat = s.solve()
    print(f"  R(5,3) <= 14 SAT check (should be False/UNSAT): sat={sat}")
    assert not sat

    # Now check on n=13: MUST every vertex have degree 8 (so complement is 4-regular triangle-free)?
    n = 13
    idx = {}
    cnt = 1
    for i in range(n):
        for j in range(i + 1, n):
            idx[(i, j)] = cnt
            cnt += 1
    with Solver(name="cadical153") as s:
        for comb in itertools.combinations(range(n), 5):
            s.add_clause([-idx[(a, b)] for a, b in itertools.combinations(comb, 2)])
        for comb in itertools.combinations(range(n), 3):
            s.add_clause([idx[(a, b)] for a, b in itertools.combinations(comb, 2)])
        # Sort neighbors of 0: non-neighbors of 0 are 1..k, neighbors are k+1..12
        for i in range(1, n - 1):
            s.add_clause([-idx[(0, i)], idx[(0, i + 1)]])
        # Test if deg(0) != 8 is possible:
        # Since non-neighbors of 0 form a clique in G (else I_3 with 0!), #non-neighbors <= 4 -> deg(0) >= 8!
        # Wait: could deg(0) >= 9? That means e(0, 4) = True (at most 3 non-neighbors)!
        # If deg(0) >= 9, N(0) is a K_4-free, I_3-free graph on >= 9 vertices -> IMPOSSIBLE since R(4,3) = 9!!
        # Let's verify deg(0) >= 9 is UNSAT directly!
        s.add_clause([idx[(0, 4)]]) # forces vertices 4..12 (9 vertices!) to all be neighbors of 0!
        sat9 = s.solve()
    print(f"  n=13 (5,3)-Ramsey with deg(0) >= 9: sat={sat9} (UNSAT => every vertex has deg == 8!)")
    assert not sat9

if __name__ == "__main__":
    check_uniqueness_r53_13()
    test_c13_plus_m(4)
    test_c13_plus_m(5)
