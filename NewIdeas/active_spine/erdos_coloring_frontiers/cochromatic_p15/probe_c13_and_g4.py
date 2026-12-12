#!/usr/bin/env python3
"""
Fast exact probe for Front A:
1. Check complement of C_13(1,5) (the unique R(5,3)-1 = 13-vertex graph with omega=4, alpha=2)
   for Steiner's Lemma 3.1 at k=5 (covered by 4 cliques, omega<5, does every proper 7-coloring
   have a K_4-free rainbow 7-set?).
2. Check G_4 = M_4(H) (Steiner's Theorem 1.4 graph) for:
   (a) Does every proper 7-coloring of G_4 have a K_4-free rainbow 7-set?
   (b) Does every proper 7-coloring of G_4 have, for EVERY 6-subset S of {0..6},
       a K_4-free 6-set Y in V(G_4) with c(Y) = S? (which proves chi(M_4(G_4 + T_4)) = 8!)
"""
import itertools
from collections import defaultdict

# ============================================================
# Helper: clique number and K_4-freeness via bitmasks
# ============================================================
def has_k4(adj_masks, verts):
    """Exact check whether induced subgraph on verts contains K_4."""
    vlist = list(verts)
    m = len(vlist)
    if m < 4:
        return False
    submask = 0
    for v in vlist:
        submask |= (1 << v)
    for i in range(m):
        u = vlist[i]
        nu = adj_masks[u] & submask
        # iterate v > u in nu
        for j in range(i + 1, m):
            v = vlist[j]
            if not (nu & (1 << v)):
                continue
            nuv = nu & adj_masks[v]
            # need edge inside nuv among verts with index > j
            for k in range(j + 1, m):
                w = vlist[k]
                if not (nuv & (1 << w)):
                    continue
                nuvw = nuv & adj_masks[w]
                if nuvw:
                    # check if any vertex in nuvw has index > k (actually any in nuvw works!)
                    return True
    return False

def popcount(x):
    return bin(x).count("1")

def clique_number(adj_masks, n):
    """Exact Bron-Kerbosch / recursive clique number for small n."""
    best = [0]
    def rec(cand, size):
        if size + popcount(cand) <= best[0]:
            return
        if cand == 0:
            if size > best[0]:
                best[0] = size
            return
        while cand:
            if size + popcount(cand) <= best[0]:
                return
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            rec(cand & adj_masks[v], size + 1)
    rec((1 << n) - 1, 0)
    return best[0]

# ============================================================
# TEST 1: G = complement(C_13(1, 5))
# ============================================================
def test_c13_complement():
    print("=== TEST 1: complement(C_13(1, 5)) ===")
    n = 13
    # C_13(1, 5) has edges for diff in {1, 5, 8, 12} mod 13
    # Its complement has edges for diff in {2, 3, 4, 6, 7, 9, 10, 11} mod 13
    adj = [0] * n
    for i in range(n):
        for j in range(n):
            if i != j:
                d = (j - i) % n
                if d not in (1, 5, 8, 12):
                    adj[i] |= (1 << j)
    w = clique_number(adj, n)
    comp_adj = [((1 << n) - 1) ^ (1 << i) ^ adj[i] for i in range(n)]
    alpha = clique_number(comp_adj, n)
    print(f"n={n}, omega={w}, alpha={alpha}")

    # Check if V can be partitioned into 4 cliques
    cliques = []
    for r in range(1, 5):
        for comb in itertools.combinations(range(n), r):
            ok = True
            for a, b in itertools.combinations(comb, 2):
                if not (adj[a] & (1 << b)):
                    ok = False
                    break
            if ok:
                m = 0
                for v in comb:
                    m |= (1 << v)
                cliques.append(m)
    # Find 4 cliques covering (1<<13)-1
    full = (1 << n) - 1
    # cliques of size 4 and 3
    c4 = [m for m in cliques if popcount(m) == 4]
    c3 = [m for m in cliques if popcount(m) == 3]
    found_part = None
    for m1 in c4:
        rem1 = full ^ m1
        # need 3 disjoint c3 covering rem1
        c3_sub = [m for m in c3 if (m & m1) == 0]
        # pick first element of rem1
        v0 = (rem1 & -rem1).bit_length() - 1
        for m2 in c3_sub:
            if not (m2 & (1 << v0)):
                continue
            rem2 = rem1 ^ m2
            v1 = (rem2 & -rem2).bit_length() - 1
            for m3 in c3_sub:
                if (m3 & m2) == 0 and (m3 & (1 << v1)):
                    m4 = rem2 ^ m3
                    if m4 in c3_sub:
                        found_part = (m1, m2, m3, m4)
                        break
            if found_part:
                break
        if found_part:
            break
    print(f"4-clique partition exists: {found_part is not None}")
    if found_part:
        print("  partition:", [[i for i in range(n) if m & (1<<i)] for m in found_part])

    # Enumerate ALL proper 7-colorings up to color permutation!
    # Since alpha = 2, every color class has size 1 or 2!
    # With 13 vertices and 7 colors, there MUST be 6 pairs (non-edges) and 1 singleton!
    # Wait: that's SO EASY to enumerate!
    # A proper 7-coloring is literally a matching of size 6 in C_13(1, 5)!
    non_edges = []
    for i in range(n):
        for j in range(i + 1, n):
            if not (adj[i] & (1 << j)):
                non_edges.append((i, j))
    print(f"Number of non-edges (edges of C_13(1,5)): {len(non_edges)}")
    # By vertex transitivity, fix the singleton vertex to be 0!
    # Find all perfect matchings of C_13(1,5) - {0} (12 vertices, degree <= 4)!
    matchings = []
    def find_matchings(used_mask, cur):
        if used_mask == full:
            matchings.append(list(cur))
            return
        rem = full ^ used_mask
        v = (rem & -rem).bit_length() - 1
        for u in range(v + 1, n):
            if (rem & (1 << u)) and not (adj[v] & (1 << u)):
                cur.append((v, u))
                find_matchings(used_mask | (1 << v) | (1 << u), cur)
                cur.pop()
    find_matchings(1 << 0, [])
    print(f"Number of proper 7-colorings with singleton=0 (up to color perm): {len(matchings)}")

    # For each matching, check if there is a K_4-free rainbow 7-set!
    # A rainbow 7-set picks 0 plus 1 vertex from each of the 6 pairs (2^6 = 64 choices)!
    bad = []
    for idx, M in enumerate(matchings):
        ok = False
        for bits in range(1 << 6):
            verts = [0] + [M[i][(bits >> i) & 1] for i in range(6)]
            if not has_k4(adj, verts):
                ok = True
                break
        if not ok:
            bad.append(M)
    print(f"Proper 7-colorings WITHOUT a K_4-free rainbow 7-set: {len(bad)} / {len(matchings)}")
    if bad:
        print("  Example bad coloring (classes):", [(0,)] + bad[0])
    else:
        print("  *** BOOM!! EVERY proper 7-coloring of complement(C_13(1,5)) has a K_4-free rainbow 7-set!! ***")

# ============================================================
# TEST 2: Steiner's H (11 vertices) and G_4 = M_4(H)
# ============================================================
def build_steiner_H():
    # C1 = {0,1,2,3,4}, C2 = {5,6,7,8,9}, v = 10 adj to x1=0, x2=5
    n = 11
    adj = [0] * n
    def add_e(u, w):
        adj[u] |= (1 << w)
        adj[w] |= (1 << u)
    for i in range(5):
        add_e(i, (i + 1) % 5)
        add_e(5 + i, 5 + (i + 1) % 5)
    for i in range(5):
        for j in range(5, 10):
            add_e(i, j)
    add_e(10, 0)
    add_e(10, 5)
    return n, adj

def test_G4_rainbow():
    print("\n=== TEST 2: G_4 = M_4(H) proper 7-colorings ===")
    n, adj = build_steiner_H()
    print(f"H: n={n}, omega={clique_number(adj, n)}")

    # Enumerate ALL K_4-free subsets of H (2^11 = 2048 subsets)
    k4_free_masks = []
    for mask in range(1 << n):
        verts = [i for i in range(n) if mask & (1 << i)]
        if not has_k4(adj, verts):
            k4_free_masks.append(mask)
    print(f"Number of K_4-free subsets of H: {len(k4_free_masks)} / {1<<n}")

    # Enumerate all proper 7-colorings of H up to color permutation!
    # Wait: C1 and C2 are completely joined, so c(C1) and c(C2) are disjoint!
    # Each needs >= 3 colors, total <= 7 colors, so (|c(C1)|, |c(C2)|) is:
    # (3, 3) with c(v) in c(C1) or c(C2) or new color 6,
    # OR (4, 3) (by symmetry of C1 <-> C2, enough to check |c(C1)| >= |c(C2)|!)
    # Let's just enumerate ALL proper 3- and 4-colorings of C_5 with canonical color labels
    def colorings_c5(k, offset=0):
        res = []
        # vertices 0..4 of C5
        for col in itertools.product(range(offset, offset + k), repeat=5):
            if any(col[i] == col[(i + 1) % 5] for i in range(5)):
                continue
            if len(set(col)) != k:
                continue
            res.append(col)
        return res

    # Deduplicate C_5 colorings up to color permutation? No, better: up to color relabeling on C1 and C2
    def canon_c5(k, offset=0):
        seen = set()
        res = []
        for col in colorings_c5(k, offset):
            # canonicalize colors by order of first appearance
            mp = {}
            nxt = offset
            cc = []
            for x in col:
                if x not in mp:
                    mp[x] = nxt
                    nxt += 1
                cc.append(mp[x])
            cc = tuple(cc)
            if cc not in seen:
                seen.add(cc)
                res.append(cc)
        return res

    c5_3 = canon_c5(3, 0)
    c5_3_hi = canon_c5(3, 3)
    c5_4 = canon_c5(4, 0)
    c5_3_hi4 = canon_c5(3, 4)
    print(f"Canonical C_5 colorings: 3-col={len(c5_3)}, 4-col={len(c5_4)}")

    # Build all canonical proper <=7-colorings of H (up to C1<->C2 symmetry and color permutation)
    h_colorings = []
    # Case 1: |c(C1)|=3 ({0,1,2}), |c(C2)|=3 ({3,4,5}), c(v) in {0..6} \ {c(0), c(5)}
    for col1 in c5_3:
        for col2 in c5_3_hi:
            for cv in range(7):
                if cv != col1[0] and cv != col2[0]:
                    h_colorings.append(col1 + col2 + (cv,))
    # Case 2: |c(C1)|=4 ({0,1,2,3}), |c(C2)|=3 ({4,5,6}), c(v) in {0..6} \ {c(0), c(5)}
    for col1 in c5_4:
        for col2 in c5_3_hi4:
            for cv in range(7):
                if cv != col1[0] and cv != col2[0]:
                    h_colorings.append(col1 + col2 + (cv,))
    print(f"Total canonical proper <=7-colorings of H to test: {len(h_colorings)}")

    # For each coloring c of H:
    # Let's check BOTH:
    # (A) For G_4 + T_4 (i.e. EVERY 6-subset S of {0..6}, does G_4 have a K_4-free set of colors S
    #     regardless of how adversary colors non-forced vertices of I_1?)
    # (B) For G_4 alone (does EVERY proper 7-coloring of G_4 extending c have a K_4-free rainbow 7-set?)
    #
    # Wait: how does the adversary color I_1 = union_{Z in K4_free} V_Z?
    # For each K_4-free mask Z, the available colors for V_Z are A(Z) = {0..6} \ c(Z).
    # Since V_Z can be arbitrarily large, the adversary CAN assign ALL vertices in V_Z the SAME color,
    # OR different colors; to AVOID rainbow sets, the adversary should pick ONE color f(Z) in A(Z)
    # for all of V_Z! (Giving a vertex in V_Z MORE colors only helps the rainbow-finder!)
    #Wait: let's double check that! Yes: if V_Z gets a subset of colors F(Z) != empty, picking a single
    # color f(Z) in F(Z) for all vertices of V_Z gives a subset of available rainbow sets!
    # So the adversary chooses ONE color f(Z) in A(Z) for each K_4-free Z!
    # Wait: if |A(Z)| = 1 (i.e., |c(Z)| = 6), f(Z) is FORCED!
    # First let's check using ONLY forced vertices (|c(Z)| = 6) for BOTH (A) and (B)!

    # Precompute for each mask in k4_free_masks its vertices list
    # Better: precompute is_k4_free[mask] for all 2048 masks
    is_k4_free = [False] * (1 << n)
    for m in k4_free_masks:
        is_k4_free[m] = True
    # Also precompute is_k3_free[mask] for checking if N(z) cap Y has a triangle!
    is_k3_free = [False] * (1 << n)
    for mask in range(1 << n):
        # check triangle
        tri = False
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            nu = adj[u] & m
            mm = nu
            while mm:
                lsb2 = mm & -mm
                v = lsb2.bit_length() - 1
                mm ^= lsb2
                if adj[v] & mm:
                    tri = True
                    break
            if tri:
                break
        is_k3_free[mask] = not tri

    fail_6sub_forced = []
    fail_7set_forced = []

    for col in h_colorings:
        # Compute color bitmask for each mask in k4_free_masks
        # col_mask[mask] = bitmask of colors appearing on mask
        col_mask = [0] * (1 << n)
        for v in range(n):
            b = 1 << v
            cb = 1 << col[v]
            for m in range(b):
                col_mask[m | b] = col_mask[m] | cb

        # Group K_4-free masks by their color bitmask
        k4f_by_cm = defaultdict(list)
        for m in k4_free_masks:
            k4f_by_cm[col_mask[m]].append(m)

        # Forced vertices in I_1: for each color g in 0..6, forced_Z[g] = list of K_4-free masks Z
        # with col_mask[Z] == 0x7F ^ (1 << g)
        forced_Z = [[] for _ in range(7)]
        for g in range(7):
            forced_Z[g] = k4f_by_cm[0x7F ^ (1 << g)]

        # Test (A): For EVERY 6-subset S = 0x7F ^ (1 << drop) (drop in 0..6):
        # Can we get a K_4-free set with colors S using H + at most 1 forced vertex from I_1?
        # (Or 2 forced vertices from I_1 if 2 colors missing? Wait: H uses >= 6 colors, so at most 1 color of S is missing from H!)
        ok_all_6 = True
        bad_drop = None
        for drop in range(7):
            S = 0x7F ^ (1 << drop)
            # Option 1: directly in H!
            if k4f_by_cm[S]:
                continue
            # Option 2: one forced vertex z in V_Z of some color g in S, plus Y in H with col_mask[Y] == S ^ (1<<g)
            # such that Y is K_4-free AND (Y & Z) is K_3-free!
            found = False
            for g in range(7):
                if not (S & (1 << g)):
                    continue
                if not forced_Z[g]:
                    continue
                S_rem = S ^ (1 << g)
                Y_list = k4f_by_cm[S_rem]
                if not Y_list:
                    continue
                for Z in forced_Z[g]:
                    for Y in Y_list:
                        if is_k3_free[Y & Z]:
                            found = True
                            break
                    if found:
                        break
                if found:
                    break
            if not found:
                ok_all_6 = False
                bad_drop = drop
                break
        if not ok_all_6:
            fail_6sub_forced.append((col, bad_drop))

        # Test (B): 7-set using ONLY forced vertices in I_1 (0, 1, or 2 forced vertices; note I_1 is independent!)
        # 0 forced: k4f_by_cm[0x7F]
        ok_7 = bool(k4f_by_cm[0x7F])
        if not ok_7:
            # 1 forced vertex z in V_Z (color g) + Y in H (colors 0x7F ^ (1<<g)), Y K_4-free, Y&Z K_3-free
            for g in range(7):
                if not forced_Z[g]:
                    continue
                Y_list = k4f_by_cm[0x7F ^ (1 << g)]
                for Z in forced_Z[g]:
                    for Y in Y_list:
                        if is_k3_free[Y & Z]:
                            ok_7 = True
                            break
                    if ok_7:
                        break
                if ok_7:
                    break
        if not ok_7:
            # 2 forced vertices z1 (color g1, mask Z1) and z2 (color g2, mask Z2) + Y in H
            # Since z1, z2 are non-adjacent, Y u {z1, z2} is K_4-free iff Y is K_4-free, Y&Z1 is K_3-free, Y&Z2 is K_3-free!
            for g1 in range(7):
                if not forced_Z[g1]:
                    continue
                for g2 in range(g1 + 1, 7):
                    if not forced_Z[g2]:
                        continue
                    Y_list = k4f_by_cm[0x7F ^ (1 << g1) ^ (1 << g2)]
                    if not Y_list:
                        continue
                    for Y in Y_list:
                        # check if there is Z1 in forced_Z[g1] with is_k3_free[Y & Z1]
                        if any(is_k3_free[Y & Z1] for Z1 in forced_Z[g1]) and any(is_k3_free[Y & Z2] for Z2 in forced_Z[g2]):
                            ok_7 = True
                            break
                    if ok_7:
                        break
                if ok_7:
                    break
        if not ok_7:
            fail_7set_forced.append(col)

    print(f"TEST (A) [G_4 + T_4, forced I_1 only]: failed {len(fail_6sub_forced)} / {len(h_colorings)}")
    if fail_6sub_forced:
        print("  Example fail (A):", fail_6sub_forced[0])
    else:
        print("  *** BOOM!! EVERY proper 7-coloring of G_4 has a K_4-free 6-set for EVERY 6-subset of colors (using ONLY forced I_1)!! ***")

    print(f"TEST (B) [G_4 alone, forced I_1 only]: failed {len(fail_7set_forced)} / {len(h_colorings)}")
    if fail_7set_forced:
        print("  Example fail (B):", fail_7set_forced[0])

if __name__ == "__main__":
    test_c13_complement()
    test_G4_rainbow()
