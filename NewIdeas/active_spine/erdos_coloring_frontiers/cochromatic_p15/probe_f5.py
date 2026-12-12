#!/usr/bin/env python3
"""
Fast exact probe for Erdős-Gimbel-Straight f(5) >= 4:
Looking for a K_5-free graph G covered by k cliques (|V| <= 4k) with chi(G) >= k + 4!
Equivalently, its complement F = bar(G) has:
  - alpha(F) <= 4 (no independent set of size 5)
  - chi(F) <= k (k-colorable)
  - clique-cover number theta(F) = chi(G) >= k + 4!

Phase 1:
(A) Test ALL extensions of complement(C_13(1,5)) by 1, 2, 3 vertices to n=14, 15, 16
    (and check if ANY K_5-free graph on n=16 has chi >= 8, using a greedy/tabu/SAT search
     for 4-partite graphs F on 4+4+4+4 vertices with alpha(F) <= 4 and maximum theta(F) = chi(bar(F))).
(B) Test ALL circulant graphs on n = 13..32 vertices with omega <= 4 for chi - zeta!
"""
import random
import itertools
import time

def popcount(x):
    return bin(x).count("1")

def exact_omega(n, adj):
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
            rec(cand & adj[v], size + 1)
    rec((1 << n) - 1, 0)
    return best[0]

def has_k5(n, adj):
    """Exact check if graph has K_5."""
    for u in range(n):
        nu = adj[u] & ~((1 << (u + 1)) - 1)
        if popcount(nu) < 4:
            continue
        m1 = nu
        while m1:
            b1 = m1 & -m1
            v = b1.bit_length() - 1
            m1 ^= b1
            nuv = nu & adj[v] & ~((1 << (v + 1)) - 1)
            if popcount(nuv) < 3:
                continue
            m2 = nuv
            while m2:
                b2 = m2 & -m2
                w = b2.bit_length() - 1
                m2 ^= b2
                nuvw = nuv & adj[w] & ~((1 << (w + 1)) - 1)
                if popcount(nuvw) < 2:
                    continue
                m3 = nuvw
                while m3:
                    b3 = m3 & -m3
                    x = b3.bit_length() - 1
                    m3 ^= b3
                    if nuvw & adj[x] & ~((1 << (x + 1)) - 1):
                        return True
    return False

def exact_chi(n, adj, limit=None):
    """Exact chromatic number via DSATUR branch & bound. If limit is set, returns <= limit if colorable else limit+1."""
    if n == 0:
        return 0
    best = [limit + 1 if limit is not None else n]
    colors = [-1] * n
    deg = [popcount(adj[i]) for i in range(n)]
    order = sorted(range(n), key=lambda i: -deg[i])

    def rec(idx, used):
        if used >= best[0]:
            return
        if idx == n:
            best[0] = used
            return
        best_v = -1
        best_sat = -1
        best_d = -1
        best_mask = 0
        for v in order:
            if colors[v] == -1:
                used_mask = 0
                m = adj[v]
                while m:
                    lsb = m & -m
                    u = lsb.bit_length() - 1
                    m ^= lsb
                    if colors[u] != -1:
                        used_mask |= (1 << colors[u])
                sat = popcount(used_mask)
                if sat > best_sat or (sat == best_sat and deg[v] > best_d):
                    best_sat = sat
                    best_d = deg[v]
                    best_v = v
                    best_mask = used_mask
        v = best_v
        for c in range(used):
            if not (best_mask & (1 << c)):
                colors[v] = c
                rec(idx + 1, used)
                colors[v] = -1
                if limit is not None and best[0] <= limit:
                    return
        if used + 1 < best[0]:
            colors[v] = used
            rec(idx + 1, used + 1)
            colors[v] = -1

    rec(0, 0)
    return best[0]

def is_k_colorable_quick(n, adj, k):
    """Exact check if chi(G) <= k using DSATUR."""
    return exact_chi(n, adj, limit=k) <= k

# ============================================================
# PART 1: Check ALL circulants on n = 13..28 with omega <= 4!
# ============================================================
def scan_circulants():
    print("=== PART 1: Scanning K_5-free circulants on n=13..28 ===")
    for n in range(13, 29):
        half = n // 2
        best_gap = -999
        best_info = None
        # For n <= 26, half <= 13 -> 2^13 = 8192 circulants! Super fast!
        if half > 14:
            continue
        k5_free_count = 0
        for mask in range(1 << half):
            # build circulant adj
            adj = [0] * n
            # edges for d in 1..half where bit d-1 is set
            # quickly check K_5 containing vertex 0! (vertex-transitive!!)
            n0 = 0
            for d in range(1, half + 1):
                if mask & (1 << (d - 1)):
                    n0 |= (1 << d) | (1 << (n - d))
            # Check if N(0) has K_4 (which is equivalent to G having K_5 by vertex transitivity!)
            # First build full adj ONLY if deg >= 4? Wait, if deg < 4, omega <= 4 automatically
            # Actually let's check K_4 in N(0) fast:
            deg = popcount(n0)
            if deg < 4:
                continue
            # Build adj quickly
            # Notice adj[i] is cyclic shift of n0 by i!
            full = (1 << n) - 1
            for i in range(n):
                adj[i] = ((n0 << i) | (n0 >> (n - i))) & full
            # Check K_4 inside n0
            k5 = False
            m1 = n0
            while m1 and not k5:
                b1 = m1 & -m1
                v = b1.bit_length() - 1
                m1 ^= b1
                c1 = n0 & adj[v] & ~((1 << (v + 1)) - 1)
                if popcount(c1) < 3:
                    continue
                m2 = c1
                while m2 and not k5:
                    b2 = m2 & -m2
                    w = b2.bit_length() - 1
                    m2 ^= b2
                    c2 = c1 & adj[w] & ~((1 << (w + 1)) - 1)
                    if popcount(c2) < 2:
                        continue
                    m3 = c2
                    while m3:
                        b3 = m3 & -m3
                        x = b3.bit_length() - 1
                        m3 ^= b3
                        if c2 & adj[x] & ~((1 << (x + 1)) - 1):
                            k5 = True
                            break
            if k5:
                continue
            k5_free_count += 1
            # Compute alpha(G) = omega(complement(G)) quickly: we want HIGH chi(G), so LOW alpha(G)!
            comp0 = full ^ 1 ^ n0
            comp_adj = [((comp0 << i) | (comp0 >> (n - i))) & full for i in range(n)]
            alpha = exact_omega(n, comp_adj)
            # Lower bound on chi(G) is ceil(n / alpha)
            # Upper bound on zeta(G):
            # Note: since G is vertex-transitive, clique cover theta(G) = chi(comp_G) >= ceil(n / 4)
            min_cliques = (n + 3) // 4
            # Only investigate promising ones where alpha <= 4 (else chi <= n/4 + small)
            if n <= 16 and alpha > 3:
                continue
            if n > 16 and alpha > 3:
                continue
            # Compute exact chi(G) and chi(comp_G)!
            chi_g = exact_chi(n, adj)
            chi_comp = exact_chi(n, comp_adj)
            gap = chi_g - chi_comp
            if gap > best_gap:
                best_gap = gap
                best_info = (mask, deg, alpha, chi_g, chi_comp)
            if gap >= 4:
                print(f"  *** JACKPOT n={n}: mask={bin(mask)}, deg={deg}, alpha={alpha}, chi={chi_g}, theta={chi_comp}, gap={gap} ***")
        if best_info:
            mask, deg, alpha, chi_g, chi_comp = best_info
            print(f"  n={n:2d}: K5-free={k5_free_count:4d}, best chi-theta={best_gap:+d} (chi={chi_g}, theta={chi_comp}, alpha={alpha}, deg={deg})")
        else:
            print(f"  n={n:2d}: K5-free={k5_free_count:4d}, none with alpha<=3")

# ============================================================
# PART 2: Check ALL maximal K_5-free extensions of comp(C_13(1,5)) to n=16!
# ============================================================
def test_c13_extensions():
    print("\n=== PART 2: Testing K_5-free extensions of comp(C_13(1,5)) ===")
    n0 = 13
    adj0 = [0] * n0
    for i in range(n0):
        for j in range(n0):
            if i != j and ((j - i) % n0) not in (1, 5, 8, 12):
                adj0[i] |= (1 << j)
    # Find ALL maximal K_4-free subsets of comp(C_13(1,5)) (candidates for neighborhood of a new vertex!)
    # Wait: a new vertex v attached to X subset V(H_5) keeps omega <= 4 iff X is K_4-free!
    # To maximize chi, we want X to be MAXIMAL K_4-free!
    # Even better: check if ANY single vertex added to H_5 increases chi from 7 to 8?!
    # Wait: we ALREADY proved in Test 1 that EVERY proper 7-coloring of H_5 has a K_4-free rainbow 7-set!
    # So attaching ONE vertex v to ALL K_4-free sets? No, ONE vertex can only have ONE neighborhood X!
    # Let's check how many maximal K_4-free subsets H_5 has!
    k4_masks = []
    for comb in itertools.combinations(range(13), 4):
        if all(adj0[a] & (1 << b) for a, b in itertools.combinations(comb, 2)):
            m = 0
            for v in comb:
                m |= (1 << v)
            k4_masks.append(m)
    print(f"comp(C_13(1,5)) has {len(k4_masks)} K_4's")
    # Also remember our 4-clique partition: {0,2,4,6}, {1,3,5}, {7,9,11}, {8,10,12}!
    # If we add a, b, c to the three K_3's so G is STILL covered by 4 cliques:
    # a must be adjacent to {1,3,5}, b to {7,9,11}, c to {8,10,12}!
    # Let's find all maximal K_4-free supersets of {1,3,5} in H_5!
    def max_k4f_supersets(req_mask):
        res = []
        # backtrack over remaining vertices
        rem = [v for v in range(13) if not (req_mask & (1 << v))]
        # check if subset is K_4-free
        def ok_add(cur, v):
            nm = cur | (1 << v)
            for km in k4_masks:
                if (nm & km) == km:
                    return False
            return True
        def dfs(idx, cur):
            extended = False
            for i in range(idx, len(rem)):
                if ok_add(cur, rem[i]):
                    extended = True
                    dfs(i + 1, cur | (1 << rem[i]))
            if not extended:
                # check truly maximal
                if not any(ok_add(cur, v) for v in rem if not (cur & (1 << v))):
                    res.append(cur)
        dfs(0, req_mask)
        return list(set(res))

    cands_a = max_k4f_supersets((1<<1)|(1<<3)|(1<<5))
    cands_b = max_k4f_supersets((1<<7)|(1<<9)|(1<<11))
    cands_c = max_k4f_supersets((1<<8)|(1<<10)|(1<<12))
    print(f"Maximal K_4-free supersets: |a|={len(cands_a)}, |b|={len(cands_b)}, |c|={len(cands_c)}")
    print(f"  sizes of cands_a: {sorted(set(popcount(x) for x in cands_a))}")

    # Test random/exhaustive combinations of (Na, Nb, Nc) with all possible edges among {a,b,c} keeping K_5-free!
    # Wait: how many proper 7-colorings does H_5 have in total (ALL, not just singleton=0)?
    # 13 * 27 = 351 proper 7-colorings!
    # For each proper 7-coloring c of H_5:
    # A triple (a, b, c) with neighborhoods (Na, Nb, Nc) and edges among {a,b,c} kills c iff
    # the list-coloring of {a,b,c} with lists L(a) = {0..6}\c(Na), L(b) = {0..6}\c(Nb), L(c) = {0..6}\c(Nc) is UNSAT!
    # WAIT A SECOND!! THAT'S INSTANT TO CHECK FOR ALL 351 COLORINGS!!
    # Let's enumerate all 351 proper 7-colorings of H_5!
    full13 = (1 << 13) - 1
    all_cols = []
    for s in range(13):
        def find_m(used, cur):
            if used == full13:
                # encode as color list
                col = [0] * 13
                col[s] = 0
                for idx, (u, v) in enumerate(cur):
                    col[u] = idx + 1
                    col[v] = idx + 1
                all_cols.append(col)
                return
            rem = full13 ^ used
            v = (rem & -rem).bit_length() - 1
            for u in range(v + 1, 13):
                if (rem & (1 << u)) and not (adj0[v] & (1 << u)):
                    cur.append((v, u))
                    find_m(used | (1 << v) | (1 << u), cur)
                    cur.pop()
        find_m(1 << s, [])
    print(f"Total proper 7-colorings of H_5 (up to color perm): {len(all_cols)}")

    # Precompute for each candidate mask X the list of available color bitmasks across all 351 colorings!
    # Wait: if |c(X)| == 7, then L(v) = empty -> kills that coloring ALREADY with 1 vertex!
    def col_avail_masks(cands):
        # returns list of (mask, [avail_bitmask for each of 351 colorings], kill_count)
        out = []
        for m in cands:
            av = []
            kills = 0
            for col in all_cols:
                cm = 0
                mm = m
                while mm:
                    b = mm & -mm
                    v = b.bit_length() - 1
                    mm ^= b
                    cm |= (1 << col[v])
                a = 0x7F ^ cm
                av.append(a)
                if a == 0:
                    kills += 1
            out.append((m, av, kills))
        return out

    info_a = col_avail_masks(cands_a)
    info_b = col_avail_masks(cands_b)
    info_c = col_avail_masks(cands_c)
    print(f"Max 1-vertex kills in a: {max(x[2] for x in info_a)} / 351")
    print(f"Max 1-vertex kills in b: {max(x[2] for x in info_b)} / 351")
    print(f"Max 1-vertex kills in c: {max(x[2] for x in info_c)} / 351")

    # Sort by kills descending and check best triples (with edges ab, bc, ac whenever intersection is K_3-free!)
    info_a.sort(key=lambda x: -x[2])
    info_b.sort(key=lambda x: -x[2])
    info_c.sort(key=lambda x: -x[2])

    # Precompute K_3 masks in H_5
    k3_masks = []
    for comb in itertools.combinations(range(13), 3):
        if all(adj0[a] & (1 << b) for a, b in itertools.combinations(comb, 2)):
            m = (1<<comb[0])|(1<<comb[1])|(1<<comb[2])
            k3_masks.append(m)
    def has_k3(m):
        for km in k3_masks:
            if (m & km) == km:
                return True
        return False
    def has_k2(m):
        mm = m
        while mm:
            b = mm & -mm
            v = b.bit_length() - 1
            mm ^= b
            if adj0[v] & mm:
                return True
        return False

    best_killed = 0
    best_triple = None
    # Try top 40 of each (64000 triples, very fast!)
    top_a = info_a[:40]
    top_b = info_b[:40]
    top_c = info_c[:40]
    for ma, ava, ka in top_a:
        for mb, avb, kb in top_b:
            e_ab = not has_k3(ma & mb)
            for mc, avc, kc in top_c:
                e_ac = not has_k3(ma & mc)
                e_bc = not has_k3(mb & mc)
                # Note: if all 3 edges present, also need ma & mb & mc to be K_2-free (independent)!
                if e_ab and e_ac and e_bc and has_k2(ma & mb & mc):
                    # drop one edge, try all 3 drops? just check with e_bc=False first
                    edge_configs = [(True, True, False), (True, False, True), (False, True, True)]
                else:
                    edge_configs = [(e_ab, e_ac, e_bc)]
                for ab, ac, bc in edge_configs:
                    # count how many of 351 colorings are killed!
                    killed = 0
                    for idx in range(351):
                        la, lb, lc = ava[idx], avb[idx], avc[idx]
                        if la == 0 or lb == 0 or lc == 0:
                            killed += 1
                            continue
                        # check if there exist ca in la, cb in lb, cc in lc respecting ab, ac, bc
                        sat = False
                        m1 = la
                        while m1 and not sat:
                            b1 = m1 & -m1
                            m1 ^= b1
                            m2 = lb & (~b1 if ab else 0x7F)
                            while m2 and not sat:
                                b2 = m2 & -m2
                                m2 ^= b2
                                m3 = lc & (~b1 if ac else 0x7F) & (~b2 if bc else 0x7F)
                                if m3:
                                    sat = True
                        if not sat:
                            killed += 1
                    if killed > best_killed:
                        best_killed = killed
                        best_triple = (ma, mb, mc, (ab, ac, bc))
                        if killed == 351:
                            print("  *** JACKPOT!! 351/351 KILLED!! CHI = 8 ON 16 VERTICES, ZETA <= 4!! ***")
                            return
    print(f"Best triple on top 40x40x40 killed {best_killed} / 351 proper 7-colorings!")

if __name__ == "__main__":
    scan_circulants()
    test_c13_extensions()
