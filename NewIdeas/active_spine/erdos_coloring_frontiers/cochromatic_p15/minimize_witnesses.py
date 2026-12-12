#!/usr/bin/env python3
"""
Targeted adversarial hunt for ANY K_5-free graph G on n <= 21 vertices with chi(G) >= 8!
Tests:
1. Adding m = 3, 4, 5, 6, 7, 8 vertices to comp(C_13(1,5)) (13 vertices, 351 proper 7-colorings)
   using greedy set cover + clique/cycle gadgets among the new vertices!
   (Wait: FIRST checks what is the MINIMUM number of independent vertices V_X needed to kill all 351
   proper 7-colorings of comp(C_13(1,5)), via exact ILP / MILP in scipy.optimize.milp!!
   That ALSO gives the SMALLEST possible G_5^Ramsey graph with omega=4, zeta=5, chi=8!!)
2. Same for Steiner's 11-vertex H (what is the MINIMUM number of vertices V_X needed to get G_4 with
   omega=4, zeta=4, chi=7?! Gives the SMALLEST G_4 so we can verify G_4 AND mu(G_4) explicitly by SAT!!)
3. Check if C_5 + G_11 (16 vertices, omega=4, chi=7) or Paley(17) + K_1 (18 vertices, omega=4, chi=7)
   has a small K_5-free extension to chi=8!
"""
import itertools
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from pysat.solvers import Solver

def popcount(x):
    return bin(x).count("1")

def has_k4(adj, mask):
    m1 = mask
    while m1:
        b1 = m1 & -m1
        u = b1.bit_length() - 1
        m1 ^= b1
        c1 = m1 & adj[u]
        if popcount(c1) < 3:
            continue
        m2 = c1
        while m2:
            b2 = m2 & -m2
            v = b2.bit_length() - 1
            m2 ^= b2
            c2 = c1 & adj[v] & m2
            m3 = c2
            while m3:
                b3 = m3 & -m3
                w = b3.bit_length() - 1
                m3 ^= b3
                if m3 & adj[w] & c2:
                    return True
    return False

# ============================================================
# PART A: Smallest G_4 from Steiner's 11-vertex H via exact MILP!
# ============================================================
def minimize_G4():
    print("=== PART A: Finding MINIMUM-VERTEX Steiner G_4 (omega=4, zeta=4, chi=7) ===")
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

    # Enumerate ALL proper 6-colorings of H up to color permutation!
    # C1 gets {0,1,2}, C2 gets {3,4,5}, v=10 gets in {0..5}\{c(0), c(5)}
    def all_c5_3(offset):
        res = []
        for col in itertools.product(range(offset, offset + 3), repeat=5):
            if any(col[i] == col[(i + 1) % 5] for i in range(5)):
                continue
            if len(set(col)) != 3:
                continue
            res.append(col)
        return res

    # Deduplicate up to color permutation within {0,1,2} and {3,4,5}:
    # Wait: in a proper 6-coloring of H, the partition of V(H) into 6 independent sets is uniquely determined
    # by the partitions of C1 into 3 ind sets (5 ways!), C2 into 3 ind sets (5 ways!), and which of the 4
    # available color classes v=10 joins!
    # So total proper 6-colorings up to color perm = 5 * 5 * 4 = 100!!
    def canon_c5_3(offset):
        seen = set()
        res = []
        for col in all_c5_3(offset):
            mp = {}
            nxt = offset
            cc = []
            for x in col:
                if x not in mp:
                    mp[x] = nxt; nxt += 1
                cc.append(mp[x])
            cc = tuple(cc)
            if cc not in seen:
                seen.add(cc)
                res.append(cc)
        return res

    c1_list = canon_c5_3(0)
    c2_list = canon_c5_3(3)
    cols6 = []
    for c1 in c1_list:
        for c2 in c2_list:
            for cv in range(6):
                if cv != c1[0] and cv != c2[0]:
                    cols6.append(c1 + c2 + (cv,))
    print(f"Total proper 6-colorings of H (up to color perm): {len(cols6)}")

    # Find ALL maximal K_4-free subsets of H!
    # (Using maximal K_4-free subsets dominates smaller ones for killing colorings AND for intersecting ind sets!)
    k4_free = [m for m in range(1 << n) if not has_k4(adj, m)]
    k4f_set = set(k4_free)
    max_k4f = []
    for m in k4_free:
        if not any((m | (1 << v)) in k4f_set for v in range(n) if not (m & (1 << v))):
            max_k4f.append(m)
    print(f"K_4-free subsets of H: {len(k4_free)}, maximal K_4-free: {len(max_k4f)}")

    # Also check ALL ways to cover V(H) with 2 cliques + 1 independent set? Wait: we know H CANNOT be covered
    # by 2 cliques + 1 ind set! Wait: earlier I checked that on paper, let's verify!
    # Even better: what is zeta(H) and can H be covered by 2 cliques + 1 ind set?
    # If H CANNOT be covered by 2 cliques + 1 ind set (and cannot by 1 clique + 2 ind sets, nor 3 ind sets),
    # WAIT A SECOND!!
    # IF H HAS NO 3-COCHROMATIC COVER WITH ANY INDEPENDENT SET (ONLY 3 CLIQUES!),
    # THEN FOR ANY NONEMPTY INDEPENDENT SET I ADDED TO H (EVEN SIZE 1? No, size >= 1 where every vertex
    # is adj to something? Wait: if I has size >= 2 and every vertex in V(H) has a neighbor in I,
    # OR simply: in 3 homogeneous sets covering G_4 = H u I, if |G_4| > 12, at least 1 set MUST be independent!
    # That independent set A_1 can contain AT MOST 3 vertices of H! If we cover H with 2 cliques + A_1,
    # wait: H CANNOT be covered by 2 cliques + 1 ind set AT ALL!
    # Let's check if H has ANY (2 cliques, 1 ind) cover!
    clq4 = []
    for r in range(1, 5):
        for comb in itertools.combinations(range(n), r):
            if all((adj[a] >> b) & 1 for a, b in itertools.combinations(comb, 2)):
                m = 0
                for v in comb: m |= (1 << v)
                clq4.append(m)
    ind_sets = []
    for r in range(0, 4):
        for comb in itertools.combinations(range(n), r):
            if all(not ((adj[a] >> b) & 1) for a, b in itertools.combinations(comb, 2)):
                m = 0
                for v in comb: m |= (1 << v)
                ind_sets.append(m)
    full11 = (1 << 11) - 1
    has_2c1i = False
    for c1 in clq4:
        for c2 in clq4:
            if (c1 & c2) != 0: continue
            rem = full11 ^ c1 ^ c2
            if rem in ind_sets:
                has_2c1i = True
                print("  H HAS 2c+1i cover:", [i for i in range(11) if c1&(1<<i)], [i for i in range(11) if c2&(1<<i)], [i for i in range(11) if rem&(1<<i)])
                break
        if has_2c1i: break
    print(f"Does H admit a (2 cliques + 1 ind set) cover? {has_2c1i}")
    # Wait: if H HAS a (2c+1i) cover with independent set S, we just need our chosen I_1 to have a vertex
    # adjacent to SOME vertex of S for every such S! Let's collect all such S!
    bad_ind_S = set()
    for c1 in clq4:
        for c2 in clq4:
            if (c1 & c2) != 0: continue
            rem = full11 ^ c1 ^ c2
            if rem in ind_sets:
                bad_ind_S.add(rem)
    print(f"Number of bad independent sets S in H (complement of 2 cliques): {len(bad_ind_S)}")

    # Build MILP: choose minimum number of masks from max_k4f to hit ALL 100 colorings!
    # (Each mask kills coloring col iff col(mask) == {0,1,2,3,4,5}!)
    M = len(max_k4f)
    A_rows = []
    for col in cols6:
        row = np.zeros(M, dtype=float)
        for j, m in enumerate(max_k4f):
            cm = 0
            mm = m
            while mm:
                b = mm & -mm
                v = b.bit_length() - 1
                mm ^= b
                cm |= (1 << col[v])
            if cm == 0x3F:
                row[j] = 1.0
        A_rows.append(row)
    # Also ensure every bad_ind_S (if any) is intersected by at least 2 chosen masks (so cliques can't cover!)
    # Actually if a chosen mask X intersects S, then S u {v_X} is NOT independent!
    # Wait: what if v_X is put into one of the 2 cliques? Since |H| = 11 and |I| >= 2, wait:
    # if 2 cliques cover 8 vertices of H, they are ALREADY size 4, so they CANNOT take v_X!
    # So hitting every bad_ind_S (if any) just needs 1 chosen mask intersecting S!
    for S in bad_ind_S:
        row = np.array([1.0 if (m & S) else 0.0 for m in max_k4f], dtype=float)
        A_rows.append(row)
    A = np.array(A_rows)
    c = np.ones(M, dtype=float)
    res = milp(c=c, integrality=np.ones(M), bounds=Bounds(0, 1),
               constraints=LinearConstraint(A, lb=1.0, ub=np.inf))
    chosen = [max_k4f[j] for j in range(M) if res.x[j] > 0.5]
    print(f"MINIMUM |I_1| for Steiner G_4 = {len(chosen)} vertices -> TOTAL |V(G_4)| = {11 + len(chosen)}!!")
    for idx, m in enumerate(chosen):
        print(f"  new v_{11+idx}: N = {[i for i in range(11) if m & (1<<i)]}")

# ============================================================
# PART B: Smallest G_5^Ramsey from comp(C_13(1,5)) via exact MILP!
# ============================================================
def minimize_G5_ramsey():
    print("\n=== PART B: Finding MINIMUM-VERTEX G_5^Ramsey from comp(C_13(1,5)) (omega=4, zeta=5, chi=8) ===")
    n = 13
    adj = [0] * n
    for i in range(n):
        for j in range(n):
            if i != j and ((j - i) % n) not in (1, 5, 8, 12):
                adj[i] |= (1 << j)
    full13 = (1 << 13) - 1
    # All 351 proper 7-colorings
    all_cols = []
    for s in range(13):
        def find_m(used, cur):
            if used == full13:
                col = [0] * 13
                col[s] = 0
                for idx, (u, v) in enumerate(cur):
                    col[u] = idx + 1; col[v] = idx + 1
                all_cols.append(col)
                return
            rem = full13 ^ used
            v = (rem & -rem).bit_length() - 1
            for u in range(v + 1, 13):
                if (rem & (1 << u)) and not (adj[v] & (1 << u)):
                    cur.append((v, u))
                    find_m(used | (1 << v) | (1 << u), cur)
                    cur.pop()
        find_m(1 << s, [])
    print(f"Total proper 7-colorings of comp(C_13(1,5)): {len(all_cols)}")

    # Find ALL maximal K_4-free subsets of comp(C_13(1,5))!
    # Since n=13, 2^13 = 8192 is tiny!
    k4_free = [m for m in range(1 << n) if not has_k4(adj, m)]
    k4f_set = set(k4_free)
    max_k4f = [m for m in k4_free if not any((m | (1 << v)) in k4f_set for v in range(n) if not (m & (1 << v)))]
    print(f"K_4-free subsets: {len(k4_free)}, maximal K_4-free: {len(max_k4f)}")

    # Filter to maximal K_4-free subsets that kill at least 1 coloring (must have size >= 7)
    useful = []
    A_cols = []
    for m in max_k4f:
        if popcount(m) < 7:
            continue
        kills = []
        for idx, col in enumerate(all_cols):
            cm = 0
            mm = m
            while mm:
                b = mm & -mm
                v = b.bit_length() - 1
                mm ^= b
                cm |= (1 << col[v])
            if cm == 0x7F:
                kills.append(idx)
        if kills:
            useful.append(m)
            A_cols.append(kills)
    print(f"Maximal K_4-free subsets killing >= 1 coloring: {len(useful)} (max kills = {max(len(k) for k in A_cols)})")

    M = len(useful)
    A = np.zeros((len(all_cols), M), dtype=float)
    for j, kills in enumerate(A_cols):
        for i in kills:
            A[i, j] = 1.0
    c = np.ones(M, dtype=float)
    res = milp(c=c, integrality=np.ones(M), bounds=Bounds(0, 1),
               constraints=LinearConstraint(A, lb=1.0, ub=np.inf))
    chosen = [useful[j] for j in range(M) if res.x[j] > 0.5]
    print(f"MINIMUM |I| for G_5^Ramsey (independent added vertices) = {len(chosen)} -> TOTAL |V| = {13 + len(chosen)}!!")
    for idx, m in enumerate(chosen[:10]):
        print(f"  v_{13+idx}: N = {[i for i in range(13) if m & (1<<i)]}")

if __name__ == "__main__":
    minimize_G4()
    minimize_G5_ramsey()
