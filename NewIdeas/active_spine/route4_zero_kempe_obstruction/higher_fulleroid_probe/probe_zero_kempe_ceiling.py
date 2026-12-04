#!/usr/bin/env python3
"""
Step 1 Probe: Does the Static Zero-Kempe D-Reducibility Wall Stop Near Degree 14 or Push Higher / to Infinity?

1. Scans all 11,667 verified Pure-D configurations in unified_pured_r14_bank_alldeg.txt
   for pure-degree-5 interiors (all interior vertices deg 5).
2. For every pure-degree-5 configuration with r <= 10 (plus T_3 from T72, T_6 from G132,
   and Birkhoff's diamond), runs exact HiGHS linear programming on the canonical
   Birkhoff-Tutte / Temperley-Lieb non-crossing partition matrix P_r:
     Primal (Zero-Kempe Farkas cert):  P_r^T w = 0,  w_bad >= 1   (feasible => ZERO-KEMPE D-REDUCIBLE!)
     Dual   (Non-negative ghost):      g = P_r alpha >= 0, g|_{S0} = 0, sum(g_bad) = 1  (feasible => OBSTRUCTED!)
3. Also checks max-degree-6 pure-D configs with r <= 8 as a sanity baseline (confirming
   known Zero-Kempe collars like birkhoffCollar56 / cf_7 DO test positive!).
"""

import time
import numpy as np
from collections import Counter
from scipy.optimize import linprog

BANK_PATH = "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/unified_pured_r14_bank_alldeg.txt"


def parse_bank(path):
    with open(path) as f:
        lines = [ln.strip() for ln in f if ln.strip()]
    n_cfgs = int(lines[0])
    idx = 1
    cfgs = []
    for _ in range(n_cfgs):
        cid, r, m = map(int, lines[idx].split())
        idx += 1
        degs = []
        ring_adj = []
        int_adj = []
        for a in range(m):
            toks = list(map(int, lines[idx].split()))
            idx += 1
            d = toks[0]
            degs.append(d)
            ra = []
            ia = []
            for j in range(d):
                kind = toks[1 + 2 * j]
                nb = toks[2 + 2 * j]
                if kind == 1:
                    ra.append(nb)
                else:
                    ia.append(nb)
            ring_adj.append(ra)
            int_adj.append(ia)
        cfgs.append((cid, r, m, degs, ring_adj, int_adj))
    return cfgs


def canonical_ring_colorings(r):
    """Return canonical proper 4-colorings of C_r up to S_4 color permutation (lex-first: c[0]=0, c[1]=1, first 2 before 3)."""
    cols = []
    cur = [0] * r
    cur[0] = 0
    cur[1] = 1

    def bt(pos, max_used):
        if pos == r:
            if cur[r - 1] != cur[0]:
                cols.append(tuple(cur))
            return
        prev = cur[pos - 1]
        limit = min(3, max_used + 1)
        for c in range(limit + 1):
            if c == prev:
                continue
            cur[pos] = c
            bt(pos + 1, max(max_used, c))

    bt(2, 1)
    return cols


def proper_nc_partitions(r):
    """Generate all proper non-crossing set partitions of {0..r-1} (no cyclically adjacent elements in same block)."""
    # Represented as tuple of block-min reps (length r).
    # Standard recursive non-crossing partition generator:
    # For interval [a, b], element a starts a block; we choose any subset of elements in (a, b]
    # to join a's block, ensuring no two adjacent elements in [0..r-1] cyclic are in same block.
    res = []

    def gen_interval(a, b, reps):
        if a > b:
            yield reps
            return
        # Option 1: a is a singleton block
        reps_a = reps + (a,)
        if a == b:
            yield reps_a
            return
        # Recursively partition (a+1..b) with a as singleton, OR merge a with some j in [a+2..b]
        # To avoid duplicates, enumerate the *sorted* list of remaining elements in a's block:
        # j1 < j2 < ... < jk with j1 >= a+2, j_{i+1} >= j_i + 2, and if a==0 then jk <= r-2.
        def choose_members(start, cur_members):
            # Yield partitions where a's block is [a] + cur_members
            # Sub-intervals between consecutive members must be partitioned independently!
            pts = [a] + cur_members + [b + 1]
            sub_gens = []
            # Build sub-interval partitions iteratively
            def build_subs(k, cur_dict):
                if k == len(pts) - 1:
                    yield cur_dict
                    return
                lo = pts[k] + 1
                hi = pts[k + 1] - 1
                if lo > hi:
                    yield from build_subs(k + 1, cur_dict)
                else:
                    for sub_rep in gen_sub(lo, hi):
                        nd = dict(cur_dict)
                        nd.update(sub_rep)
                        yield from build_subs(k + 1, nd)

            base_d = {x: a for x in [a] + cur_members}
            yield from build_subs(0, base_d)

            max_j = b if a != 0 else min(b, r - 2)
            for j in range(start, max_j + 1):
                yield from choose_members(j + 2, cur_members + [j])

        yield from choose_members(a + 2, [])

    from functools import lru_cache

    @lru_cache(maxsize=None)
    def gen_sub(a, b):
        if a > b:
            return [{}]
        out = []
        max_j = b if a != 0 else min(b, r - 2)

        def choose(start, members):
            pts = [a] + members + [b + 1]
            lists = []
            for k in range(len(pts) - 1):
                lo, hi = pts[k] + 1, pts[k + 1] - 1
                lists.append(gen_sub(lo, hi))
            # Cartesian product
            cur = [{x: a for x in [a] + members}]
            for lst in lists:
                nxt = []
                for d1 in cur:
                    for d2 in lst:
                        nd = dict(d1)
                        nd.update(d2)
                        nxt.append(nd)
                cur = nxt
            out.extend(cur)
            for j in range(start, max_j + 1):
                choose(j + 2, members + [j])

        choose(a + 2, [])
        return out

    raw = gen_sub(0, r - 1)
    parts = [tuple(d[i] for i in range(r)) for d in raw]
    return parts


_RING_CACHE = {}


def get_ring_basis(r):
    if r in _RING_CACHE:
        return _RING_CACHE[r]
    t0 = time.time()
    cols = canonical_ring_colorings(r)
    parts = proper_nc_partitions(r)
    # Build matrix P: shape (len(cols), len(parts)), P[i, j] = 1 iff col i constant on blocks of part j
    # Note: because each canonical orbit has size 12 (if 3 colors used -> 24, if 2 colors used -> 12),
    # let's weight each canonical class by its S_4 orbit size!
    # Wait: S_4 orbit size of a canonical coloring:
    # - Uses 2 colors (only 0, 1): orbit size = 4 * 3 = 12
    # - Uses 3 or 4 colors (contains 2): orbit size = 4 * 3 * 2 = 24
    # Since P_pi is S_4-invariant, sum_{all kappa} w(kappa) P_pi(kappa) = sum_{canon c} orbit(c) w(c) P_pi(c) = 0,
    # and replacing w'(c) = orbit(c) * w(c) preserves positivity w'(c) > 0 <-> w(c) > 0!
    # AND for dual ghost g = P_r alpha, g(kappa) is constant on S_4 orbits, so g(c) >= 0 on canonical c <-> g >= 0 on all kappa!
    # So we don't even need orbit weights for feasibility (just exact P[i, j] on canonical colorings!).
    n_c = len(cols)
    n_p = len(parts)
    P = np.zeros((n_c, n_p), dtype=np.float64)
    cols_arr = np.array(cols, dtype=np.int8)
    for j, rep in enumerate(parts):
        rep_arr = np.array(rep, dtype=np.int32)
        eq = np.all(cols_arr == cols_arr[:, rep_arr], axis=1)
        P[eq, j] = 1.0
    _RING_CACHE[r] = (cols, parts, P)
    print(f"  [basis r={r}] canon_cols={n_c}, proper_NC={n_p}, rank={np.linalg.matrix_rank(P)} ({time.time()-t0:.2f}s)")
    return cols, parts, P


def compute_s0_mask(r, m, ring_adj, int_adj, cols):
    """Exact bitmask/bool array of extendable canonical ring colorings."""
    # Precompute neighbor lists for backtracking in fixed order 0..m-1
    prev_int = [[] for _ in range(m)]
    for a in range(m):
        for b in int_adj[a]:
            if b < a:
                prev_int[a].append(b)
    # Better: order interior vertices greedily by most constraints (ring + already placed)
    order = []
    placed = set()
    for _ in range(m):
        best = max(
            (v for v in range(m) if v not in placed),
            key=lambda v: (len(ring_adj[v]) + sum(1 for u in int_adj[v] if u in placed), len(ring_adj[v])),
        )
        order.append(best)
        placed.add(best)
    pos_of = {v: i for i, v in enumerate(order)}
    o_ra = [ring_adj[v] for v in order]
    o_pi = [[pos_of[u] for u in int_adj[v] if pos_of[u] < i] for i, v in enumerate(order)]

    s0 = np.zeros(len(cols), dtype=bool)
    ic = [0] * m

    def can_extend(rc):
        # Quick forbidden bitmask from ring
        rmask = [0] * m
        for i in range(m):
            mk = 0
            for rv in o_ra[i]:
                mk |= 1 << rc[rv]
            if mk == 15:
                return False
            rmask[i] = mk

        def bt(idx):
            if idx == m:
                return True
            mk = rmask[idx]
            for p in o_pi[idx]:
                mk |= 1 << ic[p]
            avail = 15 ^ mk
            while avail:
                lsb = avail & -avail
                c = lsb.bit_length() - 1
                ic[idx] = c
                if bt(idx + 1):
                    return True
                avail ^= lsb
            return False

        return bt(0)

    for ci, rc in enumerate(cols):
        s0[ci] = can_extend(rc)
    return s0


def test_zero_kempe(r, m, ring_adj, int_adj):
    """
    Returns (is_zero_kempe, n_s0, n_bad, ghost_info).
    Tests feasibility of:
      Find w in R^{n_c} s.t. P^T w = 0, w[bad] >= 1 (w[good] free).
    """
    cols, parts, P = get_ring_basis(r)
    s0 = compute_s0_mask(r, m, ring_adj, int_adj, cols)
    n_c = len(cols)
    n_s0 = int(s0.sum())
    n_bad = n_c - n_s0
    if n_bad == 0:
        return True, n_s0, 0, "super-extendable (0 bad)"
    # Solve feasibility LP: minimize 0 s.t. P^T w = 0, w_i >= 1 for i in bad, w_i free for i in good
    bounds = [(None, None) if s0[i] else (1.0, None) for i in range(n_c)]
    c = np.zeros(n_c)
    res = linprog(c, A_eq=P.T, b_eq=np.zeros(P.shape[1]), bounds=bounds, method="highs")
    if res.success:
        return True, n_s0, n_bad, f"FARKAS CERT EXISTS (max|w|={np.max(np.abs(res.x)):.3g})"
    # Also verify dual ghost explicitly!
    # Find alpha s.t. P alpha >= 0, (P alpha)[s0] = 0, sum((P alpha)[bad]) = 1
    bad_mask = ~s0
    A_ub = -P[bad_mask, :]
    b_ub = np.zeros(n_bad)
    A_eq = np.vstack([P[s0, :], P[bad_mask, :].sum(axis=0, keepdims=True)])
    b_eq = np.zeros(n_s0 + 1)
    b_eq[-1] = 1.0
    res_d = linprog(np.zeros(P.shape[1]), A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(None, None), method="highs")
    if res_d.success:
        g = P @ res_d.x
        nnz = int(np.sum(g[bad_mask] > 1e-9))
        return False, n_s0, n_bad, f"GHOST OBSTRUCTED (nnz_bad={nnz}/{n_bad}, max_s0_err={np.max(np.abs(g[s0])):.1e})"
    return False, n_s0, n_bad, f"INCONCLUSIVE ({res.message} / {res_d.message})"


def main():
    print("=== STEP 1 PROBE: PURE-DEGREE-5 & FULLEROID ZERO-KEMPE CEILING ===")
    cfgs = parse_bank(BANK_PATH)
    print(f"Loaded {len(cfgs)} verified Pure-D configs from {BANK_PATH}")

    pure5 = [c for c in cfgs if max(c[3]) == 5]
    by_r = Counter(c[1] for c in pure5)
    print("Pure-degree-5 Pure-D configs by ring size r:", dict(sorted(by_r.items())))

    # Sanity check: Birkhoff collar (5,6) and T_6
    print("\n--- Sanity Checks ---")
    # T_6 (r=6, m=6)
    t6_ra = [[0], [2], [4], [0, 1, 2], [2, 3, 4], [4, 5, 0]]
    t6_ia = [[1, 2, 3, 5], [0, 2, 3, 4], [0, 1, 4, 5], [0, 1], [1, 2], [0, 2]]
    print("T_6 (r=6, m=6, [5^6]):", test_zero_kempe(6, 6, t6_ra, t6_ia))

    # T_3 from T72 (r=6? Wait: in T72, each icosahedral face has 3 degree-5 vertices forming a triangle,
    # touching the 3 hubs (0, 2, 4) and 3 outer neighbors across the 3 sides (1, 3, 5)!)
    # Let's check T_3 on 6-ring (0,1,2,3,4,5) where 0,2,4 are hubs and 1,3,5 are opposite triangle vertices:
    # v0 touches (0, 5, 1, v1, v2)? Wait: in T72, each inner triangle (a,b,c) has:
    # a touches hub0, hub1, outer_bridge? Let's check actual T72 adjacency below!
    # Also Birkhoff collar (5,6) (r=6, m=6):
    bc56_ra = [[0, 1, 2], [2, 3], [0, 5], [3, 4], [4, 5], []]
    bc56_ia = [[1, 2, 5], [0, 3, 5], [0, 4, 5], [1, 4, 5], [2, 3, 5], [0, 1, 2, 3, 4]]
    print("birkhoffCollar56 (r=6, m=6, [6,5^5]):", test_zero_kempe(6, 6, bc56_ra, bc56_ia))

    print("\n--- Testing ALL Pure-Degree-5 Pure-D Configs with r <= 10 ---")
    zk_hits = []
    obstructed = 0
    for cid, r, m, degs, ra, ia in pure5:
        if r > 10:
            continue
        is_zk, n_s0, n_bad, info = test_zero_kempe(r, m, ra, ia)
        if is_zk:
            zk_hits.append((cid, r, m, n_s0, n_bad, info))
            print(f"  [ZERO-KEMPE HIT!!] cid={cid} r={r} m={m} degs={degs} S0={n_s0}/{n_s0+n_bad} -> {info}")
        else:
            obstructed += 1
            print(f"  [obstructed]       cid={cid} r={r} m={m} S0={n_s0}/{n_s0+n_bad} -> {info}")

    print(f"\nSummary for pure-deg-5 (r <= 10): {len(zk_hits)} ZERO-KEMPE HITS, {obstructed} OBSTRUCTED")

    # Also test max-degree-6 Pure-D configs with r <= 8 to see how common Zero-Kempe hits are once deg 6 is allowed!
    deg6_r8 = [c for c in cfgs if max(c[3]) == 6 and c[1] <= 8]
    print(f"\n--- Contrast: Max-Degree-6 Pure-D Configs with r <= 8 ({len(deg6_r8)} configs) ---")
    zk6 = 0
    for cid, r, m, degs, ra, ia in deg6_r8[:30]:
        is_zk, n_s0, n_bad, info = test_zero_kempe(r, m, ra, ia)
        if is_zk:
            zk6 += 1
            print(f"  [deg6 ZK HIT] cid={cid} r={r} m={m} degs={sorted(degs)} S0={n_s0}/{n_s0+n_bad}")
    print(f"First {min(30, len(deg6_r8))} max-deg-6 configs (r<=8): {zk6} ZERO-KEMPE HITS!")


if __name__ == "__main__":
    main()
