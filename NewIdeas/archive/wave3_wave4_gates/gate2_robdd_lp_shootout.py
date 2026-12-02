#!/usr/bin/env python3
"""
Wave 2 & Wave 3 Standalone Gate:
  1. Cyclic ROBDD node compression of S_0(K) vs 3^(r-1) across r = 6..11 (directly from DischargingData633.lean).
  2. Exact l1-sparse 2-cone Farkas LP support size on r = 6..8 D-reducible configs.
  3. Wave 3 Type-I LP-phantom falsification on cf_3 (r=8) and cf_25 (r=9) C-reducible configs.
"""
import os, pathlib, re, sys, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

REPO = pathlib.Path(os.environ.get("REPO_ROOT", str(pathlib.Path(__file__).resolve().parents[2])))
sys.path.insert(0, str(REPO / "referee_kit"))
import generate_from_first_principles as gfp


def load_configs():
    _, cfgs = gfp.parse_schemas_and_configs(
        str(REPO / "FourColor/Discharging/DischargingData633.lean")
    )
    ftxt = (REPO / "FourColor/Tangles/FastTangleData633.lean").read_text(encoding="utf-8")
    c_ids = set(int(x) for x in re.findall(r"def eqR_(\d+)\b", ftxt))
    if not c_ids:
        m_cs = re.search(r"def cSpecs384[^=]*:=\s*\[(.*?)\n\]", ftxt, re.S)
        c_ids = set(int(x) for x in re.findall(r"^\s*\((\d+),", m_cs.group(1), re.M))
    out = {}
    for cid, r, m_int, degs, rot in cfgs:
        ra = [sorted({v for is_r, v in row if is_r}) for row in rot]
        ia = [sorted({v for is_r, v in row if not is_r}) for row in rot]
        out[cid] = dict(id=cid, r=r, m=m_int, ringAdj=ra, intAdj=ia, is_C=(cid in c_ids))
    return out


def gen_proper_ring_colorings(r):
    cols = []
    cur = [0] * r

    def rec(i):
        if i == r:
            if cur[r - 1] != 0:
                cols.append(tuple(cur))
            return
        prev = cur[i - 1]
        for c in range(4):
            if c != prev:
                cur[i] = c
                rec(i + 1)

    rec(1)
    return cols


def compute_S0(cf, cols):
    m = cf["m"]
    ra, ia = cf["ringAdj"], cf["intAdj"]
    order = sorted(range(m), key=lambda u: -(len(ra[u]) * 10 + len(ia[u])))
    pos = {u: idx for idx, u in enumerate(order)}
    prev_int = [[v for v in ia[u] if pos[v] < pos[u]] for u in order]
    r_nbrs = [ra[u] for u in order]
    S0 = np.zeros(len(cols), dtype=bool)
    assign = [0] * m
    for idx, col in enumerate(cols):

        def bt(step):
            if step == m:
                return True
            u = order[step]
            forb = 0
            for rv in r_nbrs[step]:
                forb |= 1 << col[rv]
            for pv in prev_int[step]:
                forb |= 1 << assign[pv]
            avail = 15 ^ forb
            if not avail:
                return False
            for c in range(4):
                if avail & (1 << c):
                    assign[u] = c
                    if bt(step + 1):
                        return True
            return False

        S0[idx] = bt(0)
    return S0


def robdd_size_cyclic(dense_bits, r):
    """Exact reduced ordered ternary decision diagram node count along cyclic edge-diff order."""
    n_vars = r - 1
    layer = [1 if b else 0 for b in dense_bits]
    total_nodes = 2  # terminals 0 and 1
    for _ in range(n_vars):
        uniq = {}
        nxt = []
        for i in range(0, len(layer), 3):
            a, b, c = layer[i], layer[i + 1], layer[i + 2]
            if a == b == c:
                nxt.append(a)
            else:
                key = (a, b, c)
                nid = uniq.get(key)
                if nid is None:
                    nid = total_nodes
                    total_nodes += 1
                    uniq[key] = nid
                nxt.append(nid)
        layer = nxt
    return total_nodes


def gen_nc_matchings(n):
    if n == 0:
        return [[]]
    res = []
    for k in range(1, n, 2):
        for left in gen_nc_matchings(k - 1):
            for right in gen_nc_matchings(n - 1 - k):
                res.append(
                    [(0, k)]
                    + [(a + 1, b + 1) for a, b in left]
                    + [(a + k + 1, b + k + 1) for a, b in right]
                )
    return res


def build_catalan_cubes(r, cols, col_to_idx, theta):
    pair_of = [0 if (x == 0 or x == theta) else 1 for x in range(4)]
    by_pat = {}
    for idx, c in enumerate(cols):
        pat = tuple(pair_of[x] for x in c)
        by_pat.setdefault(pat, []).append(idx)
    cubes = []
    seen = set()
    nc_cache = {}
    for pat, idxs in by_pat.items():
        # Find alternating arcs
        arcs = []
        i = 0
        while i < r:
            j = i + 1
            while j < r and pat[j] == pat[i]:
                j += 1
            arcs.append(list(range(i, j)))
            i = j
        if len(arcs) > 1 and pat[0] == pat[-1]:
            arcs[0] = arcs[-1] + arcs[0]
            arcs.pop()
        if len(arcs) == 1:
            # Entire ring is 2-colored in {0, theta}: single Kempe component anchored at vertex 0 -> singleton cube!
            for idx in idxs:
                key = (idx,)
                if key not in seen:
                    seen.add(key)
                    cubes.append(key)
            continue
        if len(arcs) % 2 == 1:
            continue
        k2 = len(arcs)
        if k2 not in nc_cache:
            nc_cache[k2] = gen_nc_matchings(k2)
        for M in nc_cache[k2]:
            # Build connected components of arcs via non-crossing dual:
            # Simpler exact construction: each non-crossing matching of the k2 transition points
            # partitions same-pair arcs into components!
            # Wait: pairs of transition points divide the disk into regions; arcs in same region share flip bit!
            # Use union-find over k2/2 + 1 regions bounded by matching chords of the k2 transitions:
            # Transition t lies between arc t and arc (t+1)%k2.
            # Two arcs belong to same component iff they are not separated by any chord in M.
            # Equivalently, walk dual of M: start each chord (a,b), connect arc a with arc (b+1)%k2?
            # Actually standard dual of non-crossing matching on transitions 0..k2-1:
            # Every transition t is matched to M[t]; going CW from arc t hits transition t,
            # crosses to transition M[t] on the SAME side of the chord, landing on arc (M[t]+1)%k2!
            opp = [0] * k2
            for a, b in M:
                opp[a] = b
                opp[b] = a
            comp_id = [-1] * k2
            cid_cur = 0
            for a in range(k2):
                if comp_id[a] != -1:
                    continue
                cur = a
                while comp_id[cur] == -1:
                    comp_id[cur] = cid_cur
                    cur = (opp[cur] + 1) % k2
                cid_cur += 1
            # Group ring vertices by comp_id (excluding component of arc 0 which contains vertex 0!)
            c0 = comp_id[0]
            free_comps = []
            for cc in range(cid_cur):
                if cc == c0:
                    continue
                vs = [v for ai in range(k2) if comp_id[ai] == cc for v in arcs[ai]]
                free_comps.append(vs)
            n_free = len(free_comps)
            # Generate cube for each base coloring in idxs
            for idx in idxs:
                base = cols[idx]
                cube = []
                for mask in range(1 << n_free):
                    c_new = list(base)
                    for fi in range(n_free):
                        if mask & (1 << fi):
                            for v in free_comps[fi]:
                                c_new[v] ^= theta
                    cube.append(col_to_idx[tuple(c_new)])
                key = tuple(sorted(set(cube)))
                if key not in seen:
                    seen.add(key)
                    cubes.append(key)
    return cubes


def solve_2cone_lp(n_cols, S0, c1, c2):
    """Exact 2-cone Farkas feasibility + l1-minimum support weight test (HiGHS):
    w1 + w2 <= -1 on ~S0, w1 >= 0 & w2 >= 0 on S0? Wait:
    Farkas dual of (X in Cone(K1) cap Cone(K2), X|_{S0}=0, X != 0):
      find w1, w2 in R^N s.t.
        w1^T q >= 0 for all q in K1,
        w2^T q >= 0 for all q in K2,
        w1[i] + w2[i] <= -1 for all i not in S0  (and unconstrained on S0).
    """
    bad = [i for i in range(n_cols) if not S0[i]]
    # Variables: w1_pos (N), w1_neg (N), w2_pos (N), w2_neg (N) >= 0, minimize sum (l1 norm)
    N = n_cols
    c_obj = np.ones(4 * N)
    rows, cols_idx, vals, rhs = [], [], [], []
    r_i = 0
    # -w1^T q <= 0  =>  (-w1_pos + w1_neg)^T q <= 0
    for q in c1:
        for v in q:
            rows.extend([r_i, r_i])
            cols_idx.extend([v, N + v])
            vals.extend([-1.0, 1.0])
        rhs.append(0.0)
        r_i += 1
    # -w2^T q <= 0
    for q in c2:
        for v in q:
            rows.extend([r_i, r_i])
            cols_idx.extend([2 * N + v, 3 * N + v])
            vals.extend([-1.0, 1.0])
        rhs.append(0.0)
        r_i += 1
    # (w1_pos - w1_neg) + (w2_pos - w2_neg) <= -1 on bad
    for v in bad:
        rows.extend([r_i] * 4)
        cols_idx.extend([v, N + v, 2 * N + v, 3 * N + v])
        vals.extend([1.0, -1.0, 1.0, -1.0])
        rhs.append(-1.0)
        r_i += 1
    A = csc_matrix((vals, (rows, cols_idx)), shape=(r_i, 4 * N))
    res = linprog(c_obj, A_ub=A, b_ub=np.array(rhs), bounds=(0, None), method="highs")
    if not res.success:
        return False, 0, 0.0
    x = res.x
    w1 = x[:N] - x[N : 2 * N]
    w2 = x[2 * N : 3 * N] - x[3 * N :]
    nnz = int(np.sum(np.abs(w1) > 1e-6) + np.sum(np.abs(w2) > 1e-6))
    linf = float(max(np.max(np.abs(w1)), np.max(np.abs(w2))))
    return True, nnz, linf


def main():
    confs = load_configs()
    by_r = {}
    for cid, cf in confs.items():
        by_r.setdefault(cf["r"], []).append(cid)

    print("=== WAVE 2: CYCLIC ROBDD COMPRESSION OF S_0(K) ACROSS r = 6..11 ===")
    print(f"{'r':>2s} | {'cfg':>6s} | {'3^(r-1)':>7s} | {'|Col|':>6s} | {'BDD_cyc':>7s} | {'Ratio':>7s}")
    print("-" * 50)
    for r in [6, 7, 8, 9, 10, 11]:
        cols = gen_proper_ring_colorings(r)
        diff_idx = np.array(
            [sum(((c[i] ^ c[i + 1]) - 1) * (3 ** (r - 2 - i)) for i in range(r - 1)) for c in cols],
            dtype=np.int64,
        )
        d_ids = [cid for cid in sorted(by_r[r]) if not confs[cid]["is_C"]][:2]
        for cid in d_ids:
            S0 = compute_S0(confs[cid], cols)
            dense = np.zeros(3 ** (r - 1), dtype=bool)
            dense[diff_idx] = S0
            nbdd = robdd_size_cyclic(dense, r)
            print(
                f"{r:2d} | cf_{cid:<3d} | {3**(r-1):7d} | {len(cols):6d} | {nbdd:7d} | {(3**(r-1))/nbdd:6.1f}x"
            )

    print("\n=== WAVE 2/3: l1-SPARSE 2-CONE FARKAS LP & TYPE-I PHANTOM CHECK (r = 6..9) ===")
    for r, test_ids in [(6, [0]), (7, [1]), (8, [2, 3]), (9, [25])]:
        cols = gen_proper_ring_colorings(r)
        col_to_idx = {c: i for i, c in enumerate(cols)}
        c1 = build_catalan_cubes(r, cols, col_to_idx, 1)
        c2 = build_catalan_cubes(r, cols, col_to_idx, 2)
        for cid in test_ids:
            t0 = time.time()
            S0 = compute_S0(confs[cid], cols)
            ok, nnz, linf = solve_2cone_lp(len(cols), S0, c1, c2)
            kind = "C-cfg" if confs[cid]["is_C"] else "D-cfg"
            print(
                f"  r={r} cf_{cid:<2d} ({kind}): LP_2cone={ok}, nnz={nnz}/{2*len(cols)} "
                f"({100.0*nnz/(2*len(cols)):.1f}%), ||w||_inf={linf:.2f} [{time.time()-t0:.2f}s]"
            )


if __name__ == "__main__":
    main()
