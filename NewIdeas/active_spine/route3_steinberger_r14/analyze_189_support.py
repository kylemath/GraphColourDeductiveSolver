#!/usr/bin/env python3
"""
Step 1: Deep analysis of the 189-tile Farkas dual support in lp_567_pij_verified.json.
Checks:
1. Rational approximations of weights and nullspace / sub-supports of the 189-tile edge balance system.
2. Oriented 8-vertex butterfly compatibility graph (expanding dihedral tiles to oriented tiles).
3. Exact triangle (u, v, x) 3-way closure compatibility (including deg=5 adjacency forcing s_i -- s_{i+1}!).
4. Exact 1-ring compatibility around every tile: can every edge of every tile be matched by an oriented tile
   in the 189-support AND can every triangle incident to every tile be consistently closed by 3 tiles
   in the 189-support (iterated arc consistency)?
"""
import json
from collections import defaultdict, Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

LP_JSON = "/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/dissipation/race_to_corners/team_south/west_crossover/lp_567_pij_verified.json"
SURV_TXT = "/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/dissipation/race_to_corners/team_south/west_crossover/surviving_567_2balls.txt"


def edge_tuple(d, w, s, i):
    """Directed 8-vertex butterfly along u -> v = w[i] in CCW orientation around u.
    Order: (d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL)
    where w_R = w[i-1], w_L = w[i+1], s_R = s[i-1], s_L = s[i], w_RR = w[i-2], w_LL = w[i+2].
    """
    return (
        d,
        w[i],
        w[(i - 1) % d],
        w[(i + 1) % d],
        s[(i - 1) % d],
        s[i],
        w[(i - 2) % d],
        w[(i + 2) % d],
    )


def rev_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_v, d_u, w_L, w_R, w_LL, w_RR, s_L, s_R)


def mirror_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_u, d_v, w_L, w_R, s_L, s_R, w_LL, w_RR)


def mirror_ws(w, s):
    """Reverse orientation of a 2-ball (w, s).
    In CCW order: w[0], w[1], ..., w[d-1], with s[i] between w[i] and w[i+1].
    Reflected: w'[k] = w[-k % d], and between w'[k]=w[-k] and w'[k+1]=w[-k-1] is s[-k-1].
    """
    d = len(w)
    w2 = tuple(w[(-k) % d] for k in range(d))
    s2 = tuple(s[(-k - 1) % d] for k in range(d))
    return w2, s2


def canon_rot_ws(w, s):
    """Canonical up to cyclic rotations ONLY (oriented equivalence)."""
    d = len(w)
    best = None
    for r in range(d):
        cand = (tuple(w[(i + r) % d] for i in range(d)), tuple(s[(i + r) % d] for i in range(d)))
        if best is None or cand < best:
            best = cand
    return best


def canon_dih_ws(w, s):
    """Canonical up to dihedral group."""
    c1 = canon_rot_ws(w, s)
    mw, ms = mirror_ws(w, s)
    c2 = canon_rot_ws(mw, ms)
    return min(c1, c2)


def expand_oriented_tiles(tiles_raw):
    """From list of (d, w, s) dihedral tiles, return list of distinct oriented tiles (up to rotation)."""
    seen = {}
    oriented = []
    for idx, (d, w, s, weight) in enumerate(tiles_raw):
        c1 = canon_rot_ws(w, s)
        mw, ms = mirror_ws(w, s)
        c2 = canon_rot_ws(mw, ms)
        is_achiral = (c1 == c2)
        if c1 not in seen:
            tid = len(oriented)
            seen[c1] = tid
            oriented.append({
                "tid": tid,
                "parent": idx,
                "d": d,
                "w": c1[0],
                "s": c1[1],
                "achiral": is_achiral,
                "weight": weight if is_achiral else weight / 2.0,
            })
        if not is_achiral and c2 not in seen:
            tid = len(oriented)
            seen[c2] = tid
            oriented.append({
                "tid": tid,
                "parent": idx,
                "d": d,
                "w": c2[0],
                "s": c2[1],
                "achiral": False,
                "weight": weight / 2.0,
            })
    return oriented, seen


def triangle_edge_glue_ok(tu, iu, tv, iv):
    """Check if gluing oriented tile tu at slot iu (u -> v) to oriented tile tv at slot iv (v -> u)
    is consistent on the FULL 8-vertex butterfly!"""
    eu = edge_tuple(tu["d"], tu["w"], tu["s"], iu)
    ev = edge_tuple(tv["d"], tv["w"], tv["s"], iv)
    return eu == rev_edge(ev)


def check_triangle_closure(tu, iu, tv, iv, tx, ix):
    """
    Suppose (u, v, x) is a CCW triangle:
      - Around u: w[iu] = v, w[(iu+1)%du] = x, s[iu] = q (opposite u across edge v-x).
      - Around v: v -> u is slot iv. Since (u, v, x) is CCW, around v in CCW order,
        x precedes u! Let's verify carefully!
        Let's draw (u, v, x) CCW on the plane:
        u at bottom-left, v at bottom-right, x at top.
        - Around u (CCW): v is followed by x! So w_u[iu] = v, w_u[iu+1] = x.
        - Around v (CCW): x is followed by u! So w_v[iv] = u, w_v[iv-1] = x!
          Wait: let's double check! Standing at v looking outward:
          u is to the left (west), x is to the north-west. Moving CCW around v: north-west (x) -> west (u) -> south...
          YES! Around v CCW: x is BEFORE u, so if w_v[iv] = u, then w_v[(iv-1)%dv] = x!
          Let's verify against edge_tuple / rev_edge!
          In u -> v (slot iu): w_L = w_u[iu+1] = x, w_R = w_u[iu-1].
          In v -> u (slot iv): rev_edge puts u's w_L into v's w_R!
          And v's w_R is w_v[(iv-1)%dv]! So w_v[(iv-1)%dv] = x! CONFIRMED 100%!
        - Around x (CCW): u is followed by v!
          Let's check: standing at x (top), u is south-west, v is south-east. Moving CCW around x: south-west (u) -> south-east (v)!
          So if ix is the slot of v -> x? Wait: let's define ix as the slot of x -> u!
          If w_x[ix] = u, then w_x[(ix+1)%dx] = v!
          Let's check rev_edge for u -> x (slot iu+1):
          In u -> x: w_R = w_u[iu] = v!
          In x -> u (slot ix): rev_edge puts u's w_R (= v) into x's w_L (= w_x[(ix+1)%dx])!
          CONFIRMED 100%!
        - Finally check v -> x (slot iv-1) vs x -> v (slot ix+1):
          In v -> x (slot iv_x = (iv-1)%dv):
            w_L of (v -> x) is w_v[iv] = u!
            w_R of (v -> x) is w_v[(iv-2)%dv] = q (= s_u[iu], the vertex opposite u across v-x)!
          In x -> v (slot ix_v = (ix+1)%dx):
            w_R of (x -> v) is w_x[ix] = u!
            w_L of (x -> v) is w_x[(ix+2)%dx] = q (= s_u[iu])!
          Wait: what about s_L and s_R of (v -> x)?
            s_L of (v -> x) is s_v[iv-1], which is the vertex opposite v across (x, u)! That is w_u[(iu+2)%du]!
            s_R of (v -> x) is s_v[iv-2], which is the vertex opposite v across (x, q)!
          And what about s_L and s_R of (x -> v)?
            s_R of (x -> v) is s_x[ix], which is the vertex opposite x across (v, u)! That is w_u[(iu-1)%du]!
            s_L of (x -> v) is s_x[ix+1], which is the vertex opposite x across (v, q)!
          Notice that checking ALL THREE directed edges:
            (1) u->v (iu) matches v->u (iv)
            (2) u->x (iu+1) matches x->u (ix)
            (3) v->x (iv-1) matches x->v (ix+1)
          AUTOMATICALLY enforces all vertex degree equalities on the union of the 3 butterflies!
          Wait: is there ANY vertex shared between the 2-balls of u, v, x OUTSIDE the 3 butterflies?
          Let's check!
          - What is `s_u[iu+1]` (opposite u across (x, w_u[iu+2]))?
            Around x (slot ix is u):
            w_x[ix-1] = w_u[iu+2] (since it's w_R of x->u, which is w_L of u->x!).
            w_x[ix] = u, w_x[ix+1] = v, w_x[ix+2] = q = s_u[iu].
            What is s_x[ix-1]? It's opposite x across (w_x[ix-1], w_x[ix]) = (w_u[iu+2], u), which is w_u[iu+3] (or w_u[iu-2] if d_u=5).
            Wait: `s_u[iu+1]` is opposite u across (x, w_u[iu+2])!
            Since x is adjacent to u and w_u[iu+2], the vertex opposite u across (x, w_u[iu+2]) is the neighbor of x IMMEDIATELY BEFORE w_u[iu+2] in CCW order around x — i.e., `w_x[(ix-2)%dx]`!
            AND `w_x[(ix-2)%dx]` IS `w_RR` of `x -> u`, which IS checked by `u -> x` matching `x -> u` (`s_L` of `u -> x` == `w_RR` of `x -> u`? Let's check: `rev_edge(u->x)` maps `s_L(u->x)` to `w_RR(x->u)`? NO! Look at `rev_edge`:
            `rev_edge(d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL) = (d_v, d_u, w_L, w_R, w_LL, w_RR, s_L, s_R)`.
            `w_RR` of `x->u` IS `s_L` of `u->x` = `s_u[iu+1]`! YES! That's ALREADY in the 8-tuple!)
          - What if `deg(x) == 5`?
            Then `ix+2` and `ix-2` are ADJACENT (`(ix+2) - (ix-2) = 4 = -1 mod 5`)! Wait: `ix-2` is `(ix+3)%5`, so the 5 neighbors of x are:
            `w_x[ix]=u, w_x[ix+1]=v, w_x[ix+2]=q=s_u[iu], w_x[ix+3]=s_u[iu+1], w_x[ix+4]=w_u[iu+2]`.
            Then `s_x[ix+1]` is opposite x across `(v, q)`, and `w_x[ix+3] = s_u[iu+1]` is `w_LL` of `x -> v` (`w_x[(ix+1)+2] = w_x[ix+3]`)!
            So `v -> x`'s `s_R` (= opposite v across `(x, q)`, which is `s_v[iv-2]`) MUST equal `x -> v`'s `w_LL` (= `w_x[ix+3] = s_u[iu+1]`), WHICH IS AUTOMATICALLY CHECKED BY EDGE (3) `(v->x) == rev(x->v)`!!
          - WAIT A SECOND! What about `s_v[iv-2]` vs `s_x[ix+2]`? Let's check if ANY OTHER overlap exists between the 2-balls of u, v, x!
            For `d_u = 5`: `w_u[iu+2]` and `w_u[iu-2]` are `(iu+2)%5` and `(iu+3)%5` — they are adjacent!
            Let's check ALL vertices of the 2-ball of u, v, x!
            Even better: we can check all 3 edges `(u->v, u->x, v->x)` directly!
    """
    du, dv, dx = tu["d"], tv["d"], tx["d"]
    e1 = triangle_edge_glue_ok(tu, iu, tv, iv)
    if not e1:
        return False
    e2 = triangle_edge_glue_ok(tu, (iu + 1) % du, tx, ix)
    if not e2:
        return False
    e3 = triangle_edge_glue_ok(tv, (iv - 1) % dv, tx, (ix + 1) % dx)
    if not e3:
        return False
    return True


def main():
    with open(LP_JSON) as f:
        data = json.load(f)

    supp = data["dual_support"]
    print(f"Loaded {len(supp)} dual-support tiles from lp_567_pij_verified.json")
    print(f"t* = {data['t_star']:.15f}, 12 / t* = {12.0 / data['t_star']:.6f}")
    deg_counts = Counter(x["d"] for x in supp)
    print(f"Degree counts in 189 support: {dict(sorted(deg_counts.items()))}")

    # 1. Inspect rational approximations of weights and t*
    print("\n=== 1. Rational Weight Analysis ===")
    for max_d in [200, 500, 1000, 5000, 50000]:
        fr = Fraction(data["t_star"]).limit_denominator(max_d)
        err = abs(float(fr) - data["t_star"])
        print(f"  t* approx (denom <= {max_d:5d}): {fr} = {float(fr):.15f} (err={err:.3e}, 12/t*={12/fr} = {float(12/fr):.4f})")

    weights = [x["weight"] for x in supp]
    min_w = min(weights)
    max_w = max(weights)
    print(f"  Weight range: min={min_w:.12e}, max={max_w:.12e}, ratio max/min={max_w/min_w:.2f}")
    # Check duplicate weights (often indicate exact algebraic coupling!)
    w_rounded = Counter(round(w, 10) for w in weights)
    multi = [(w, c) for w, c in w_rounded.items() if c > 1]
    print(f"  Distinct weights (rounded 1e-10): {len(w_rounded)} / {len(supp)}, repeated values: {len(multi)}")
    for w, c in sorted(multi, reverse=True)[:15]:
        print(f"    w={w:.10f} appears {c} times")

    # Check denominators of individual weights
    print("  Top 15 weights with best rational approximations (denom <= 10000):")
    for i, x in enumerate(supp[:15]):
        fr = Fraction(x["weight"]).limit_denominator(10000)
        err = abs(float(fr) - x["weight"])
        print(f"    [{i:2d}] d={x['d']} w={x['w']} s={x['s']}  wt={x['weight']:.12f}  ~ {str(fr):>12s} (err={err:.2e})")

    # Build exact incidence matrix of the 189 tiles on mirror-symmetric edge classes
    # and check the dimension of the balanced flow cone on the 189 tiles!
    edge_map = {}
    rows_e = []
    for x in supp:
        d = x["d"]
        w = tuple(int(c) for c in x["w"])
        s = tuple(int(c) for c in x["s"])
        r = defaultdict(float)
        for i in range(d):
            e = edge_tuple(d, w, s, i)
            cf = min(e, mirror_edge(e))
            cr = min(rev_edge(e), mirror_edge(rev_edge(e)))
            if cf == cr:
                continue
            key, sgn = (cf, -1.0) if cf < cr else (cr, 1.0)
            if key not in edge_map:
                edge_map[key] = len(edge_map)
            r[edge_map[key]] += sgn
        rows_e.append(r)

    n_tiles = len(supp)
    n_edges = len(edge_map)
    M = np.zeros((n_edges, n_tiles), dtype=float)
    for j, r in enumerate(rows_e):
        for ei, val in r.items():
            M[ei, j] = val
    rank = np.linalg.matrix_rank(M, tol=1e-10)
    print(f"\n  Balance matrix M on 189 tiles: shape={M.shape}, rank={rank}, nullity={n_tiles - rank}")

    # Check if there exists a smaller-support balanced positive-excess flow INSIDE the 189 tiles
    # (or minimizing support / maximizing t* / checking extreme rays)
    d_vec = np.array([6.0 - x["d"] for x in supp])
    A_eq = np.vstack([M, np.ones((1, n_tiles))])
    b_eq = np.zeros(n_edges + 1)
    b_eq[-1] = 1.0
    res_max = linprog(-d_vec, A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * n_tiles, method="highs")
    res_min = linprog(d_vec, A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * n_tiles, method="highs")
    print(f"  Within 189 tiles: max excess = {-res_max.fun:.12f} (supp={np.sum(res_max.x > 1e-10)}), "
          f"min excess = {res_min.fun:.12f} (supp={np.sum(res_min.x > 1e-10)})")
    # Try finding a minimum-L1-weighted or sparse positive-excess flow inside 189 tiles
    if n_tiles - rank > 1:
        print(f"  Nullspace dimension is {n_tiles - rank} (>1)! Testing random linear objectives inside 189 tiles for smaller supports...")
        rng = np.random.default_rng(42)
        best_supp = n_tiles
        best_info = None
        for trial in range(30):
            obj = rng.normal(size=n_tiles)
            # Require excess >= 0.01
            res = linprog(obj, A_ub=-d_vec.reshape(1, -1), b_ub=np.array([-0.01]),
                          A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * n_tiles, method="highs")
            if res.status == 0:
                sp = int(np.sum(res.x > 1e-9))
                exc = float(d_vec @ res.x)
                if sp < best_supp:
                    best_supp = sp
                    best_info = (sp, exc, res.x)
        if best_info:
            print(f"  Smallest positive-excess support found in 189 tiles: {best_info[0]} tiles, excess={best_info[1]:.8f}")

    # 2. Expand 189 dihedral tiles to oriented tiles and check 8-vertex butterfly gluing!
    print("\n=== 2. Oriented Butterfly & Triangle Closure Analysis (189 Support) ===")
    tiles_raw = [(x["d"], tuple(int(c) for c in x["w"]), tuple(int(c) for c in x["s"]), x["weight"]) for x in supp]
    oriented, seen_rot = expand_oriented_tiles(tiles_raw)
    n_achiral = sum(1 for t in oriented if t["achiral"])
    print(f"  Expanded {len(supp)} dihedral tiles -> {len(oriented)} oriented tiles ({n_achiral} achiral, {len(supp)-n_achiral} chiral pairs)")

    # Index all oriented darts (tid, slot) by their directed 8-tuple edge_tuple
    by_edge = defaultdict(list)
    for t in oriented:
        for i in range(t["d"]):
            e = edge_tuple(t["d"], t["w"], t["s"], i)
            by_edge[e].append((t["tid"], i))

    # Check pairwise edge matching: for each oriented tile t and each slot i, does rev_edge(e) exist?
    edge_compat = {}  # (tid, i) -> list of (tid2, j)
    unmatched_edges = 0
    for t in oriented:
        for i in range(t["d"]):
            e = edge_tuple(t["d"], t["w"], t["s"], i)
            re = rev_edge(e)
            cands = by_edge.get(re, [])
            edge_compat[(t["tid"], i)] = cands
            if not cands:
                unmatched_edges += 1
    print(f"  Directed 8-tuple edge compatibility: {len(edge_compat)} total darts, {unmatched_edges} unmatched darts")
    deg_out = [len(v) for v in edge_compat.values()]
    print(f"  Matches per dart: min={min(deg_out)}, median={np.median(deg_out):.1f}, max={max(deg_out)}, mean={np.mean(deg_out):.2f}")

    # Iterative arc consistency for EDGE matching alone
    alive_edge = set(range(len(oriented)))
    while True:
        removed = set()
        for tid in alive_edge:
            t = oriented[tid]
            for i in range(t["d"]):
                if not any(tid2 in alive_edge for tid2, _ in edge_compat[(tid, i)]):
                    removed.add(tid)
                    break
        if not removed:
            break
        alive_edge -= removed
    print(f"  After EDGE arc-consistency: {len(alive_edge)} / {len(oriented)} oriented tiles survive")

    # Now check TRIANGLE (u, v, x) 3-way closure!
    # For each tile u (tid) and each corner (iu, iu+1), find all pairs ((tv, iv), (tx, ix))
    # such that check_triangle_closure(tu, iu, tv, iv, tx, ix) holds!
    def triangle_arc_consistency(oriented_list, label):
        alive = set(range(len(oriented_list)))
        # Precompute edge_compat
        by_e = defaultdict(list)
        for t in oriented_list:
            for i in range(t["d"]):
                by_e[edge_tuple(t["d"], t["w"], t["s"], i)].append((t["tid"], i))
        ec = {}
        for t in oriented_list:
            for i in range(t["d"]):
                ec[(t["tid"], i)] = by_e.get(rev_edge(edge_tuple(t["d"], t["w"], t["s"], i)), [])

        # Also precompute fast lookup for v->x matching x->v:
        # for each (tid_v, iv_x), store set of compatible (tid_x, ix_v)
        ec_set = {k: set(v) for k, v in ec.items()}

        rnd = 0
        while True:
            rnd += 1
            removed = set()
            tri_counts = []
            for tid in alive:
                tu = oriented_list[tid]
                du = tu["d"]
                ok_all_corners = True
                for iu in range(du):
                    iu_next = (iu + 1) % du
                    cands_v = [p for p in ec[(tid, iu)] if p[0] in alive]
                    cands_x = [p for p in ec[(tid, iu_next)] if p[0] in alive]
                    if not cands_v or not cands_x:
                        ok_all_corners = False
                        break
                    # Check if there exists (tv, iv) in cands_v and (tx, ix) in cands_x
                    # such that (tv, (iv-1)%dv) matches (tx, (ix+1)%dx)
                    # Convert cands_x to set of (tx, (ix+1)%dx)
                    x_shifted = set((tx, (ix + 1) % oriented_list[tx]["d"]) for tx, ix in cands_x)
                    cnt = 0
                    for tv, iv in cands_v:
                        dv = oriented_list[tv]["d"]
                        for match_x in ec[(tv, (iv - 1) % dv)]:
                            if match_x in x_shifted:
                                cnt += 1
                    if cnt == 0:
                        ok_all_corners = False
                        break
                    tri_counts.append(cnt)
                if not ok_all_corners:
                    removed.add(tid)
            print(f"  [{label}] Triangle-AC round {rnd}: alive={len(alive)}, removed={len(removed)}"
                  + (f", corner-tri min={min(tri_counts)}, med={np.median(tri_counts):.1f}, max={max(tri_counts)}" if tri_counts else ""))
            if not removed:
                break
            alive -= removed
        return alive

    alive_tri_189 = triangle_arc_consistency(oriented, "189-support")
    print(f"  FINAL 189-support surviving triangle closure: {len(alive_tri_189)} / {len(oriented)} oriented tiles")
    if alive_tri_189:
        surv_parents = set(oriented[tid]["parent"] for tid in alive_tri_189)
        surv_degs = Counter(oriented[tid]["d"] for tid in alive_tri_189)
        print(f"    Distinct dihedral parents: {len(surv_parents)} / 189, oriented deg counts: {dict(sorted(surv_degs.items()))}")

        # Check if the surviving tiles STILL have a balanced positive-excess flow!
        surv_list = sorted(surv_parents)
        sub_M = M[:, surv_list]
        sub_d = d_vec[surv_list]
        A_eq_sub = np.vstack([sub_M, np.ones((1, len(surv_list)))])
        b_eq_sub = np.zeros(n_edges + 1); b_eq_sub[-1] = 1.0
        res_sub = linprog(-sub_d, A_eq=A_eq_sub, b_eq=b_eq_sub, bounds=[(0, None)] * len(surv_list), method="highs")
        if res_sub.status == 0:
            print(f"    Balanced flow on triangle-AC survivors: FEASIBLE! max excess = {-res_sub.fun:.12f}, supp = {np.sum(res_sub.x > 1e-10)}")
        else:
            print(f"    Balanced flow on triangle-AC survivors: INFEASIBLE ({res_sub.message})")

    # 3. Also check if the FULL 189 support + 1-ring around each vertex (full wheel closure) is satisfiable!
    # For each surviving tile u, can we simultaneously pick tiles v_0, ..., v_{d-1} around u such that
    # every edge (u, v_i) matches AND every edge (v_i, v_{i+1}) matches?!
    if alive_tri_189:
        print("\n=== 3. Full 1-Ring Wheel Closure Check on Surviving 189-Support Tiles ===")
        by_e = defaultdict(list)
        for tid in alive_tri_189:
            t = oriented[tid]
            for i in range(t["d"]):
                by_e[edge_tuple(t["d"], t["w"], t["s"], i)].append((tid, i))
        ec = {}
        for tid in alive_tri_189:
            t = oriented[tid]
            for i in range(t["d"]):
                ec[(tid, i)] = by_e.get(rev_edge(edge_tuple(t["d"], t["w"], t["s"], i)), [])
        ec_set = {k: set(v) for k, v in ec.items()}

        alive_wheel = set(alive_tri_189)
        rnd = 0
        while True:
            rnd += 1
            removed = set()
            for tid in alive_wheel:
                tu = oriented[tid]
                du = tu["d"]
                # DP around the cycle of length du!
                # State at step i is (tv_i, iv_i) in ec[(tid, i)] with tv_i in alive_wheel.
                # Transition from i to i+1 requires (tv_i, (iv_i - 1) % dv_i) matches (tv_{i+1}, (iv_{i+1} + 1) % dv_{i+1})
                # Wait! Let's check the slot index for v_i -> v_{i+1} and v_{i+1} -> v_i!
                # Earlier we proved for (u, v, x) = (u, v_i, v_{i+1}):
                #   v_i -> v_{i+1} is slot (iv_i - 1) % dv_i
                #   v_{i+1} -> v_i is slot (iv_{i+1} + 1) % dv_{i+1}
                # Let's double check! Around v_{i+1}, u is at iv_{i+1}, and v_i is AFTER u in CCW order!
                # So v_{i+1} -> v_i is indeed (iv_{i+1} + 1) % dv_{i+1}!
                slots = [[p for p in ec[(tid, i)] if p[0] in alive_wheel] for i in range(du)]
                if any(not sl for sl in slots):
                    removed.add(tid)
                    continue
                can_close = False
                for start_state in slots[0]:
                    reach = {start_state}
                    for i in range(du - 1):
                        nxt_reach = set()
                        nxt_allowed = set((tv, (iv + 1) % oriented[tv]["d"]) for tv, iv in slots[i + 1])
                        # Map back from shifted to original
                        nxt_map = {(tv, (iv + 1) % oriented[tv]["d"]): (tv, iv) for tv, iv in slots[i + 1]}
                        for tv, iv in reach:
                            dv = oriented[tv]["d"]
                            for m in ec[(tv, (iv - 1) % dv)]:
                                if m in nxt_map:
                                    nxt_reach.add(nxt_map[m])
                        reach = nxt_reach
                        if not reach:
                            break
                    if reach:
                        # Check closing edge from du-1 back to 0 (start_state)
                        target_shifted = (start_state[0], (start_state[1] + 1) % oriented[start_state[0]]["d"])
                        for tv, iv in reach:
                            dv = oriented[tv]["d"]
                            if target_shifted in ec_set[(tv, (iv - 1) % dv)]:
                                can_close = True
                                break
                    if can_close:
                        break
                if not can_close:
                    removed.add(tid)
            print(f"  [189-wheel] round {rnd}: alive={len(alive_wheel)}, removed={len(removed)}")
            if not removed:
                break
            alive_wheel -= removed
        print(f"  FINAL 189-support surviving full 1-ring wheel closure: {len(alive_wheel)} / {len(oriented)} oriented tiles")
        if alive_wheel:
            surv_parents_w = sorted(set(oriented[tid]["parent"] for tid in alive_wheel))
            print(f"    Distinct dihedral parents: {len(surv_parents_w)} / 189, degs={dict(sorted(Counter(oriented[tid]['d'] for tid in alive_wheel).items()))}")
            sub_M = M[:, surv_parents_w]
            sub_d = d_vec[surv_parents_w]
            A_eq_sub = np.vstack([sub_M, np.ones((1, len(surv_parents_w)))])
            b_eq_sub = np.zeros(n_edges + 1); b_eq_sub[-1] = 1.0
            res_sub = linprog(-sub_d, A_eq=A_eq_sub, b_eq=b_eq_sub, bounds=[(0, None)] * len(surv_parents_w), method="highs")
            if res_sub.status == 0:
                print(f"    Balanced flow on wheel-AC survivors: FEASIBLE! max excess = {-res_sub.fun:.12f}, supp = {np.sum(res_sub.x > 1e-10)}")
            else:
                print(f"    Balanced flow on wheel-AC survivors: INFEASIBLE ({res_sub.message})")


if __name__ == "__main__":
    main()
