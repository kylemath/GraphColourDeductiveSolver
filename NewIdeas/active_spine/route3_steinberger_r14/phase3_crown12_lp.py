#!/usr/bin/env python3
"""
Phase 3: 12-Vertex Triangle-Crown (10-Vertex Corner Face-Discharging) LP on {5, 6, 7} r <= 14!
Strictly stronger than 8-butterfly edge discharging (which already spans all 240 6-vertex triangle-star eqs).

Primal discharging theorem (exact, unconditional for ANY finite {5,6,7} sphere T, chiral or achiral):
  Variables: t in R, and corner potential psi(P_bar) for every mirror-identified 10-vertex corner class P_bar.
  (1) Vertex inequalities (for every surviving 2-ball tile k = (d_k, w_k, s_k)):
        (6 - d_k) + sum_{i=0}^{d_k - 1} psi(P_bar_{k, i}) <= t
  (2) Face/crown inequalities (for every realizable 12-vertex triangle crown C = (P_0, P_1, P_2)):
        -( psi(P_bar_0) + psi(P_bar_1) + psi(P_bar_2) ) <= 0
  Summing (1) over all V vertices of T and grouping corner incidences by facial triangles F of T yields:
      12 + sum_{F in F(T)} (psi(P_bar_{F,0}) + psi(P_bar_{F,1}) + psi(P_bar_{F,2})) <= t * V
  Since every term in the face sum is >= 0 by (2), 12 <= t * V.
  Hence t <= 0 => IMPOSSIBLE (Pure-D r<=14 CLOSES {5,6,7}!); t > 0 => V >= ceil(12 / t).

Dual interpretation:
  lambda_k >= 0 (2-ball frequencies, sum lambda_k = 1) and z_C >= 0 (12-vertex triangle crown frequencies)
  satisfying exact 10-vertex corner marginal matching:
      sum_k count(k, P_bar) * lambda_k == sum_C count(C, P_bar) * z_C   for every P_bar!
"""
import json, os, time
from collections import defaultdict, Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

DIR = "NewIdeas/active_spine/route3_steinberger_r14"

def corner10(d, w, s, i):
    return (d, w[i], w[(i + 1) % d], w[(i - 1) % d], s[i], w[(i + 2) % d],
            w[(i - 2) % d], s[(i - 1) % d], s[(i + 1) % d], w[(i + 3) % d])

def mir_corner10(c):
    a, b, c_, p, q, r, t0, t1, t4, t5 = c
    return (a, c_, b, r, q, p, t5, t4, t1, t0)

def canon_pbar(c):
    m = mir_corner10(c)
    return c if c <= m else m

def unit_test_primal_identity():
    """Verify exact vertex-sum == face-sum identity for random psi(P_bar) on 4 real triangulations."""
    rng = np.random.default_rng(12345)
    psi_cache = {}
    def get_psi(pb):
        v = psi_cache.get(pb)
        if v is None:
            v = float(rng.normal())
            psi_cache[pb] = v
        return v

    for fn in ["ZERO_DEAD_SYM_G3_2_I.tri", "ZERO_DEAD_SYM_G3_2_T.tri", "ZERO_DEAD_SYM_G5_0_T.tri", "ZERO_DEAD_torus_8x8.tri"]:
        path = f"{DIR}/{fn}"
        with open(path) as f:
            lines = [ln.strip() for ln in f if ln.strip() and not ln.strip().startswith("#")]
        V = int(lines[0].split()[0])
        first_toks = list(map(int, lines[1].split()))
        off = 2 if (len(first_toks) == first_toks[1] + 2 and first_toks[0] == 0) else 1
        rot = [list(map(int, lines[1 + u].split()))[off:] for u in range(V)]
        pos = [{nb: idx for idx, nb in enumerate(rot[u])} for u in range(V)]

        # Precompute w, s per vertex
        ws = []
        for u in range(V):
            ru = rot[u]; du = len(ru)
            wu = [len(rot[nb]) for nb in ru]
            su = []
            for i in range(du):
                a, b = ru[i], ru[(i + 1) % du]
                ra = rot[a]; ia = pos[a][b]
                c1, c2 = ra[(ia + 1) % len(ra)], ra[(ia - 1) % len(ra)]
                su.append(len(rot[c1 if c1 != u else c2]))
            ws.append((du, wu, su))

        # Vertex sum (testing mirror invariance on odd vertices too!)
        v_sum = 0.0
        v_pbar_cnt = Counter()
        for u in range(V):
            du, wu, su = ws[u]
            if u % 2 == 1:
                wu = [wu[0]] + wu[1:][::-1]
                su = su[::-1]
            for i in range(du):
                pb = canon_pbar(corner10(du, wu, su, i))
                v_sum += get_psi(pb)
                v_pbar_cnt[pb] += 1

        # Face sum over unique CCW triangles (u, v, x) with u == min(u, v, x)
        f_sum = 0.0
        f_pbar_cnt = Counter()
        n_faces = 0
        for u in range(V):
            ru = rot[u]; du, wu, su = ws[u]
            for i in range(du):
                v, x = ru[i], ru[(i + 1) % du]
                if not (u < v and u < x):
                    continue
                rv = rot[v]; dv, wv, sv = ws[v]; jv = pos[v][x]
                if rv[(jv + 1) % dv] != u:
                    continue
                rx = rot[x]; dx, wx, sx = ws[x]; jx = pos[x][u]
                assert rx[(jx + 1) % dx] == v
                pb0 = canon_pbar(corner10(du, wu, su, i))
                pb1 = canon_pbar(corner10(dv, wv, sv, jv))
                pb2 = canon_pbar(corner10(dx, wx, sx, jx))
                f_sum += get_psi(pb0) + get_psi(pb1) + get_psi(pb2)
                f_pbar_cnt[pb0] += 1; f_pbar_cnt[pb1] += 1; f_pbar_cnt[pb2] += 1
                n_faces += 1

        assert v_pbar_cnt == f_pbar_cnt, f"Count mismatch on {fn}!"
        err = abs(v_sum - f_sum)
        print(f"[UNIT TEST PASS] {fn:28s} (V={V:3d}, F={n_faces:3d}): |v_sum - f_sum| = {err:.2e}, exact corner multiset MATCH!")
        assert err < 1e-11

def main():
    t0 = time.time()
    unit_test_primal_identity()

    # Load surviving 149,465 post-Benders tiles
    mids, rows, keys = [], [], []
    with open(f"{DIR}/post_benders_149k_alive.txt") as f:
        for line in f:
            p = line.split()
            if not p: continue
            mids.append(int(p[0]))
            d = int(p[1])
            rows.append((d, tuple(int(c) for c in p[2]), tuple(int(c) for c in p[3])))
            keys.append((d, p[2], p[3]))
    print(f"\nLoaded {len(rows)} post-Benders tiles [{time.time()-t0:.1f}s]", flush=True)

    # Collect all oriented 10-vertex corners & mirror-identified classes P_bar
    c10_set = set()
    pbar_id = {}
    tile_pbars = []
    for d, w, s in rows:
        pbs = []
        for i in range(d):
            c = corner10(d, w, s, i)
            m = mir_corner10(c)
            c10_set.add(c); c10_set.add(m)
            pb = c if c <= m else m
            pid = pbar_id.get(pb)
            if pid is None:
                pid = len(pbar_id)
                pbar_id[pb] = pid
            pbs.append(pid)
        tile_pbars.append(pbs)

    n_pbar = len(pbar_id)
    print(f"Oriented c10 = {len(c10_set)}, mirror-identified P_bar = {n_pbar} [{time.time()-t0:.1f}s]", flush=True)

    # Enumerate all realizable 12-vertex triangle crowns -> deduplicate by sorted triple (pb0, pb1, pb2)!
    by_v_t01 = defaultdict(list)
    for cv in c10_set:
        by_v_t01[(cv[:6], cv[8], cv[9])].append((cv[6], cv[7]))

    crown_triples = set()
    for cu in c10_set:
        a, b, c_, p, q, r, t0_, t1_, t4_, t5_ = cu
        core_v = (b, c_, a, q, r, p)
        core_x = (c_, a, b, r, p, q)
        p0 = pbar_id[canon_pbar(cu)]
        for t2_, t3_ in by_v_t01.get((core_v, t0_, t1_), ()):
            cx = core_x + (t4_, t5_, t2_, t3_)
            if cx in c10_set:
                cv = core_v + (t2_, t3_, t0_, t1_)
                p1 = pbar_id[canon_pbar(cv)]
                p2 = pbar_id[canon_pbar(cx)]
                tr = tuple(sorted((p0, p1, p2)))
                crown_triples.add(tr)

    crown_list = sorted(crown_triples)
    print(f"Unique mirror-symmetric 12-vertex crown inequalities: {len(crown_list)} [{time.time()-t0:.1f}s]", flush=True)

    # Build sparse matrices:
    # Column 0 = t, Columns 1..n_pbar = psi(P_bar)
    nvars = 1 + n_pbar

    # 1. Crown matrix A_crown: -psi(p0) - psi(p1) - psi(p2) <= 0
    Ci, Cj, Cv = [], [], []
    for ci, (p0, p1, p2) in enumerate(crown_list):
        acc = {}
        for p in (p0, p1, p2):
            acc[1 + p] = acc.get(1 + p, 0.0) - 1.0
        for col, val in acc.items():
            Ci.append(ci); Cj.append(col); Cv.append(val)
    A_crown = coo_matrix((Cv, (Ci, Cj)), shape=(len(crown_list), nvars)).tocsr()
    b_crown = np.zeros(len(crown_list), dtype=float)

    # 2. Tile matrix A_tile: -t + sum_i psi(P_bar_{k, i}) <= -(6 - d_k)
    Ti, Tj, Tv = [], [], []
    b_tile = np.zeros(len(rows), dtype=float)
    for ri, (d, _, _) in enumerate(rows):
        b_tile[ri] = -(6.0 - d)
        Ti.append(ri); Tj.append(0); Tv.append(-1.0)
        acc = {}
        for p in tile_pbars[ri]:
            acc[1 + p] = acc.get(1 + p, 0.0) + 1.0
        for col, val in acc.items():
            Ti.append(ri); Tj.append(col); Tv.append(val)
    A_tile = coo_matrix((Tv, (Ti, Tj)), shape=(len(rows), nvars)).tocsr()
    print(f"Built A_crown {A_crown.shape} (nnz={A_crown.nnz}) & A_tile {A_tile.shape} (nnz={A_tile.nnz}) [{time.time()-t0:.1f}s]", flush=True)

    # Solve lazily over tiles (keeping ALL crown rows active, or even lazily adding crown rows too?
    # 23k crown rows with 3 nnz each is tiny — let's keep all 23k crown rows active, or lazy-add both!).
    c_obj = np.zeros(nvars); c_obj[0] = 1.0
    bounds = [(None, None)] + [(-5.0, 5.0)] * n_pbar

    # Seed active tiles with all d=5 + Phase 2 317 support + 4000 d=6 + 4000 d=7, and ALL 23,762 crowns!
    ob = json.load(open(f"{DIR}/benders_outcome_B_obstruction.json"))
    ob_keys = {(x["d"], x["w"], x["s"]) for x in ob["dual_support"]}
    d5_rows = [i for i, (d, _, _) in enumerate(rows) if d == 5]
    d6_rows = [i for i, (d, _, _) in enumerate(rows) if d == 6]
    d7_rows = [i for i, (d, _, _) in enumerate(rows) if d == 7]
    ob_rows = [i for i, k in enumerate(keys) if k in ob_keys]
    active_tiles = set(d5_rows + ob_rows + d6_rows[:4000] + d7_rows[:4000])
    c_arr = np.arange(len(crown_list), dtype=int)

    for it in range(40):
        t_arr = np.array(sorted(active_tiles), dtype=int)
        A_sub = vstack([A_tile[t_arr], A_crown], format="csr")
        b_sub = np.concatenate([b_tile[t_arr], b_crown])
        res = linprog(c_obj, A_ub=A_sub, b_ub=b_sub, bounds=bounds, method="highs-ipm")
        assert res.status == 0, res.message
        vt = A_tile @ res.x - b_tile
        vc = A_crown @ res.x - b_crown
        mvt = float(vt.max()); mvc = float(vc.max())
        max_psi = float(np.abs(res.x[1:]).max())
        print(f"  it={it:2d}: act_t={len(t_arr):6d} act_c={len(c_arr):5d} t*={res.fun:.10f} viol_t={mvt:.2e} viol_c={mvc:.2e} max|psi|={max_psi:.3f} [{time.time()-t0:.1f}s]", flush=True)
        if mvt <= 1e-7 and mvc <= 1e-7:
            break
        added = 0
        if mvt > 1e-7:
            ot = np.argsort(-vt)
            for idx in ot[:6000]:
                if vt[int(idx)] <= 1e-7: break
                if int(idx) not in active_tiles:
                    active_tiles.add(int(idx)); added += 1
        if added == 0:
            break

    # Extract dual support!
    marg = -np.asarray(res.ineqlin.marginals)
    nt = len(t_arr)
    lam_t = marg[:nt]
    z_c = marg[nt:]
    supp_t = np.where(lam_t > 1e-9)[0]
    supp_c = np.where(z_c > 1e-9)[0]
    print(f"\n=== 12-VERTEX TRIANGLE-CROWN LP RESULT (ON 149,465 POST-BENDERS TILES) ===")
    print(f"  t*_crown12 = {res.fun:.10f}  (V >= {12.0/res.fun:.2f} if > 0)")
    print(f"  tile support = {len(supp_t)}, crown support = {len(supp_c)}, sum(lam) = {lam_t[supp_t].sum():.12f}, sum(z) = {z_c[supp_c].sum():.12f}")
    dc = {5: 0, 6: 0, 7: 0}; dm = {5: 0.0, 6: 0.0, 7: 0.0}
    for p in supp_t:
        d = keys[int(t_arr[p])][0]
        dc[d] += 1; dm[d] += float(lam_t[p])
    print(f"  deg_counts = {dc}, deg_masses = {dm}")
    # Check exact 10-vertex corner balance residual: A_tile^T lam - (-A_crown^T z) = A_sub[:, 1:]^T marg
    corner_bal = A_sub[:, 1:].T @ marg
    print(f"  max |10-vertex corner balance| = {np.abs(corner_bal).max():.3e}")

    # Save result!
    out_supp = sorted(
        [{"mid": mids[int(t_arr[p])], "weight": float(lam_t[p]),
          "d": keys[int(t_arr[p])][0], "w": keys[int(t_arr[p])][1], "s": keys[int(t_arr[p])][2]}
         for p in supp_t],
        key=lambda x: -x["weight"]
    )
    with open(f"{DIR}/phase3_crown12_initial.json", "w") as f:
        json.dump({
            "t_star": float(res.fun),
            "v_floor": float(12.0 / res.fun) if res.fun > 1e-12 else None,
            "max_viol_tile": mvt,
            "max_viol_crown": mvc,
            "max_corner_bal": float(np.abs(corner_bal).max()),
            "tile_support_size": len(out_supp),
            "crown_support_size": len(supp_c),
            "deg_counts": dc,
            "deg_masses": dm,
            "dual_support": out_supp
        }, f, indent=2)
    print(f"Saved {DIR}/phase3_crown12_initial.json [{time.time()-t0:.1f}s]")

if __name__ == "__main__":
    main()
