#!/usr/bin/env python3
"""
Fast 15-second Verification & Farkas Power Test for `Res-B` `crown12(8, B, B)`!

1. Unit-tests exact `crown12(8, B, B)` cyclic orientation, corner mapping, and global
   sum_v sum_f f(v; f) >= 0 conservation on the real 642-vertex mixed-degree sphere `G_mix`!
2. Benchmarks `F0` (M_8 <= M0[8] exact, tight9) vs `F0 + crown12(8, B, B)` on the exact
   2,383-shell `T3` barrier (`step2u_dual_support.npz`), INCLUDING exact `f_c12` terms
   on ALL `d = 5..8` shells AND on `d = 8` static words!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
import time
import warnings
import numpy as np

warnings.filterwarnings("ignore", category=RuntimeWarning)
warnings.filterwarnings("ignore", message=".*Unrecognized options.*")
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import test_HB_rsst8_bridge as br
import verify_steinberger_all_deg_r14_exact_int as vs_mix
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import (
    build_airtight_hb_basis_bb_hat567_h23,
    build_exact_5g_h23_coupling,
    exact_seam_terms_for_word,
)

SCALE_FIN = 720_720
CAP_5G = 0.59992


def canon_c6(a: int, b: int, c: int, p: int, r: int, t0: int, t5: int) -> tuple[int, ...]:
    p8 = 8 if p >= 8 else p
    r8 = 8 if r >= 8 else r
    t0c = 6 if t0 >= 6 else t0
    t5c = 6 if t5 >= 6 else t5
    k1 = (a, b, c, p8, r8, t0c, t5c)
    k2 = (a, c, b, r8, p8, t5c, t0c)
    return k1 if k1 <= k2 else k2


def load_crown12_8BB():
    dead_ids = set()
    with open(EXP / "crown12_8BB_dead.txt") as f:
        for ln in f:
            sp = ln.split()
            if sp:
                dead_ids.add(int(sp[0]))
    c6_id: dict[tuple[int, ...], int] = {}
    alive_triples: list[tuple[int, int, int]] = []
    all_crowns_map: dict[tuple[int, ...], int] = {}

    def get_id(k: tuple[int, ...]) -> int:
        idx = c6_id.get(k)
        if idx is None:
            idx = len(c6_id)
            c6_id[k] = idx
        return idx

    n_tot = 0
    with open(EXP / "crown12_8BB_all.txt") as f:
        for ln in f:
            sp = ln.split()
            if not sp:
                continue
            vals = list(map(int, sp))
            cid = vals[0]
            a, b, c, p, q, r = vals[1:7]
            t0, t1, t2, t3, t4, t5 = vals[7:13]
            n_tot += 1
            # Register all 3 cyclic rotations + reflection in lookup map for G_mix unit test
            for rot in (
                (a, b, c, p, q, r, t0, t1, t2, t3, t4, t5),
                (b, c, a, q, r, p, t2, t3, t4, t5, t0, t1),
                (c, a, b, r, p, q, t4, t5, t0, t1, t2, t3),
                (a, c, b, r, q, p, t5, t4, t3, t2, t1, t0),
                (c, b, a, q, p, r, t3, t2, t1, t0, t5, t4),
                (b, a, c, p, r, q, t1, t0, t5, t4, t3, t2),
            ):
                all_crowns_map[rot] = cid
            ka = get_id(canon_c6(a, b, c, p, r, t0, t5))
            kb = get_id(canon_c6(b, c, a, q, p, t2, t1))
            kc = get_id(canon_c6(c, a, b, r, q, t4, t3))
            if cid not in dead_ids:
                alive_triples.append((ka, kb, kc))
    return c6_id, alive_triples, dead_ids, all_crowns_map, n_tot


def corner_c6_ids_for_word(d: int, lk: list[int], c6_id: dict[tuple[int, ...], int]) -> Counter[int]:
    cnt: Counter[int] = Counter()
    if d > 8:
        return cnt
    for j in range(d):
        b = lk[j]
        c = lk[(j + 1) % d]
        if max(d, b, c) == 8:
            p = lk[(j - 1) % d]
            r = lk[(j + 2) % d]
            t0 = lk[(j - 2) % d]
            t5 = lk[(j + 3) % d]
            k = canon_c6(d, b, c, p, r, t0, t5)
            cid = c6_id.get(k)
            assert cid is not None, f"Missing c6 key {k} for word d={d}, lk={lk}"
            cnt[cid] += 1
    return cnt


def unit_test_gmix(c6_id, alive_triples, dead_ids, all_crowns_map):
    adj_mix, _ = vs_mix.build_mixed_spherical_triangulation()
    n = len(adj_mix)
    deg = [len(adj_mix[u]) for u in range(n)]
    pos = [{v: i for i, v in enumerate(adj_mix[u])} for u in range(n)]

    def next_ccw(u, v):
        i = pos[u][v]
        return adj_mix[u][(i + 1) % deg[u]]

    def prev_ccw(u, v):
        i = pos[u][v]
        return adj_mix[u][(i - 1) % deg[u]]

    # 1. Enumerate every directed CCW triangle (a, b, c) once with a < b and a < c
    faces_8bb = []
    seen_f = set()
    for a in range(n):
        for j, b in enumerate(adj_mix[a]):
            c = adj_mix[a][(j + 1) % deg[a]]
            ft = min((a, b, c), (b, c, a), (c, a, b))
            if ft in seen_f:
                continue
            seen_f.add(ft)
            if max(deg[a], deg[b], deg[c]) == 8:
                faces_8bb.append((a, b, c))

    # 2. For every (8,B,B) face in G_mix, extract exact (a,b,c; p,q,r; t0..t5) and check alignment!
    dead_hits = 0
    face_corners = []
    for a, b, c in faces_8bb:
        # CCW around a: ... -> t0 -> p -> b -> c -> r -> t5 -> ...
        p = prev_ccw(a, b)
        r = next_ccw(a, c)
        t0 = prev_ccw(a, p)
        t5 = next_ccw(a, r)
        # Check p is also next_ccw(b, a) and q = prev_ccw(b, c)
        assert next_ccw(b, a) == p, "G_mix orientation mismatch on p!"
        q = prev_ccw(b, c)
        assert next_ccw(c, b) == q, "G_mix orientation mismatch on q!"
        assert prev_ccw(c, a) == r, "G_mix orientation mismatch on r!"
        t1 = next_ccw(b, p)
        t2 = prev_ccw(b, q)
        t3 = next_ccw(c, q)
        t4 = prev_ccw(c, r)
        cl8 = lambda x: 8 if deg[x] >= 8 else deg[x]
        cl6 = lambda x: 6 if deg[x] >= 6 else deg[x]
        tup = (deg[a], deg[b], deg[c], cl8(p), cl8(q), cl8(r),
               cl6(t0), cl6(t1), cl6(t2), cl6(t3), cl6(t4), cl6(t5))
        assert tup in all_crowns_map, f"G_mix face tuple {tup} missing from crown12_8BB_all.txt!"
        cid = all_crowns_map[tup]
        if cid in dead_ids:
            dead_hits += 1
        ka = c6_id[canon_c6(deg[a], deg[b], deg[c], deg[p], deg[r], deg[t0], deg[t5])]
        kb = c6_id[canon_c6(deg[b], deg[c], deg[a], deg[q], deg[p], deg[t2], deg[t1])]
        kc = c6_id[canon_c6(deg[c], deg[a], deg[b], deg[r], deg[q], deg[t4], deg[t3])]
        face_corners.append((a, b, c, ka, kb, kc, cid))

    # 3. Verify vertex-wise sum == face-wise sum IDENTICALLY for random f!
    rng = np.random.default_rng(42)
    f_rand = rng.uniform(-1.0, 1.0, size=len(c6_id))
    v_sum = 0.0
    for u in range(n):
        if deg[u] <= 8:
            lk = [min(9, deg[nb]) for nb in adj_mix[u]]
            cnt = corner_c6_ids_for_word(deg[u], lk, c6_id)
            for k_id, mult in cnt.items():
                v_sum += mult * f_rand[k_id]
    f_sum = sum(f_rand[ka] + f_rand[kb] + f_rand[kc] for _, _, _, ka, kb, kc, _ in face_corners)
    diff = abs(v_sum - f_sum)
    assert diff < 1e-11, f"Vertex-sum vs face-sum mismatch on G_mix: {diff}"
    print(f"[G_mix UNIT TEST PASS] V={n}, (8,B,B) faces={len(faces_8bb)}, dead_in_Gmix={dead_hits}, "
          f"|v_sum - f_sum|={diff:.2e} (100% EXACT orientation match!)", flush=True)


def main():
    t0 = time.time()
    c6_id, alive_triples, dead_ids, all_crowns_map, n_tot = load_crown12_8BB()
    n_c6 = len(c6_id)
    print(f"Loaded crown12(8,B,B): n_c6={n_c6} corner vars, total={n_tot}, dead={len(dead_ids)}, alive={len(alive_triples)} [{time.time()-t0:.2f}s]", flush=True)
    unit_test_gmix(c6_id, alive_triples, dead_ids, all_crowns_map)

    # Load T3 dual support (2,383 shells!) + exact step2u basis & 32 EPs
    supp = np.load(EXP / "step2u_dual_support.npz")
    supp_idx = supp["supp_idx"].tolist()
    shells_all = json.loads((EXP / "step2u_laser_shells.json").read_text(encoding="utf-8"))
    shells = [shells_all[i] for i in supp_idx]
    d_cnt = Counter(int(s["d"]) for s in shells)
    print(f"Loaded T3 support: {len(shells)} shells, by deg={dict(sorted(d_cnt.items()))} (stored z_pure={float(supp['z_pure']):.6f})", flush=True)

    _, eks, fks, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    ep_data = [ep for ep in ep_data_all if ep["name"] in keep_names]
    M = len(ep_data)

    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23()
    K = len(hb_basis)
    unit_rules = lp.expand_basis_unit_rules(hb_basis)
    unit_by_nu_tgt = defaultdict(list)
    for k_idx, rls in enumerate(unit_rules):
        nu = rls[0][0]
        sp2_lo = min(rl[2][2][0][0] for rl in rls)
        sp2_hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, sp2_lo), min(9, sp2_hi) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_idx, rls))

    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
    rsst8_plain = defaultdict(list)
    for rl in rsst8_rls_10:
        rsst8_plain[rl[0]].append(rl)

    is_nu8 = np.array([hb_basis[k][1] == 8 for k in range(K)], dtype=bool)
    hits_8 = np.zeros(K, dtype=bool)
    hits_9 = np.zeros(K, dtype=bool)
    has_sp3 = np.zeros(K, dtype=bool)
    has_hatfan = np.zeros(K, dtype=bool)
    for k in range(K):
        for ck, v in hb_basis[k][3]:
            if ck == ".sp" and v[0] == 2:
                if v[1] <= 8 <= v[2]: hits_8[k] = True
                if v[2] >= 9: hits_9[k] = True
            if ck == ".sp" and v[0] == 3: has_sp3[k] = True
            if ck in (".hat", ".fan"): has_hatfan[k] = True
    broad_hat8 = hits_8 & has_hatfan & (~has_sp3)
    broad_hat9 = hits_9 & has_hatfan & (~has_sp3)

    envs = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules[:K_base], rsst8_plain) for td in (8, 9)}
    fg_list, fg_id, fg_rows = build_exact_5g_h23_coupling(unit_rules, K_base, envs[9][2])
    n_fg = len(fg_list)

    M0 = {}
    for td in (8, 9):
        ek_t, tg_t, _, rows_t = envs[td]
        m0 = np.full(len(tg_t), -1e9)
        for tid, r8_c, rd in rows_t:
            v = r8_c
            for (kind, iv), val in rd.items():
                gk = iv if kind == "w" else ek_t[iv]
                wv = float(hb_w0[gk])
                v += val * (max(0.0, wv) if kind == "u" else wv)
            if v > m0[tid]: m0[tid] = v
        M0[td] = np.minimum(m0, CAP_5G if td == 9 else 10.0)

    _tight9 = {
        (7, 5, 7): CAP_5G, (7, 6, 7): 0.320, (6, 5, 7): CAP_5G, (7, 7, 7): 0.320,
        (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
        (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
        (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
        (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
    }
    tid9_map = envs[9][2]
    fg_caps = np.array([
        min(CAP_5G, max(float(M0[9][tid9_map[(min(b1, b3), b2, max(b1, b3))]]),
                        _tight9.get((min(b1, b3), b2, max(b1, b3)), float(M0[9][tid9_map[(min(b1, b3), b2, max(b1, b3))]]) + 0.02)))
        for b0, b1, b2, b3, b4 in fg_list
    ], dtype=np.float64)

    # Vectorize the 2,383 support shells + their exact crown12(8,B,B) corner terms!
    by_w = defaultdict(list)
    for idx, s in enumerate(shells):
        by_w[(int(s["d"]), tuple(int(x) for x in s["link"]))].append(idx)

    sh_rd = [None] * len(shells)
    sh_b0 = np.zeros(len(shells), dtype=np.float64)
    sh_sm = np.zeros((len(shells), M), dtype=np.float64)
    sh_c6 = [None] * len(shells)

    for (d, lk_t), idxs in by_w.items():
        lk = list(lk_t)
        fit = gfp._make_sym_fitter(d, lk)
        r8_all = []
        if d <= 7:
            for i in range(d):
                for rl in rsst8_plain.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None: r8_all.append((-f[0] / 10.0, f[1]))
        for i in range(d):
            L = lk[i]
            if L <= 7:
                for rl in rsst8_plain.get(L, ()):
                    f = fit(False, i, rl)
                    if f is not None: r8_all.append((+f[0] / 10.0, f[1]))
        b_all = []
        if d <= 8:
            for i in range(d):
                for col, rls in unit_by_nu_tgt.get((d, min(9, lk[i])), ()):
                    for rl in rls:
                        rs = fit(True, i, rl)
                        if rs is not None: b_all.append((col, -1.0, rs[1]))
        for i in range(d):
            if lk[i] <= 8:
                for col, rls in unit_by_nu_tgt.get((lk[i], min(9, d)), ()):
                    for rl in rls:
                        rs = fit(False, i, rl)
                        if rs is not None: b_all.append((col, +1.0, rs[1]))

        ep_terms = [
            exact_seam_terms_for_word(d, lk, ep_data[m]["be_lp"], ep_data[m]["bf_lp"], ep_data[m]["tau_lp"])
            if (d <= 7 and max(lk) >= 8) else ()
            for m in range(M)
        ]
        c6_cnt = corner_c6_ids_for_word(d, lk, c6_id)
        base_d = float(6 - d)
        for idx in idxs:
            sh_i = {int(k): int(v) for k, v in shells[idx]["witness_shell"].items()}
            tot = base_d
            for val, cnds in r8_all:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                    tot += val
            rd = {}
            for col, sgn, cnds in b_all:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                    v = rd.get(col, 0.0) + sgn
                    if v == 0.0: rd.pop(col, None)
                    else: rd[col] = v
            sh_rd[idx] = rd
            sh_b0[idx] = tot
            sh_c6[idx] = c6_cnt
            for m in range(M):
                s_i = 0
                for ws, cs in ep_terms[m]:
                    if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs):
                        s_i += ws
                sh_sm[idx, m] = s_i / SCALE_FIN

    # 0. INSTANT 0.4s EXACT FARKAS REDUCED-COST CHECK against stored dual y_sh!
    y_full = supp["y_sh"]
    y_supp = np.array([float(y_full[i]) for i in supp_idx], dtype=np.float64)
    print(f"Dual y_sh on support: sum={y_supp.sum():.6f}, nnz={(y_supp > 1e-12).sum()}, "
          f"by deg={ {d: round(float(y_supp[[i for i,s in enumerate(shells) if int(s['d'])==d]].sum()), 4) for d in sorted(d_cnt)} }", flush=True)
    # Build c_f[cid] = sum_i y_supp[i] * mult(i, cid)
    c_f = np.zeros(n_c6, dtype=np.float64)
    for i, yv in enumerate(y_supp):
        if yv > 0.0:
            for cid, mult in sh_c6[i].items():
                c_f[cid] += yv * float(mult)
    # Solve min c_f . f s.t. -(f_a+f_b+f_c) <= 0 on alive crowns!
    ri_f = []; cj_f = []; vl_f = []
    for r_i, (ka, kb, kc) in enumerate(alive_triples):
        for cid, mult in Counter((ka, kb, kc)).items():
            ri_f.append(r_i); cj_f.append(cid); vl_f.append(-float(mult))
    A_f = csc_matrix((np.array(vl_f), (np.array(ri_f), np.array(cj_f))), shape=(len(alive_triples), n_c6))
    b_f = np.zeros(len(alive_triples), dtype=np.float64)
    inv_c6 = [None] * n_c6
    for k, i in c6_id.items():
        inv_c6[i] = k
    for tag, f8_cap in [("STRICT f8<=0", 0.0), ("FREE f8 in [-0.5,0.5]", 0.5)]:
        ts_f = time.time()
        b_fc = [(-0.5, f8_cap if inv_c6[i][0] == 8 else 0.5) for i in range(n_c6)]
        rf = linprog(c_f, A_ub=A_f, b_ub=b_f, bounds=b_fc, method="highs-ipm", options={"disp": False})
        print(f"  [FARKAS y_sh . crown12(8,B,B) ({tag})] status={rf.status} min_rc={float(rf.fun):+.6f} dt={time.time()-ts_f:.2f}s", flush=True)

    print(f"Vectorized {len(shells)} T3 shells in {time.time()-t0:.2f}s; running F0 vs F0+crown12(8,B,B) (highs-ipm)...", flush=True)

    def run_lp(label: str, use_c12: bool, f8_nonpos: bool, m8_extra: float = 0.0):
        ts = time.time()
        off_w = 0
        off_al = K
        off_z = K + M
        cur = off_z + 1
        off_u = {}; off_m = {}
        for td in (8, 9):
            off_u[td] = cur; cur += len(envs[td][0])
            off_m[td] = cur; cur += len(envs[td][1])
        off_m9fg = cur; cur += n_fg
        off_f = cur
        if use_c12:
            cur += n_c6
        nvars = cur

        c_obj = np.zeros(nvars, dtype=np.float64)
        c_obj[off_z] = 1.0

        bnds = []
        for k in range(K):
            w0 = float(hb_w0[k])
            if is_nu8[k] and not hits_9[k]:
                bnds.append((w0, w0))
            elif is_nu8[k] and hits_9[k]:
                bnds.append((0.0, max(0.0, w0)))
            else:
                lo = w0 - 2.60
                hi = min(w0, w0 + 2.60) if (broad_hat8[k] or broad_hat9[k]) else (w0 + 2.60)
                bnds.append((lo, hi))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        for td in (8, 9):
            bnds += [(0.0, None)] * len(envs[td][0])
            if td == 9:
                bnds += [(-2.0, 2.5)] * len(envs[9][1])
            else:
                bnds += [(0.0, float(M0[8][i]) + m8_extra) for i in range(len(envs[8][1]))]
        bnds += [(0.0, float(fg_caps[i])) for i in range(n_fg)]
        if use_c12:
            inv_c6 = [None] * n_c6
            for k, i in c6_id.items():
                inv_c6[i] = k
            for i in range(n_c6):
                a_deg = inv_c6[i][0]
                if f8_nonpos and a_deg == 8:
                    bnds.append((-0.5, 0.0))
                else:
                    bnds.append((-0.5, 0.5))

        ri = []; cj = []; vl = []; rb = []
        rs = 0
        for td in (8, 9):
            ek_t, _, _, rows_t = envs[td]
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs]); cj.extend([off_w + k, off_u[td] + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            for tid, r8_c, rd in rows_t:
                for (kind, iv), val in rd.items():
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_u[td] + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_m[td] + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            ri.append(rs); cj.append(off_m[9] + tid); vl.append(1.0)
            for k, mult in h23_terms:
                ri.append(rs); cj.append(off_w + k); vl.append(mult)
            ri.extend([rs, rs]); cj.extend([off_m9fg + fid, off_z]); vl.extend([-1.0, -1.0]); rb.append(0.0); rs += 1

        # Shells
        for idx in range(len(shells)):
            for k, v in sh_rd[idx].items():
                ri.append(rs); cj.append(off_w + k); vl.append(v)
            for m in range(M):
                sv = float(sh_sm[idx, m])
                if sv != 0.0:
                    ri.append(rs); cj.append(off_al + m); vl.append(sv)
            if use_c12:
                for cid, mult in sh_c6[idx].items():
                    ri.append(rs); cj.append(off_f + cid); vl.append(float(mult))
            ri.append(rs); cj.append(off_z); vl.append(-1.0)
            rb.append(-float(sh_b0[idx])); rs += 1

        # Alive crown12(8,B,B) conservation: -(f_a + f_b + f_c) <= 0
        if use_c12:
            for ka, kb, kc in alive_triples:
                c_tr = Counter((ka, kb, kc))
                for cid, mult in c_tr.items():
                    ri.append(rs); cj.append(off_f + cid); vl.append(-float(mult))
                rb.append(0.0); rs += 1

        A_ub = csc_matrix((np.array(vl), (np.array(ri), np.array(cj))), shape=(rs, nvars))
        b_ub = np.array(rb, dtype=np.float64)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=int), np.arange(off_al, off_al + M))), shape=(1, nvars))
        b_eq = np.array([1.0], dtype=np.float64)

        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm", options={"disp": False})
        z_val = float(res.x[off_z]) if res.x is not None else float("nan")
        extra = ""
        if use_c12 and res.x is not None:
            f_vec = res.x[off_f:off_f + n_c6]
            f8_vals = [f_vec[i] for k, i in c6_id.items() if k[0] == 8]
            extra = f" | |f|_max={np.max(np.abs(f_vec)):.4f}, nnz_f={int((np.abs(f_vec)>1e-6).sum())}, max_f8={max(f8_vals):.4f}"
        print(f"  [{label}] status={res.status} z_pure={z_val:+.6f} dt={time.time()-ts:.2f}s{extra}", flush=True)
        return res

    run_lp("F0 baseline (M8<=M0[8] exact, NO crown12)", use_c12=False, f8_nonpos=False, m8_extra=0.0)
    run_lp("F0 + crown12(8,B,B) [STRICT f8<=0, ZERO d=8 hurt!!]", use_c12=True, f8_nonpos=True, m8_extra=0.0)
    run_lp("F0 + crown12(8,B,B) [FREE f8 in [-0.5,0.5]]", use_c12=True, f8_nonpos=False, m8_extra=0.0)


if __name__ == "__main__":
    main()
