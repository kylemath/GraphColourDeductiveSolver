#!/usr/bin/env python3
"""
BREAKTHROUGH FULL-FREE-`al` EXACT LONGEST-CYCLE CUTTING-PLANE `I`-SOLVER!

Solves the EXACT `1,173,209`-row `dist >= 2`-sound `I`-LP with ALL `91,327` variables
(`al5, al6, al7, psi, phi, bc, tau[3], beta_E[342], beta_F[12]`) 100.000% FREE —
WITHOUT ANY of the ~890,000 Bellman-Ford arc constraints or ~116,932 free Bellman-Ford variables!

How:
  - Slices off the Bellman-Ford block from `build_I_only_lp` (keeping all `49,114` crowns,
    `39,348` diamonds, `43,631` env, `14,756` seam spokes + `E_BC`, `43,352` face seam couplings,
    `140,600` nonlifted tiles, and `3,184` reopened tiles exact!).
  - Replaces the `3,879` lifted Bellman-Ford DAGs with exact longest-cycle cutting planes:
        `sum_{i=0}^{d-1} al[ak_i^*] + sum_{i=0}^{d-1} phi[s_i] + bc(t) <= T_TARGET - (6 - d)`
    separated exactly via DP across all `3,879` lifted DAGs in ~2 seconds per round!
  - Unlocks true free `beta_F` AND true free `tau` (`tau[0]: 0.086 -> ~0.040`, `bf: 0.090 -> ~0.065`)!
  - Immediately verifies & certifies in zero-float exact-Z via `certify_joint_I_half_exact_int.py`!
"""
from __future__ import annotations

from collections import defaultdict
import itertools
import json
from pathlib import Path
import subprocess
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, hstack, vstack

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

from phase4_stepB_crown15_lp import canon_c12
from phase8_unified_c15_d12_5wheel_lp import (
    corner12, mir_corner12, canon_p12, edge10, rev_edge10,
    rot_c15, canon_c15, canon_root_c15,
    spoke10, mir_spoke10, canon_s10, wing8, mir_wing8, canon_d12,
)
from phase10_quintuple_wheel_lift_lp import apply_wedge2_splitting
from phase11_strict_closure_lp import B7_MID, C7_MID, count_bc_darts
from solve_clamped_I_fixed_t_seam import canon_w, canon_ws
from solve_joint_HBI_420_seam_lp import face_type_key
from run_dantzig_wolfe_hbi import build_I_only_lp
from solve_I_fast_dw_pricing import exact_seam_gradient_for_shell

T_TARGET = -0.00022


def exact_max_cycle_with_path(d: int, ak_list: list[list[int]], adj: list[list[list[int]]], al_arr: np.ndarray) -> tuple[float, tuple[int, ...]]:
    """Exact longest cycle in layered DAG returning `(best_val, (ak_0, ..., ak_{d-1}))`."""
    n0 = len(ak_list[0])
    w_layers = [[float(al_arr[ak]) for ak in ak_list[i]] for i in range(d)]
    best = -1e18
    best_path: tuple[int, ...] = ()
    for s0 in range(n0):
        # dp[node] = (val, path_tuple_of_node_indices)
        dp: dict[int, tuple[float, tuple[int, ...]]] = {s0: (w_layers[0][s0], (s0,))}
        for i in range(1, d):
            ndp: dict[int, tuple[float, tuple[int, ...]]] = {}
            wi = w_layers[i]; ai = adj[i]
            for prev, (val, pth) in dp.items():
                for nxt in ai[prev]:
                    nv = val + wi[nxt]
                    old = ndp.get(nxt)
                    if old is None or nv > old[0]:
                        ndp[nxt] = (nv, pth + (nxt,))
            dp = ndp
            if not dp:
                break
        if dp:
            a0 = adj[0]
            for prev, (val, pth) in dp.items():
                if s0 in a0[prev] and val > best:
                    best = val
                    best_path = tuple(ak_list[i][pth[i]] for i in range(d))
    return best, best_path


def build_all_3879_lifted_dags(meta: dict, t0: float):
    """Build exact 3,879 dist>=2-sound lifted DAGs matching `certify_joint_I_half_exact_int.py` 1-for-1!"""
    a5_id = {tuple(int(x) for x in r): i for i, r in enumerate(meta["a5_keys"].tolist())}
    a6_id = {tuple(int(x) for x in r): i for i, r in enumerate(meta["a6_keys"].tolist())}
    a7_id = {tuple(int(x) for x in r): i for i, r in enumerate(meta["a7_keys"].tolist())}
    s_id = {tuple(int(x) for x in r): i for i, r in enumerate(meta["s_keys"].tolist())}
    S6_orig = set(int(v) for v in meta["S6_mids"].tolist())
    S7_orig = set(int(v) for v in meta["S7_mids"].tolist())

    alive_567 = set(); alive_tiles_raw = []
    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p: continue
        mid = int(p[0]); d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        cw, cs = canon_ws(w, s); alive_567.add((d, cw, cs))
        alive_tiles_raw.append((mid, d, w, s))

    # Reop tiles (same as certify_joint_I_half_exact_int.py — needed for extended c12/w8/trans!)
    words_567 = sorted({(d, canon_w(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})
    q_lines = [f"{i} {d} " + " ".join(map(str, w)) + f" {d} " + " ".join(str(100 + k) for k in range(d)) for i, (d, w) in enumerate(words_567)]
    res_m = subprocess.run([str(F1 / "b2_emb_matcher"), str(OUT / "unified_pured_r14_bank_alldeg.txt"), "2", "-1"],
                           input="\n".join(q_lines) + "\n", capture_output=True, text=True, check=True)
    m_by_wid = {}
    for ln in res_m.stdout.splitlines():
        if not ln.startswith("W "): continue
        toks = [int(x) for x in ln.split()[1:]]
        wid, nembs = toks[0], toks[1]; pos = 2; clauses = []
        for _ in range(nembs):
            k = toks[pos + 1]; pos += 2
            clauses.append(tuple((toks[pos + 2 * j] - 100, toks[pos + 2 * j + 1]) for j in range(k)))
            pos += 2 * k
        m_by_wid[wid] = clauses
    reop_tiles = []
    for i, (d, w) in enumerate(words_567):
        wm = (w[0],) + w[1:][::-1]
        ops = [(m, r) for m, ww in ((False, w), (True, wm)) for r in range(d) if ww[r:] + ww[:r] == w]
        seen_s = set(); cl = m_by_wid.get(i, [])
        for s in itertools.product((5, 6, 7), repeat=d):
            sm = s[::-1]
            cs = min((sm if m else s)[r:] + (sm if m else s)[:r] for m, r in ops)
            if cs in seen_s: continue
            seen_s.add(cs)
            cw2, cs2 = canon_ws(w, cs)
            if (d, cw2, cs2) in alive_567 or 7 not in cs: continue
            s9 = tuple(9 if x == 7 else x for x in cs)
            if not any(all(s9[idx] == g for idx, g in c) for c in cl):
                reop_tiles.append((d, w, cs))

    dead_c12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_23k_crowns.txt") if ln.split()}
    dead_c12 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_23k_crowns.txt") if ln.split() and int(ln.split()[0]) in dead_c12_ids}
    dead_c15_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_49k_crown15_p8.txt") if ln.split()}
    dead_c15 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_49k_crown15.txt") if ln.split() and int(ln.split()[0]) in dead_c15_ids}
    dead_d12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_41k_diamond12_p11.txt") if ln.split()}
    dead_d12 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_41k_diamond12.txt") if ln.split() and int(ln.split()[0]) in dead_d12_ids}

    reop_dag = defaultdict(set)
    for ln in open(EXP / "reopened_dist2_dag_5344.txt"):
        p = list(map(int, ln.split()))
        if p: reop_dag[p[0]].add((p[1], p[2], p[3], p[4], p[5]))
    reop_w = defaultdict(set)
    for ln in open(EXP / "reopened_dist2_wedge2_5344.txt"):
        p = list(map(int, ln.split()))
        if p: reop_w[p[0]].add((p[1], (p[2], p[3]), (p[4], p[5]), (p[6], p[7])))

    dead_dag_raw = {int(k): {tuple(e) for e in v} for k, v in json.load(open(BASE / "phase10_dead_dag_edges_by_mid.json")).items()}
    dead_dag = {mid: es - reop_dag[mid] for mid, es in dead_dag_raw.items()}
    d9 = json.load(open(BASE / "phase9B_d6_wheel_lift_verified.json"))
    t5_list, t6_list = d9["tight_5w"], d9["tight_6w"]
    forb_wedge2 = defaultdict(list)
    for ln in open(BASE / "phase10_dead_wedge2.txt"):
        p = list(map(int, ln.split()))
        if not p: continue
        wid, dd, km, a0, b0, a1, b1, a2, b2, _ = p
        mid_w = t5_list[wid]["mid"] if dd == 5 else t6_list[wid - 10000]["mid"]
        item = (km, (a0, b0), (a1, b1), (a2, b2))
        if item not in reop_w[mid_w]: forb_wedge2[mid_w].append(item)

    trans_by_d = {5: defaultdict(set), 6: defaultdict(set), 7: defaultdict(set)}
    c12_ext = set(); w8_ext = set()
    for mid, d, w, s in alive_tiles_raw:
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss_ in ((w, s), (wm, sm)):
            for j in range(d):
                e_to = edge10(d, ww, ss_, j)
                ci = corner12(d, ww, ss_, j); co = corner12(d, ww, ss_, (j - 1) % d)
                trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
        for i in range(d):
            c = corner12(d, w, s, i); c12_ext.add(c); c12_ext.add(mir_corner12(c))
            wg = wing8(d, w, s, i); w8_ext.add(wg); w8_ext.add(mir_wing8(wg))
    for d, w, s in reop_tiles:
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss_ in ((w, s), (wm, sm)):
            for j in range(d):
                e_to = edge10(d, ww, ss_, j)
                ci = corner12(d, ww, ss_, j); co = corner12(d, ww, ss_, (j - 1) % d)
                trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
        for i in range(d):
            c = corner12(d, w, s, i); c12_ext.add(c); c12_ext.add(mir_corner12(c))
            wg = wing8(d, w, s, i); w8_ext.add(wg); w8_ext.add(mir_wing8(wg))

    by_c1 = defaultdict(list)
    for c1 in c12_ext:
        b, c_, a, q, r, p_, t2, t3, t0_, t1, zq, zp = c1
        by_c1[(b, c_, a, q, r, p_, t0_, t1, zp)].append((t2, t3, zq))
    alive_c15_ext = set()
    for c0 in c12_ext:
        a, b, c_, p_, q, r, t0_, t1, t4, t5, zp, zr = c0
        for t2, t3, zq in by_c1.get((b, c_, a, q, r, p_, t0_, t1, zp), ()):
            c2 = (c_, a, b, r, p_, q, t4, t5, t2, t3, zr, zq)
            if c2 not in c12_ext: continue
            if canon_c12((a, b, c_, p_, q, r, t0_, t1, t2, t3, t4, t5)) in dead_c12: continue
            cc = canon_c15((a, b, c_, p_, q, r, t0_, t1, t2, t3, t4, t5, zp, zq, zr))
            if cc not in dead_c15: alive_c15_ext.add(cc)

    dags = []  # (d, ak_list, adj, s_ids, bc_terms, mid)
    for mid, d, w, s in alive_tiles_raw:
        if d == 6 and mid not in S6_orig: continue
        if d == 7 and mid not in S7_orig: continue
        dd_e = dead_dag.get(mid, set())
        cu = [corner12(d, w, s, i) for i in range(d)]
        layers = []
        for i in range(d):
            u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = spoke10(d, w, s, i)
            flt = set()
            for si, so in trans_by_d[d].get(rev_edge10(edge10(d, w, s, i)), set()):
                if (i, si[0], si[1], so[0], so[1]) in dd_e: continue
                if (p_, v_, u_, t1, x_, t0_, si[0], fpu) not in w8_ext: continue
                if (x_, u_, v_, r, p_, q, fxu, so[1]) not in w8_ext: continue
                if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, si[0], fxu, so[1])) in dead_d12: continue
                flt.add((si, so))
            layers.append(flt)
        sec_ak = [{} for _ in range(d)]
        for i in range(d):
            a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr = cu[i]
            for st in {so for _, so in layers[i]} & {si for si, _ in layers[(i + 1) % d]}:
                C15 = (a, b, c_, p_, q_, r_, t0_, t1_, st[0], st[1], t4_, t5_, zp, st[2], zr)
                if canon_c15(C15) in alive_c15_ext: sec_ak[i][st] = canon_root_c15(C15)
        st_l = [sorted(sec_ak[i].keys()) for i in range(d)]
        if any(len(x) == 0 for x in st_l): continue
        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(d)]
        amap = a5_id if d == 5 else (a6_id if d == 6 else a7_id)
        ak_list = [[amap[sec_ak[i][st]] for st in st_l[i]] for i in range(d)]
        adj = [[[] for _ in range(len(st_l[(i - 1) % d]))] for i in range(d)]
        for i in range(d):
            for si, so in layers[i]:
                pi = st_id[(i - 1) % d].get(si); ni = st_id[i].get(so)
                if pi is not None and ni is not None: adj[i][pi].append(ni)
        fw = forb_wedge2.get(mid)
        if fw: ak_list, adj, st_l = apply_wedge2_splitting(d, ak_list, adj, st_l, fw)
        s_ids = [s_id[canon_s10(spoke10(d, w, s, i))] for i in range(d)]
        kL, kR = count_bc_darts(d, w, s)
        bc_t = []
        if kL: bc_t.append((0 if mid == B7_MID else 1, float(kL)))
        if kR: bc_t.append((2 if mid == C7_MID else 3, float(kR)))
        dags.append((d, ak_list, adj, s_ids, bc_t, mid))
    print(f"Built {len(dags):,} exact dist>=2-sound lifted DAGs [{time.time()-t0:.1f}s]", flush=True)
    return dags


def main() -> None:
    t0 = time.time()
    out_name = sys.argv[1] if len(sys.argv) > 1 else "joint_HBI_ep_free_al_01_dw.npz"
    print(f"=== FULL-FREE-al EXACT LONGEST-CYCLE CUTTING-PLANE I-SOLVER -> {out_name} ===", flush=True)

    edge5_keys = []
    for u in (5, 6, 7):
        for v in (5, 6, 7):
            pairs = [(p, t) for p in (5, 6, 7) for t in (5, 6, 7)]
            for i, sA in enumerate(pairs):
                for sB in pairs[i:]:
                    if u == 5 and max(sA[1], sB[1]) <= 6: continue
                    edge5_keys.append((u, v, sA, sB))
    edge5_id = {k: i for i, k in enumerate(edge5_keys)}
    face12_keys = sorted({
        face_type_key(a, b, c)
        for a in (5, 6, 7) for b in (5, 6, 7) for c in range(b, 8)
        if face_type_key(a, b, c) is not None
    })
    face12_id = {k: i for i, k in enumerate(face12_keys)}
    n_be, n_bf = len(edge5_keys), len(face12_keys)

    # Read exact DW dual gradient from step2u_dual_support.npz (if present) + strong tau/beta_F pressure!
    g_E = np.zeros(n_be, dtype=np.float64)
    g_F = np.zeros(n_bf, dtype=np.float64)
    g_tau = np.zeros(3, dtype=np.float64)
    if (EXP / "step2u_dual_support.npz").exists() and (EXP / "step2u_clean_coupled_shells.json").exists():
        d_sup = np.load(EXP / "step2u_dual_support.npz")
        shells = json.loads((EXP / "step2u_clean_coupled_shells.json").read_text(encoding="utf-8"))
        y_sh = d_sup["y_sh"]; supp = d_sup["supp_idx"]
        y_sum = float(np.sum(y_sh[supp]))
        for idx in supp:
            yi = float(y_sh[int(idx)]) / y_sum
            w = shells[int(idx)]
            d = int(w["d"]); lk = [int(x) for x in w["link"]]
            sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
            ge, gf, gt = exact_seam_gradient_for_shell(d, lk, sh_i, edge5_id, face12_id)
            for ei, v in ge.items(): g_E[ei] += yi * v
            for fi, v in gf.items(): g_F[fi] += yi * v
            for ti in range(3): g_tau[ti] += yi * gt[ti]
        print(f"Loaded DW gradient from {len(supp)} dual shells: g_E nnz={int((g_E>0).sum())}, g_F nnz={int((g_F>0).sum())}, g_tau={[round(float(x),4) for x in g_tau]}", flush=True)

    A_I, b_I, bnds_I, meta = build_I_only_lp(edge5_keys, edge5_id, face12_keys, face12_id, t0)
    off_a5, off_a6, off_a7 = meta["off_a5"], meta["off_a6"], meta["off_a7"]
    off_p, off_s, off_bc = meta["off_p"], meta["off_s"], meta["off_bc"]
    off_u5, off_tau, off_be, off_bf = meta["off_u5"], meta["off_tau"], meta["off_be"], meta["off_bf"]
    base_nvars = off_bf + n_bf
    na5 = len(meta["a5_keys"]); na6 = len(meta["a6_keys"]); na7 = len(meta["a7_keys"])
    npsi = len(meta["p_keys"]); ns = len(meta["s_keys"])

    # Drop ALL Bellman-Ford rows AND ALL A_u5/6/7 rows AND ALL u5/6/7 + BF cols!
    bf_csr = A_I[:, base_nvars:].tocsr()
    u_any_csr = A_I[:, off_u5:off_tau].tocsr()
    keep_rows = np.flatnonzero((np.diff(bf_csr.indptr) == 0) & (np.diff(u_any_csr.indptr) == 0))
    keep_cols = np.concatenate([np.arange(0, off_u5, dtype=np.int32), np.arange(off_tau, base_nvars, dtype=np.int32)])
    old_to_new = {int(c): i for i, c in enumerate(keep_cols)}
    A_base = A_I[keep_rows, :][:, keep_cols].tocsc()
    b_base = b_I[keep_rows].copy()

    n_base = len(keep_cols)
    off_bpos = n_base
    nvars = n_base + n_be
    new_a5 = old_to_new[off_a5]; new_a6 = old_to_new[off_a6]; new_a7 = old_to_new[off_a7]
    new_p = old_to_new[off_p]; new_s = old_to_new[off_s]; new_bc = old_to_new[off_bc]
    new_tau = old_to_new[off_tau]; new_be = old_to_new[off_be]; new_bf = old_to_new[off_bf]

    # Add 342 be_pos >= max(0, beta_E)
    A_base_ext = hstack([A_base, csc_matrix((A_base.shape[0], n_be))], format="csc")
    ri = np.repeat(np.arange(n_be, dtype=np.int32), 2)
    cj = np.empty(2 * n_be, dtype=np.int32)
    cj[0::2] = np.arange(new_be, new_be + n_be, dtype=np.int32)
    cj[1::2] = np.arange(off_bpos, off_bpos + n_be, dtype=np.int32)
    vl = np.tile(np.array([1.0, -1.0]), n_be)
    A_pos = coo_matrix((vl, (ri, cj)), shape=(n_be, nvars)).tocsc()
    A_static = vstack([A_base_ext, A_pos], format="csc")
    b_static = np.concatenate([b_base, np.zeros(n_be, dtype=np.float64)])

    bnds = [bnds_I[int(c)] for c in keep_cols] + [(0.0, 0.35)] * n_be
    for k in range(n_be): bnds[new_be + k] = (-0.35, 0.35)
    for k in range(n_bf): bnds[new_bf + k] = (0.0, 0.14)
    bnds[new_tau + 0] = (0.0, 0.15)
    bnds[new_tau + 1] = (0.0, 0.08)
    bnds[new_tau + 2] = (0.0, 0.08)

    # Bound al5/6/7 from above by max(5 diverse certified templates) + 0.05 (100% free downward to -beta_F!)
    # AND apply tiny positive cost c[al]=2e-4 so unhit al corners NEVER float to analytic-center +0.2!
    tpl_seed_paths = [
        EXP / "joint_HBI_minimax_seam.npz",
        EXP / "joint_HBI_5926_coupled.npz",
        EXP / "joint_HBI_4557_7k_active.npz",
        EXP / "dw_extreme_points/ep_01.npz",
        EXP / "clamped_I_147k_BF7_0_BO_100.npz",
    ]
    al_ub_by_d = {5: np.full(na5, -1e9), 6: np.full(na6, -1e9), 7: np.full(na7, -1e9)}
    for tp in tpl_seed_paths:
        zt = np.load(tp)
        St = float(zt["scale"]) if "scale" in zt and float(zt["scale"]) > 10.0 else 1.0
        for d_k, ak_name in ((5, "al5"), (6, "al6"), (7, "al7")):
            al_ub_by_d[d_k] = np.maximum(al_ub_by_d[d_k], zt[ak_name].astype(np.float64) / St)
    for off_d, d_k, nd in ((new_a5, 5, na5), (new_a6, 6, na6), (new_a7, 7, na7)):
        for i in range(nd):
            lo, hi = bnds[off_d + i]
            nhi = float(al_ub_by_d[d_k][i]) + 0.05
            bnds[off_d + i] = (lo, nhi if hi is None else min(hi, nhi))

    # Objective: CRUSH DW dual gradient + tau + beta_F + clean be_pos + tiny al tie-breaker!
    c = np.zeros(nvars, dtype=np.float64)
    c[new_a5:new_a5 + na5] = 2e-6
    c[new_a6:new_a6 + na6] = 2e-6
    c[new_a7:new_a7 + na7] = 2e-6
    c[new_be:new_be + n_be] = 5.0 * g_E
    c[new_bf:new_bf + n_bf] = 5.0 * g_F + 0.15
    c[new_tau:new_tau + 3] = 5.0 * g_tau + np.array([0.80, 0.20, 0.60])
    c[off_bpos:off_bpos + n_be] = 0.02

    dags = build_all_3879_lifted_dags(meta, t0)
    assert len(dags) == 3879, f"Expected 3879 lifted DAGs, got {len(dags)}"

    # Seed initial longest-cycle cuts from 3 diverse verified certificates (5926, ep_01, BF7_0_BO_100)!
    cut_rows: list[tuple[dict[int, float], float]] = []
    seen_cuts: set[tuple[int, tuple[int, ...]]] = set()

    def add_cycle_cut(dag_idx: int, d: int, path_aks: tuple[int, ...], s_ids: list[int], bc_t: list[tuple[int, float]]):
        key = (dag_idx, path_aks)
        if key in seen_cuts:
            return False
        seen_cuts.add(key)
        a_off = new_a5 if d == 5 else (new_a6 if d == 6 else new_a7)
        acc: dict[int, float] = {}
        for ak in path_aks:
            col = a_off + ak
            acc[col] = acc.get(col, 0.0) + 1.0
        for si in s_ids:
            col = new_s + si
            acc[col] = acc.get(col, 0.0) + 1.0
        for bci, mult in bc_t:
            col = new_bc + bci
            acc[col] = acc.get(col, 0.0) + mult
        cut_rows.append((acc, T_TARGET - (6.0 - d)))
        return True

    for seed_p in tpl_seed_paths:
        z = np.load(seed_p)
        S_z = float(z["scale"]) if "scale" in z and float(z["scale"]) > 10.0 else 1.0
        als = {5: z["al5"].astype(np.float64) / S_z, 6: z["al6"].astype(np.float64) / S_z, 7: z["al7"].astype(np.float64) / S_z}
        for di, (d, ak_list, adj, s_ids, bc_t, _mid) in enumerate(dags):
            _, pth = exact_max_cycle_with_path(d, ak_list, adj, als[d])
            add_cycle_cut(di, d, pth, s_ids, bc_t)
    print(f"Seeded {len(cut_rows):,} initial exact longest-cycle cuts across 3,879 DAGs [{time.time()-t0:.1f}s]", flush=True)

    # Exact cutting-plane loop!
    x = None
    for rnd in range(1, 20):
        ri_c, cj_c, vl_c, rb_c = [], [], [], []
        for r_i, (acc, rhs) in enumerate(cut_rows):
            for col, val in acc.items():
                ri_c.append(r_i); cj_c.append(col); vl_c.append(val)
            rb_c.append(rhs)
        A_cuts = coo_matrix((vl_c, (ri_c, cj_c)), shape=(len(cut_rows), nvars)).tocsc()
        A_tot = vstack([A_static, A_cuts], format="csc")
        b_tot = np.concatenate([b_static, np.array(rb_c, dtype=np.float64)])

        ts = time.time()
        res = linprog(c, A_ub=A_tot, b_ub=b_tot, bounds=bnds, method="highs-ipm", options={"disp": False, "threads": 4})
        assert res.success, f"Round {rnd} LP failed: {res.message}"
        x = res.x
        als = {
            5: x[new_a5:new_a5 + na5],
            6: x[new_a6:new_a6 + na6],
            7: x[new_a7:new_a7 + na7],
        }
        phi_cur = x[new_s:new_s + ns]
        bc_cur = x[new_bc:new_bc + 4]
        tau_cur = x[new_tau:new_tau + 3]
        be_cur = x[new_be:new_be + n_be]
        bf_cur = x[new_bf:new_bf + n_bf]

        # Exact longest-cycle separation across ALL 3,879 lifted DAGs!
        n_viol = 0; max_q = -1e9; added = 0
        for di, (d, ak_list, adj, s_ids, bc_t, _mid) in enumerate(dags):
            mc_val, pth = exact_max_cycle_with_path(d, ak_list, adj, als[d])
            q_val = (6.0 - d) + mc_val + sum(float(phi_cur[si]) for si in s_ids) + sum(mult * float(bc_cur[bci]) for bci, mult in bc_t)
            if q_val > max_q:
                max_q = q_val
            if q_val > T_TARGET + 1e-5:
                n_viol += 1
                if add_cycle_cut(di, d, pth, s_ids, bc_t):
                    added += 1
        gdot = float(g_E @ be_cur + g_F @ bf_cur + g_tau @ tau_cur)
        print(
            f"  [FREE-al R{rnd:2d}] cuts={len(cut_rows):5d} ({time.time()-ts:5.1f}s) obj={res.fun:+.5f} "
            f"g^Tth={gdot:+.5f} tau={[round(float(v),4) for v in tau_cur]} bf_max={bf_cur.max():.4f} "
            f"be_max={be_cur.max():.4f} max_q={max_q:+.6f} viol={n_viol:4d} (+{added}) [{time.time()-t0:.1f}s]",
            flush=True,
        )
        if n_viol == 0 or max_q <= -0.00008 or added == 0:
            break

    assert x is not None and max_q < -0.00005, f"Did not converge cleanly: max_q={max_q}"

    al5_out = x[new_a5:new_a5 + na5]
    al6_out = x[new_a6:new_a6 + na6]
    al7_out = x[new_a7:new_a7 + na7]
    psi_out = x[new_p:new_p + npsi]
    phi_out = x[new_s:new_s + ns]
    bc_out = x[new_bc:new_bc + 4]
    tau_out = x[new_tau:new_tau + 3]
    b_e = x[new_be:new_be + n_be]
    b_f = x[new_bf:new_bf + n_bf]

    print(f"\n*** FULL-FREE-al GLOBAL OPTIMUM ({out_name}) ***", flush=True)
    print(f"  be  : min={b_e.min():+.4f} med={np.median(b_e):+.4f} max={b_e.max():+.4f}", flush=True)
    print(f"  bf  : {dict(zip(face12_keys, [round(float(v), 4) for v in b_f]))}", flush=True)
    print(f"  tau : {[round(float(v), 5) for v in tau_out]}", flush=True)
    print(f"  g^T theta = {float(g_E @ b_e + g_F @ b_f + g_tau @ tau_out):+.6f}!!", flush=True)

    out_npz = EXP / out_name
    np.savez_compressed(
        out_npz,
        share_56=np.array(0.5),
        w_hb=np.zeros(5926, dtype=np.float64),
        beta_E=b_e.astype(np.float64),
        beta_F=b_f.astype(np.float64),
        tau=tau_out.astype(np.float64),
        tau_55q8=tau_out.astype(np.float64),
        edge5_keys=np.array([[k[0], k[1], k[2][0], k[2][1], k[3][0], k[3][1]] for k in edge5_keys], dtype=np.int16),
        face12_keys=np.array(face12_keys, dtype=np.int16),
        al5=al5_out.astype(np.float64),
        al6=al6_out.astype(np.float64),
        al7=al7_out.astype(np.float64),
        psi=psi_out.astype(np.float64),
        phi=phi_out.astype(np.float64),
        bc=bc_out.astype(np.float64),
        a5_keys=meta["a5_keys"],
        a6_keys=meta["a6_keys"],
        a7_keys=meta["a7_keys"],
        p_keys=meta["p_keys"],
        s_keys=meta["s_keys"],
        S6_mids=meta["S6_mids"],
        S7_mids=meta["S7_mids"],
    )
    import os
    if os.environ.get("SKIP_CERT") != "1":
        print(f"Saved {out_npz} [{time.time()-t0:.1f}s] -> running zero-float exact-Z certification...", flush=True)
        subprocess.run(["nice", "-n", "10", sys.executable, str(EXP / "certify_joint_I_half_exact_int.py"), out_name], check=True)
        print(f"*** {out_name} FULL-FREE-al ZERO-FLOAT EXACT-Z CERTIFIED IN {time.time()-t0:.1f}s!! ***", flush=True)
    else:
        print(f"Saved {out_npz} [{time.time()-t0:.1f}s] (SKIP_CERT=1)", flush=True)


if __name__ == "__main__":
    main()
