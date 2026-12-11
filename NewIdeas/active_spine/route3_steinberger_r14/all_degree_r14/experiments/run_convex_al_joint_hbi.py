#!/usr/bin/env python3
"""
DIRECTION 1+2 ACCELERATOR: Convex-al + Free-(psi, beta_F, tau, phi, bc, beta_E, w_HB) Joint (76k+ H U B) + (147k I) LP!

Stage 1 (~25s): Pure Master DW LP over tightened extreme points in `experiments/dw_extreme_points/`.
Stage 2 (~4 min, if Stage 1 z* > 0): Keeps ONLY the lifted wheel-DAG potentials `(al5, al6, al7)` inside the
convex hull of all certified extreme points (eliminating all ~800k Bellman-Ford DAG rows via convexity of max-cycle!),
while simultaneously optimizing ALL remaining variables:
  - `w_HB[K=4,557]`, `beta_E[342]`, `beta_F[12]`, `tau[3]`,
  - `psi[npsi]` (ALL non-lifted face potentials + `c15` + `env5/6/7` + `B_F7 >= 0`),
  - `phi[15,620]` (ALL spoke potentials + `d12` + `14,768` seam spoke + `E_BC` constraints), `bc[4]`.
Whenever `z* == 0.000000`, saves `experiments/joint_HBI_4557_dw_coupled.npz` for instant 12s exact-Z certification!
"""
from __future__ import annotations

from collections import defaultdict
import itertools
import json
from pathlib import Path
import pickle
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
EP_DIR = EXP / "dw_extreme_points"

sys.path.insert(0, str(EXP))
from run_dantzig_wolfe_hbi import (
    lp, face_type_key, edge5_key_from_s10, edge5_key_from_B_link, phi_rsst8,
    canon_c12, corner12, mir_corner12, canon_p12, edge10, rev_edge10,
    rot_c15, canon_c15, canon_root_c15, spoke10, mir_spoke10, canon_s10,
    wing8, mir_wing8, canon_d12, apply_wedge2_splitting,
    build_airtight_hb_basis_4557, build_static_5g_envelope,
    B7_MID, C7_MID, E_BC, REV_E_BC, count_bc_darts, canon_w, canon_ws, CAP_5G, SHARE_56, SEAM_CUSHION,
)


def main():
    t0 = time.time()
    extra_shells_path = Path(sys.argv[1]) if len(sys.argv) > 1 else None

    edge5_keys = []
    for u in (5, 6, 7):
        for v in (5, 6, 7):
            pairs = [(p, t) for p in (5, 6, 7) for t in (5, 6, 7)]
            for i, sA in enumerate(pairs):
                for sB in pairs[i:]:
                    if u == 5 and max(sA[1], sB[1]) <= 6:
                        continue
                    edge5_keys.append((u, v, sA, sB))
    edge5_id = {k: i for i, k in enumerate(edge5_keys)}
    face12_keys = sorted({
        face_type_key(a, b, c)
        for a in (5, 6, 7) for b in (5, 6, 7) for c in range(b, 8)
        if face_type_key(a, b, c) is not None
    })
    face12_id = {k: i for i, k in enumerate(face12_keys)}
    n_be, n_bf = len(edge5_keys), len(face12_keys)
    n_th = n_be + n_bf + 3

    d0 = np.load(OUT / "clamped_I_coupled_exact_int.npz")
    a5_keys, a6_keys, a7_keys, p_keys, s_keys_arr = (
        d0["a5_keys"], d0["a6_keys"], d0["a7_keys"], d0["p_keys"], d0["s_keys"]
    )
    a5_id = {tuple(int(x) for x in k): i for i, k in enumerate(a5_keys)}
    a6_id = {tuple(int(x) for x in k): i for i, k in enumerate(a6_keys)}
    a7_id = {tuple(int(x) for x in k): i for i, k in enumerate(a7_keys)}
    p_id = {tuple(int(x) for x in k): i for i, k in enumerate(p_keys)}
    s10_keys = [tuple(int(x) for x in k) for k in s_keys_arr]
    s10_id = {k: i for i, k in enumerate(s10_keys)}
    S6_orig = set(int(v) for v in d0["S6_mids"].tolist())
    S7_orig = set(int(v) for v in d0["S7_mids"].tolist())
    ns, npsi = len(s10_keys), len(p_keys)

    def compute_tight_be_bf(al5, al6, al7, psi, phi, bc):
        be = np.full(n_be, -1.5, dtype=float)
        for i, sk in enumerate(s10_keys):
            if sk[1] == 5 and max(sk[4], sk[5]) <= 6:
                continue
            ek_id = edge5_id[edge5_key_from_s10(sk)]
            r8 = phi_rsst8(sk)
            be[ek_id] = max(be[ek_id], r8 - float(phi[i]))
            for s_o in (sk, (sk[0], sk[1], sk[3], sk[2], sk[5], sk[4], sk[7], sk[6], sk[9], sk[8])):
                e10 = (s_o[0], s_o[1], s_o[2], s_o[3], s_o[4], s_o[5], s_o[6], s_o[7],
                       s_o[8] if s_o[2] == 5 else 0, s_o[9] if s_o[3] == 5 else 0)
                if e10 in E_BC:
                    for bi in (0, 1):
                        be[ek_id] = max(be[ek_id], r8 - float(phi[i]) - float(bc[bi]))
                    break
                if e10 in REV_E_BC:
                    for bi in (2, 3):
                        be[ek_id] = max(be[ek_id], r8 - float(phi[i]) - float(bc[bi]))
                    break
        be = np.maximum(-0.80, be + 1e-5)
        bf = np.zeros(n_bf, dtype=float)
        all_f = np.concatenate([al5, al6, al7, psi])
        for cf, k in enumerate(list(a5_keys) + list(a6_keys) + list(a7_keys) + list(p_keys)):
            fk = face_type_key(int(k[0]), int(k[1]), int(k[2]))
            if fk is not None:
                bf[face12_id[fk]] = max(bf[face12_id[fk]], -float(all_f[cf]))
        bf = bf + 1e-5
        bf_al = np.zeros(n_bf, dtype=float)
        all_al = np.concatenate([al5, al6, al7])
        for cf, k in enumerate(list(a5_keys) + list(a6_keys) + list(a7_keys)):
            fk = face_type_key(int(k[0]), int(k[1]), int(k[2]))
            if fk is not None:
                bf_al[face12_id[fk]] = max(bf_al[face12_id[fk]], -float(all_al[cf]))
        return be, bf, bf_al

    eps = []
    S0 = float(d0["scale"])
    al5_0 = d0["al5"].astype(float) / S0
    al6_0 = d0["al6"].astype(float) / S0
    al7_0 = d0["al7"].astype(float) / S0
    psi_0 = d0["psi"].astype(float) / S0
    phi_0 = d0["phi"].astype(float) / S0
    bc_0 = d0["bc"].astype(float) / S0
    tau_0 = np.asarray(d0["tau_55q8"], dtype=float).reshape(-1) / S0
    be_0, bf_0, bf_al_0 = compute_tight_be_bf(al5_0, al6_0, al7_0, psi_0, phi_0, bc_0)
    eps.append({
        "name": "ep_00", "al5": al5_0, "al6": al6_0, "al7": al7_0, "psi": psi_0,
        "phi": phi_0, "bc": bc_0, "tau": tau_0, "be": be_0, "bf": bf_0, "bf_al": bf_al_0,
        "theta": np.concatenate([be_0, bf_0, tau_0]),
    })
    for ep_p in sorted(EP_DIR.glob("ep_*.npz")):
        z = np.load(ep_p)
        al5, al6, al7, psi, phi, bc, tau = [z[k].astype(float) for k in ("al5", "al6", "al7", "psi", "phi", "bc", "tau")]
        tau = tau.reshape(-1)
        be, bf, bf_al = compute_tight_be_bf(al5, al6, al7, psi, phi, bc)
        eps.append({
            "name": ep_p.stem, "al5": al5, "al6": al6, "al7": al7, "psi": psi,
            "phi": phi, "bc": bc, "tau": tau, "be": be, "bf": bf, "bf_al": bf_al,
            "theta": np.concatenate([be, bf, tau]),
        })
    M = len(eps)
    for e in eps:
        nm = e["name"]
        print(
            f"EP [{nm:12s}]: be_med={np.median(e['be']):+.4f} q75={np.percentile(e['be'],75):+.4f} "
            f"| bf_max={e['bf'].max():.4f} (al_only={e['bf_al'].max():.4f}) "
            f"| tau={np.round(e['tau'],4).tolist()}",
            flush=True,
        )

    hb_basis, hb_w0, _, _ = build_airtight_hb_basis_4557()
    K = len(hb_basis)
    hb_unit = lp.expand_basis_unit_rules(hb_basis)
    env_k, grid_rows = build_static_5g_envelope(hb_basis, hb_unit)
    n_env = len(env_k)
    shells = json.loads((EXP / "hb_airtight_4557_shells.json").read_text(encoding="utf-8"))
    vec_rows = pickle.loads((EXP / "hb_airtight_4557_vec_cache.pkl").read_bytes())

    if extra_shells_path is not None and extra_shells_path.exists():
        ext_sh = json.loads(extra_shells_path.read_text(encoding="utf-8"))
        print(f"Vectorizing {len(ext_sh):,} extra shells from {extra_shells_path}...", flush=True)
        for w in ext_sh:
            rd, b0 = lp.vectorize_witness_shell(w["d"], w["link"], w["witness_shell"], hb_unit)
            shells.append(w)
            vec_rows.append((rd, b0))

    sh_parsed = []
    for w, (rd, b0) in zip(shells, vec_rows):
        d = int(w["d"])
        lk = [int(x) for x in w["link"]]
        hard = 0.0 if d <= 9 else -0.05
        th_d = defaultdict(float)
        if d <= 7 and max(lk) >= 8:
            sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
            ic = [i for i in range(d) if lk[(i - 1) % d] <= 7 and lk[i] <= 7 and lk[(i + 1) % d] <= 7]
            S_set = set()
            for i in ic:
                ov = [100 + (i - 1) % d, 100 + i] + (
                    [200 + 3 * i] if lk[i] == 6 else ([200 + 3 * i, 200 + 3 * i + 1] if lk[i] == 7 else [])
                )
                if all(sh_i.get(vc, 9) <= 7 for vc in ov):
                    S_set.add(i)
            if S_set:
                for j in S_set:
                    th_d[edge5_id[edge5_key_from_B_link(d, lk, j)]] += 1.0
                for i in range(d):
                    j = (i + 1) % d
                    in_i, in_j = (i in S_set), (j in S_set)
                    if not in_i and not in_j:
                        continue
                    di, dj = lk[i], lk[j]
                    if in_i and in_j:
                        for fk in (face_type_key(di, d, dj), face_type_key(dj, d, di)):
                            if fk is not None:
                                th_d[n_be + face12_id[fk]] += 1.0
                    else:
                        jv, jw = (i, j) if in_i else (j, i)
                        v_deg, w_deg = lk[jv], lk[jw]
                        if d == 5 and w_deg == 5 and lk[(2 * jw - jv) % d] >= 8:
                            th_d[n_be + n_bf + (v_deg - 5)] += 1.0
                        share = 0.5 if d == w_deg else (0.0 if d == 7 else (1.0 if w_deg == 7 else SHARE_56))
                        if share > 0.0:
                            fk = face_type_key(v_deg, d, w_deg)
                            if fk is not None:
                                th_d[n_be + face12_id[fk]] += share
        cush = SEAM_CUSHION if th_d else 0.0
        sh_parsed.append((rd, dict(th_d), hard - cush - b0))

    # === STAGE 1: 25-SECOND MASTER DW LP ===
    off_th = K
    off_al = off_th + n_th
    off_z = off_al + M
    off_u = off_z + 1
    nvars = off_u + n_env
    ri, cj, vl, rb = [], [], [], []
    row = 0
    for rd, th_d, rhs in sh_parsed:
        for k, v in rd.items():
            ri.append(row); cj.append(k); vl.append(v)
        for j, v in th_d.items():
            ri.append(row); cj.append(off_th + j); vl.append(v)
        ri.append(row); cj.append(off_z); vl.append(-1.0); rb.append(rhs); row += 1
    for i, k in enumerate(env_k):
        ri.extend([row, row]); cj.extend([k, off_u + i]); vl.extend([1.0, -1.0]); rb.append(0.0); row += 1
    for rd in grid_rows:
        for (kind, idx_v), val in rd.items():
            ri.append(row); cj.append(idx_v if kind == "w" else (off_u + idx_v)); vl.append(val)
        ri.append(row); cj.append(off_z); vl.append(-1.0); rb.append(CAP_5G); row += 1
    r_coup0 = row
    for j in range(n_th):
        ri.append(row); cj.append(off_th + j); vl.append(-1.0)
        for m in range(M):
            v = float(eps[m]["theta"][j])
            if abs(v) > 1e-15:
                ri.append(row); cj.append(off_al + m); vl.append(v)
        rb.append(0.0); row += 1
    A_ub = csc_matrix((vl, (ri, cj)), shape=(row, nvars))
    b_ub = np.array(rb, dtype=float)
    A_eq = csc_matrix(([1.0] * M, ([0] * M, [off_al + m for m in range(M)])), shape=(1, nvars))
    b_eq = np.array([1.0])
    bnds = (
        [(float(hb_w0[k]) - 0.50, float(hb_w0[k]) + 0.50) for k in range(K)]
        + [(-1.50, 1.50)] * n_be + [(0.0, 0.25)] * n_bf + [(0.0, 0.20), (0.0, 0.15), (0.0, 0.15)]
        + [(0.0, 1.0)] * M + [(0.0, None)] + [(0.0, None)] * n_env
    )
    c = np.zeros(nvars); c[off_z] = 1.0
    ts = time.time()
    res1 = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm")
    assert res1.success, f"Stage 1 failed: {res1.message}"
    z1 = float(res1.x[off_z])
    al1 = np.maximum(0.0, res1.x[off_al:off_z]); al1 /= al1.sum()
    lam1 = np.maximum(0.0, -np.asarray(res1.ineqlin.marginals[r_coup0:r_coup0 + n_th], dtype=float))
    print(
        f"\n[STAGE 1 MASTER DW (M={M}, {len(sh_parsed):,} shells)] z* = {z1:+.6f} ({time.time()-ts:.1f}s) | "
        f"alpha={np.round(al1,4).tolist()} | lam_sum={lam1.sum():.4f} "
        f"(E={lam1[:n_be].sum():.4f}, F={lam1[n_be:n_be+n_bf].sum():.4f}, tau={lam1[n_be+n_bf:].sum():.4f})",
        flush=True,
    )

    if z1 < 1e-6:
        out_p = EXP / "joint_HBI_4557_dw_coupled.npz"
        np.savez_compressed(
            out_p,
            w_hb=res1.x[:K],
            beta_E=res1.x[off_th:off_th + n_be],
            beta_F=res1.x[off_th + n_be:off_th + n_be + n_bf],
            tau=res1.x[off_th + n_be + n_bf:off_al],
            al5=sum(al1[m] * eps[m]["al5"] for m in range(M)),
            al6=sum(al1[m] * eps[m]["al6"] for m in range(M)),
            al7=sum(al1[m] * eps[m]["al7"] for m in range(M)),
            psi=sum(al1[m] * eps[m]["psi"] for m in range(M)),
            phi=sum(al1[m] * eps[m]["phi"] for m in range(M)),
            bc=sum(al1[m] * eps[m]["bc"] for m in range(M)),
            a5_keys=a5_keys, a6_keys=a6_keys, a7_keys=a7_keys, p_keys=p_keys, s_keys=s_keys_arr,
            S6_mids=d0["S6_mids"], S7_mids=d0["S7_mids"],
            edge5_keys=d0["edge5_keys"], face12_keys=d0["face12_keys"],
        )
        print(f"!!! STAGE 1 INSTANT CONVERGENCE!! SAVED {out_p} !!!", flush=True)
        return

    # === STAGE 2: CONVEX-AL + FREE-(psi, beta_F, tau, phi, bc, beta_E, w_HB) JOINT 76k + 147k LP ===
    print("\n[STAGE 2] Building CONVEX-AL + FREE-(psi, beta_F, tau, phi, bc, beta_E, w_HB) JOINT LP...", flush=True)
    alive_567 = set(); alive_tiles_raw = []
    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p: continue
        mid = int(p[0]); d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        alive_567.add((d, *canon_ws(w, s))); alive_tiles_raw.append((mid, d, w, s))

    words = sorted({(d, canon_w(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})
    m_all = lp.query_matcher_stage(
        OUT / "unified_pured_r14_bank_alldeg.txt",
        [(i, d, list(w), [100 + k for k in range(d)]) for i, (d, w) in enumerate(words)], -1, 2
    )
    word_cl = {i: sorted({tuple((vc - 100, g) for vc, g in rq) for rq in m_all.get(i, [])}, key=len) for i in range(len(words))}
    reop_tiles = []
    for i, (d, w) in enumerate(words):
        cl = word_cl[i]; wm = (w[0],) + w[1:][::-1]
        ops = [(m, r) for m, ww in ((False, w), (True, wm)) for r in range(d) if ww[r:] + ww[:r] == w]
        seen = set()
        for s in itertools.product((5, 6, 7), repeat=d):
            sm = s[::-1]; cs = min((sm if m else s)[r:] + (sm if m else s)[:r] for m, r in ops)
            if cs in seen: continue
            seen.add(cs)
            cw2, cs2 = canon_ws(w, cs)
            if (d, cw2, cs2) in alive_567 or 7 not in cs: continue
            s9 = tuple(9 if x == 7 else x for x in cs)
            if not any(all(s9[idx] == g for idx, g in c) for c in cl):
                pos55 = [j for j in range(d) if cs[j] == 7 and w[j] == 5 and w[(j + 1) % d] == 5]
                mk55 = len(pos55)
                for k in range(len(pos55)):
                    found = False
                    for comb in itertools.combinations(pos55, k):
                        comb_s = set(comb)
                        st = tuple(9 if (cs[j] == 7 and (j in comb_s or j not in pos55)) else cs[j] for j in range(d))
                        if not any(all(st[idx] == g for idx, g in c) for c in cl):
                            found = True; break
                    if found: mk55 = k; break
                reop_tiles.append((d, w, cs, mk55))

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
    c12_ext = set(); s10_ext = set(); w8_ext = set()
    all_tiles = []
    for mid, d, w, s in alive_tiles_raw:
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss_ in ((w, s), (wm, sm)):
            for j in range(d):
                e_to = edge10(d, ww, ss_, j)
                ci = corner12(d, ww, ss_, j); co = corner12(d, ww, ss_, (j - 1) % d)
                trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
        p12_l, ts_l = [], []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_ext.add(c); c12_ext.add(mc); p12_l.append(c if c <= mc else mc)
            s10 = spoke10(d, w, s, i); ms10 = mir_spoke10(s10)
            s10_ext.add(s10); s10_ext.add(ms10)
            ts_l.append(s10_id[s10 if s10 <= ms10 else ms10])
            w8 = wing8(d, w, s, i); w8_ext.add(w8); w8_ext.add(mir_wing8(w8))
        kL, kR = count_bc_darts(d, w, s)
        all_tiles.append((mid, d, w, s, p12_l, ts_l, kL, kR, 0, False))
    for idx_r, (d, w, s, mk55) in enumerate(reop_tiles):
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss_ in ((w, s), (wm, sm)):
            for j in range(d):
                e_to = edge10(d, ww, ss_, j)
                ci = corner12(d, ww, ss_, j); co = corner12(d, ww, ss_, (j - 1) % d)
                trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
        p12_l, ts_l = [], []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_ext.add(c); c12_ext.add(mc); p12_l.append(c if c <= mc else mc)
            s10 = spoke10(d, w, s, i); ms10 = mir_spoke10(s10)
            s10_ext.add(s10); s10_ext.add(ms10)
            ts_l.append(s10_id[s10 if s10 <= ms10 else ms10])
            w8 = wing8(d, w, s, i); w8_ext.add(w8); w8_ext.add(mir_wing8(w8))
        kL, kR = count_bc_darts(d, w, s)
        all_tiles.append((-1 - idx_r, d, w, s, p12_l, ts_l, kL, kR, mk55, True))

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

    def max_cycle_dp(d, w_l, adj):
        n0 = len(w_l[d - 1]); best = -1e18
        for s0 in range(n0):
            dp = {s0: w_l[d - 1][s0]}
            for i in range(d - 1):
                ndp = {}
                for u, val in dp.items():
                    for v in adj[i][u]:
                        nv = val + w_l[i][v]
                        if nv > ndp.get(v, -1e18): ndp[v] = nv
                dp = ndp
                if not dp: break
            for u, val in dp.items():
                if s0 in adj[d - 1][u] and val > best: best = val
        return best

    def build_dag_ids(mid, d, w, s, al_id):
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
                if canon_c15(C15) in alive_c15_ext:
                    ak = canon_root_c15(C15)
                    if ak in al_id: sec_ak[i][st] = ak
        st_l = [sorted(sec_ak[i].keys()) for i in range(d)]
        if any(len(x) == 0 for x in st_l): return None
        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(d)]
        ak_list = [[sec_ak[i][st] for st in st_l[i]] for i in range(d)]
        adj = [[[] for _ in range(len(st_l[(i - 1) % d]))] for i in range(d)]
        for i in range(d):
            for si, so in layers[i]:
                pi = st_id[(i - 1) % d].get(si); ni = st_id[i].get(so)
                if pi is not None and ni is not None: adj[i][pi].append(ni)
        fw = forb_wedge2.get(mid)
        if fw: ak_list, adj, st_l = apply_wedge2_splitting(d, ak_list, adj, st_l, fw)
        return [[al_id[ak] for ak in row] for row in ak_list], adj

    p5_split = {canon_p12(corner12(5, w, s, i)) for mid, d, w, s, *_ in all_tiles if d == 5 and mid >= 0 for i in range(5)}
    p6_split = {canon_p12(corner12(6, w, s, i)) for mid, d, w, s, *_ in all_tiles if d == 6 and mid in S6_orig for i in range(6)}
    p7_split = {canon_p12(corner12(7, w, s, i)) for mid, d, w, s, *_ in all_tiles if d == 7 and mid in S7_orig for i in range(7)}

    off_th = K; off_psi = off_th + n_th; off_phi = off_psi + npsi; off_bc = off_phi + ns
    off_al = off_bc + 4; off_z = off_al + M; off_u = off_z + 1; nvars = off_u + n_env
    ri, cj, vl, rb = [], [], [], []
    row = 0

    r_sh0 = row
    for rd, th_d, rhs in sh_parsed:
        for k, v in rd.items(): ri.append(row); cj.append(k); vl.append(v)
        for j, v in th_d.items(): ri.append(row); cj.append(off_th + j); vl.append(v)
        ri.append(row); cj.append(off_z); vl.append(-1.0); rb.append(rhs); row += 1
    n_sh_rows = row - r_sh0

    for i, k in enumerate(env_k):
        ri.extend([row, row]); cj.extend([k, off_u + i]); vl.extend([1.0, -1.0]); rb.append(0.0); row += 1
    for rd in grid_rows:
        for (kind, idx_v), val in rd.items(): ri.append(row); cj.append(idx_v if kind == "w" else (off_u + idx_v)); vl.append(val)
        ri.append(row); cj.append(off_z); vl.append(-1.0); rb.append(CAP_5G); row += 1

    for cc in sorted(alive_c15_ext):
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        al_m = [0.0] * M; pl = []; ok = True
        for cr in (r0, r1, r2):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = cr
            c12_v = (a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr)
            if c12_v not in c12_ext: ok = False; break
            pk = canon_p12(c12_v)
            if a == 5 and pk in p5_split:
                aid = a5_id[canon_root_c15(cr)]
                for m in range(M): al_m[m] -= float(eps[m]["al5"][aid])
            elif a == 6 and pk in p6_split:
                aid = a6_id[canon_root_c15(cr)]
                for m in range(M): al_m[m] -= float(eps[m]["al6"][aid])
            elif a == 7 and pk in p7_split:
                aid = a7_id[canon_root_c15(cr)]
                for m in range(M): al_m[m] -= float(eps[m]["al7"][aid])
            else:
                pid = p_id.get(pk)
                if pid is None: ok = False; break
                pl.append(pid)
        if ok:
            acc = defaultdict(float)
            for m in range(M):
                if abs(al_m[m]) > 1e-15: acc[off_al + m] += al_m[m]
            for pid in pl: acc[off_psi + pid] -= 1.0
            for col, val in acc.items(): ri.append(row); cj.append(col); vl.append(val)
            rb.append(0.0); row += 1

    for key_arr, al_name in ((a5_keys, "al5"), (a6_keys, "al6"), (a7_keys, "al7")):
        for aid, cr in enumerate(key_arr):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = [int(x) for x in cr]
            pk = canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr))
            pid = p_id.get(pk)
            if pid is not None:
                for m in range(M):
                    v = float(eps[m][al_name][aid])
                    if abs(v) > 1e-15: ri.append(row); cj.append(off_al + m); vl.append(v)
                ri.append(row); cj.append(off_psi + pid); vl.append(-1.0); rb.append(0.0); row += 1

    r_bfal0 = row
    for fid in range(n_bf):
        ri.append(row); cj.append(off_th + n_be + fid); vl.append(-1.0)
        for m in range(M):
            v = float(eps[m]["bf_al"][fid])
            if abs(v) > 1e-15: ri.append(row); cj.append(off_al + m); vl.append(v)
        rb.append(-SEAM_CUSHION); row += 1

    psi_bnds = []
    for pid, pk in enumerate(p_keys):
        fk = face_type_key(int(pk[0]), int(pk[1]), int(pk[2]))
        if fk is None: psi_bnds.append((0.0, 0.20))
        else:
            psi_bnds.append((-0.15, 0.20))
            ri.extend([row, row]); cj.extend([off_psi + pid, off_th + n_be + face12_id[fk]]); vl.extend([-1.0, -1.0])
            rb.append(-SEAM_CUSHION); row += 1

    by_e8 = defaultdict(list)
    for sv10 in s10_ext: by_e8[sv10[:8]].append((sv10[8], sv10[9]))
    diam_pairs = set()
    for su10 in s10_ext:
        u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = su10
        rev_e8 = (v_, u_, x_, p_, r, t0_, q, t1)
        sb1 = s10_id[canon_s10(su10)]
        for fxv, fpv in by_e8.get(rev_e8, ()):
            if (p_, v_, u_, t1, x_, t0_, fpv, fpu) not in w8_ext: continue
            if (x_, u_, v_, r, p_, q, fxu, fxv) not in w8_ext: continue
            if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv)) in dead_d12: continue
            sb2 = s10_id[canon_s10(rev_e8 + (fxv, fpv))]
            diam_pairs.add((sb1, sb2) if sb1 <= sb2 else (sb2, sb1))
    for sb1, sb2 in sorted(diam_pairs):
        if sb1 == sb2: ri.append(row); cj.append(off_phi + sb1); vl.append(-2.0)
        else: ri.extend([row, row]); cj.extend([off_phi + sb1, off_phi + sb2]); vl.extend([-1.0, -1.0])
        rb.append(0.0); row += 1
    for bi, bj in ((0, 3), (1, 2), (1, 3)):
        ri.extend([row, row]); cj.extend([off_bc + bi, off_bc + bj]); vl.extend([-1.0, -1.0]); rb.append(0.0); row += 1

    T_NEW = -0.00018
    for mid, d, w, s, p12_l, ts_l, kL, kR, mk55, is_reop in all_tiles:
        acc = defaultdict(float)
        is_lift = (not is_reop) and ((d == 5) or (d == 6 and mid in S6_orig) or (d == 7 and mid in S7_orig))
        if is_lift:
            al_id = a5_id if d == 5 else (a6_id if d == 6 else a7_id)
            dag = build_dag_ids(mid, d, w, s, al_id)
            if dag is None: continue
            idx_l, adj = dag
            key_name = "al5" if d == 5 else ("al6" if d == 6 else "al7")
            dead = False
            for m in range(M):
                arr = eps[m][key_name]
                v = max_cycle_dp(d, [[float(arr[idx]) for idx in rw] for rw in idx_l], adj)
                if v < -1e17: dead = True; break
                acc[off_al + m] += v
            if dead: continue
        else:
            for pk in p12_l: acc[off_psi + p_id[pk]] += 1.0
        for sid in ts_l: acc[off_phi + sid] += 1.0
        if kL: acc[off_bc + (0 if mid == B7_MID else 1)] += float(kL)
        if kR: acc[off_bc + (2 if mid == C7_MID else 3)] += float(kR)
        if mk55: acc[off_th + n_be + n_bf + (d - 5)] -= 2.0 * float(mk55)
        for col, val in acc.items(): ri.append(row); cj.append(col); vl.append(val)
        rb.append(T_NEW - float(6 - d)); row += 1

    for si, sk in enumerate(s10_keys):
        if sk[1] == 5 and max(sk[4], sk[5]) <= 6: continue
        ek_id = edge5_id[edge5_key_from_s10(sk)]
        r8 = phi_rsst8(sk)
        ri.extend([row, row]); cj.extend([off_phi + si, off_th + ek_id]); vl.extend([-1.0, -1.0])
        rb.append(-r8 - SEAM_CUSHION); row += 1
        for s_o in (sk, (sk[0], sk[1], sk[3], sk[2], sk[5], sk[4], sk[7], sk[6], sk[9], sk[8])):
            e10 = (s_o[0], s_o[1], s_o[2], s_o[3], s_o[4], s_o[5], s_o[6], s_o[7],
                   s_o[8] if s_o[2] == 5 else 0, s_o[9] if s_o[3] == 5 else 0)
            if e10 in E_BC:
                for bi in (0, 1):
                    ri.extend([row, row, row]); cj.extend([off_phi + si, off_bc + bi, off_th + ek_id]); vl.extend([-1.0, -1.0, -1.0])
                    rb.append(-r8 - SEAM_CUSHION); row += 1
                break
            if e10 in REV_E_BC:
                for bi in (2, 3):
                    ri.extend([row, row, row]); cj.extend([off_phi + si, off_bc + bi, off_th + ek_id]); vl.extend([-1.0, -1.0, -1.0])
                    rb.append(-r8 - SEAM_CUSHION); row += 1
                break

    A_ub = csc_matrix((vl, (ri, cj)), shape=(row, nvars)); b_ub = np.array(rb, dtype=float)
    A_eq = csc_matrix(([1.0] * M, ([0] * M, [off_al + m for m in range(M)])), shape=(1, nvars)); b_eq = np.array([1.0])
    bnds = (
        [(float(hb_w0[k]) - 0.50, float(hb_w0[k]) + 0.50) for k in range(K)]
        + [(-1.50, 1.50)] * n_be + [(0.0, 0.25)] * n_bf + [(0.0, 0.20), (0.0, 0.15), (0.0, 0.15)]
        + psi_bnds
        + [(-2.50, 2.50)] * ns
        + [(-0.80, 0.80)] * 4
        + [(0.0, 1.0)] * M
        + [(0.0, None)]
        + [(0.0, None)] * n_env
    )
    c = np.zeros(nvars); c[off_z] = 1.0
    print(f"Built STAGE 2 JOINT LP: shape={A_ub.shape}, nnz={A_ub.nnz:,} [{time.time()-t0:.1f}s]", flush=True)
    ts2 = time.time()
    res2 = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm")
    print(f"SOLVED STAGE 2 in {time.time()-ts2:.1f}s! status={res2.status} | msg={res2.message}", flush=True)
    if res2.success:
        z2 = float(res2.x[off_z])
        al2 = np.maximum(0.0, res2.x[off_al:off_z]); al2 /= al2.sum()
        print(f"*** STAGE 2 CONVEX-AL + FREE-(psi,bf,tau,phi,be,w_HB): z* = {z2:+.8f} | alpha = {np.round(al2,4).tolist()} ***", flush=True)
        print("    bf  =", np.round(res2.x[off_th + n_be:off_th + n_be + n_bf], 5).tolist())
        print("    tau =", np.round(res2.x[off_th + n_be + n_bf:off_psi], 5).tolist())
        if z2 < 1e-6:
            out_p = EXP / "joint_HBI_4557_dw_coupled.npz"
            np.savez_compressed(
                out_p,
                w_hb=res2.x[:K],
                beta_E=res2.x[off_th:off_th + n_be],
                beta_F=res2.x[off_th + n_be:off_th + n_be + n_bf],
                tau=res2.x[off_th + n_be + n_bf:off_psi],
                al5=sum(al2[m] * eps[m]["al5"] for m in range(M)),
                al6=sum(al2[m] * eps[m]["al6"] for m in range(M)),
                al7=sum(al2[m] * eps[m]["al7"] for m in range(M)),
                psi=res2.x[off_psi:off_phi],
                phi=res2.x[off_phi:off_bc],
                bc=res2.x[off_bc:off_al],
                a5_keys=a5_keys, a6_keys=a6_keys, a7_keys=a7_keys, p_keys=p_keys, s_keys=s_keys_arr,
                S6_mids=d0["S6_mids"], S7_mids=d0["S7_mids"],
                edge5_keys=d0["edge5_keys"], face12_keys=d0["face12_keys"],
            )
            print(f"!!! HISTORIC BREAKTHROUGH!! SAVED {out_p} — EXACT 0.000000 CLOSURE OF ALL {len(sh_parsed):,} (H U B) SHELLS + ALL 147,663 I-TILES!! !!!", flush=True)
        else:
            # Dual diagnostics on shells & bf_al!
            sh_duals = np.maximum(0.0, -np.asarray(res2.ineqlin.marginals[r_sh0:r_sh0 + n_sh_rows], dtype=float))
            bfal_duals = np.maximum(0.0, -np.asarray(res2.ineqlin.marginals[r_bfal0:r_bfal0 + n_bf], dtype=float))
            print(f"  Dual diagnosis: sum(sh_duals)={sh_duals.sum():.4f}, nnz_sh(>1e-5)={int(np.sum(sh_duals > 1e-5))}, sum(bfal_duals)={bfal_duals.sum():.4f}", flush=True)
            for fid in np.argsort(-bfal_duals)[:6]:
                if bfal_duals[fid] > 1e-4:
                    print(f"    bf_al[{fid}]={face12_keys[fid]}: dual={bfal_duals[fid]:.4f}", flush=True)
            for idx in np.argsort(-sh_duals)[:10]:
                if sh_duals[idx] < 1e-4: break
                w = shells[idx]
                print(f"    shell[{idx}] dual={sh_duals[idx]:.4f} d={w['d']} link={w['link']} has_seam={bool(sh_parsed[idx][1])}", flush=True)


if __name__ == "__main__":
    main()
