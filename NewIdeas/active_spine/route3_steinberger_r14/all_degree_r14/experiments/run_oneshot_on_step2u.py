#!/usr/bin/env python3
"""
Automated Endgame Driver: Alternates ultra-fast sparse `step2u_clean_hb0_sparse_close.py`
(`~15s/iter`, `rls ~ 2,200`, `bb = 2s`, `H = +0.0000`) with perfectly conditioned
One-Shot Joint `(H U B) + P_I(L=15)` EP generation (`joint_HBI_oneshot_rXX_dw.npz`,
zero-float exact-Z certified by unmodified `certify_joint_I_half_exact_int.py`)
until `0` open words globally across ALL `d = 5..inf`!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
import math
from pathlib import Path
import subprocess
import sys
import time
import warnings
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, csr_matrix, hstack, vstack as sp_vstack

warnings.filterwarnings("ignore", category=RuntimeWarning)
warnings.filterwarnings("ignore", message=".*Unrecognized options.*")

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
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from solve_joint_HBI_420_seam_lp import face_type_key
from run_dantzig_wolfe_hbi import build_I_only_lp
from solve_I_fast_dw_pricing import exact_seam_gradient_for_shell
from solve_I_free_al_cycle_cuts import build_all_3879_lifted_dags, exact_max_cycle_with_path
from verify_clamped_I_147k_exact_int import canon_p12
from hb_airtight_basis import build_airtight_hb_basis_bb_hat567_h23, build_exact_5g_h23_coupling

SCALE_FIN = 720_720
CAP_5G = 0.59992
T_TARGET_I = -0.000015
CERT_D10_14 = -0.050
SHELLS_JSON = EXP / "step2u_laser_shells.json"
W_CKPT = EXP / "step2u_laser_w_ckpt.npy"
DUAL_NPZ = EXP / "step2u_dual_support.npz"


def snap_psi_envelope(al5, al6, al7, psi, a5_keys, a6_keys, a7_keys, p_keys) -> np.ndarray:
    pk_id = {tuple(int(x) for x in k): i for i, k in enumerate(p_keys.tolist())}
    psi_out = psi.astype(np.float64).copy()
    for ks, vs in ((a5_keys, al5), (a6_keys, al6), (a7_keys, al7)):
        for ak, av in zip(ks.tolist(), vs.tolist()):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = ak
            pid = pk_id.get(canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr)))
            if pid is not None and float(av) > float(psi_out[pid]):
                psi_out[pid] = float(av) + 1e-7
    return psi_out


class OneshotPricer:
    def __init__(self) -> None:
        self.t0 = time.time()
        print("=== INIT PERFECTLY-CONDITIONED P_I(L=15) ONESHOT PRICER FOR STEP 2U ===", flush=True)
        self.eks = [
            (u, v, sA, sB)
            for u in (5, 6, 7) for v in (5, 6, 7)
            for i, sA in enumerate([(p, t) for p in (5, 6, 7) for t in (5, 6, 7)])
            for sB in [(p, t) for p in (5, 6, 7) for t in (5, 6, 7)][i:]
            if not (u == 5 and max(sA[1], sB[1]) <= 6)
        ]
        self.edge5_id = {k: i for i, k in enumerate(self.eks)}
        self.fks = sorted({
            face_type_key(a, b, c)
            for a in (5, 6, 7) for b in (5, 6, 7) for c in range(b, 8)
            if face_type_key(a, b, c) is not None
        })
        self.face12_id = {k: i for i, k in enumerate(self.fks)}
        self.n_be, self.n_bf = len(self.eks), len(self.fks)
        self.ref_npz = np.load(EXP / "joint_HBI_5926_coupled.npz")

        self.hb_basis, self.hb_w0, self.K_base, _ = build_airtight_hb_basis_bb_hat567_h23()
        self.K = len(self.hb_basis)
        self.unit_rules = lp.expand_basis_unit_rules(self.hb_basis)
        self.unit_by_nu_tgt: dict[tuple[int, int], list[tuple[int, list]]] = defaultdict(list)
        for k_idx, rls in enumerate(self.unit_rules):
            nu = rls[0][0]
            sp2_lo = min(rl[2][2][0][0] for rl in rls)
            sp2_hi = max(rl[2][2][0][1] for rl in rls)
            for td in range(max(5, sp2_lo), min(9, sp2_hi) + 1):
                self.unit_by_nu_tgt[(nu, td)].append((k_idx, rls))

        rsst8_sc = br.build_phi_rsst8_schemas()
        rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
        self.rsst8_plain = defaultdict(list)
        for rl in rsst8_rls_10:
            self.rsst8_plain[rl[0]].append(rl)

        self.is_nu8 = np.array([self.hb_basis[k][1] == 8 for k in range(self.K)], dtype=bool)
        self.hits_8 = np.zeros(self.K, dtype=bool)
        self.hits_9 = np.zeros(self.K, dtype=bool)
        has_sp3 = np.zeros(self.K, dtype=bool)
        has_hf = np.zeros(self.K, dtype=bool)
        tier = np.zeros(self.K, dtype=np.int32)
        for k in range(self.K):
            conds = self.hb_basis[k][3]
            for ck, v in conds:
                if ck == ".sp" and v[0] == 2:
                    if v[1] <= 8 <= v[2]:
                        self.hits_8[k] = True
                    if v[2] >= 9:
                        self.hits_9[k] = True
                if ck == ".sp" and v[0] == 3:
                    has_sp3[k] = True
                if ck in (".hat", ".fan"):
                    has_hf[k] = True
            if has_hf[k]:
                is_bool = all(
                    (v[1], v[2]) in ((5, 7), (8, 9)) if ck == ".hat" else (v[2], v[3]) in ((5, 7), (8, 9))
                    for ck, v in conds if ck in (".hat", ".fan")
                )
                tier[k] = 2 if is_bool else 3
            elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in conds):
                tier[k] = 1
        self.broad_hat8 = self.hits_8 & has_hf & (~has_sp3)
        self.broad_hat9 = self.hits_9 & has_hf & (~has_sp3)
        self.tier_l1_mult = np.array([1.0, 2.0, 5.0, 10.0])[tier]

        self.envs = {td: build_cell_coupled_3g_envelope(td, self.hb_basis[:self.K_base], self.unit_rules[:self.K_base], self.rsst8_plain) for td in (8, 9)}
        self.fg_list, self.fg_id, self.fg_rows = build_exact_5g_h23_coupling(self.unit_rules, self.K_base, self.envs[9][2])
        self.n_fg = len(self.fg_list)
        self.out8_1r = [k for k in range(self.K) if self.hb_basis[k][1] == 8 and not any(ck in (".hat", ".fan") for ck, _ in self.hb_basis[k][3])]
        self.out8_hf = [k for k in range(self.K) if self.hb_basis[k][1] == 8 and any(ck in (".hat", ".fan") for ck, _ in self.hb_basis[k][3])]
        self.out8_hf_id = {k: i for i, k in enumerate(self.out8_hf)}
        self.M0: dict[int, np.ndarray] = {}
        for td in (8, 9):
            ek_t, tg_t, _, rows_t = self.envs[td]
            m0 = np.full(len(tg_t), -1e9)
            for tid, r8_c, rd in rows_t:
                v = r8_c
                for (kind, iv), val in rd.items():
                    gk = iv if kind == "w" else ek_t[iv]
                    wv = float(self.hb_w0[gk])
                    v += val * (max(0.0, wv) if kind == "u" else wv)
                if v > m0[tid]:
                    m0[tid] = v
            self.M0[td] = np.minimum(m0, CAP_5G if td == 9 else 10.0)
        _tight9 = {
            (7, 5, 7): CAP_5G, (7, 6, 7): 0.320, (6, 5, 7): CAP_5G, (7, 7, 7): 0.320,
            (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
            (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
            (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
            (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
        }
        tg8 = self.envs[8][1]
        self.m8_caps = np.array([
            float(self.M0[8][i]) + (0.18 if max(a, c) >= 8 else 0.03)
            for i, (a, b, c) in enumerate(tg8)
        ], dtype=np.float64)
        tid9_map = self.envs[9][2]
        self.fg_caps = np.array([
            min(CAP_5G, max(float(self.M0[9][tid9_map[(min(b1, b3), b2, max(b1, b3))]]),
                            _tight9.get((min(b1, b3), b2, max(b1, b3)), float(self.M0[9][tid9_map[(min(b1, b3), b2, max(b1, b3))]]) + 0.02)))
            for b0, b1, b2, b3, b4 in self.fg_list
        ], dtype=np.float64)

        A_I_full, b_I_full, self.bnds_I_full, self.meta_I = build_I_only_lp(
            self.eks, self.edge5_id, self.fks, self.face12_id, self.t0, t_target=T_TARGET_I
        )
        m = self.meta_I
        self.off_p, self.off_s, self.off_bc = m["off_p"], m["off_s"], m["off_bc"]
        self.off_u5, self.off_tau, self.off_be, self.off_bf = m["off_u5"], m["off_tau"], m["off_be"], m["off_bf"]
        self.base_nvars_I = self.off_bf + self.n_bf
        self.na5, self.na6, self.na7 = len(m["a5_keys"]), len(m["a6_keys"]), len(m["a7_keys"])
        self.npsi, self.ns_I = len(m["p_keys"]), len(m["s_keys"])

        bf_csr = A_I_full[:, self.base_nvars_I:].tocsr()
        u_any_csr = A_I_full[:, self.off_u5:self.off_tau].tocsr()
        keep_rows_I = np.flatnonzero((np.diff(bf_csr.indptr) == 0) & (np.diff(u_any_csr.indptr) == 0))
        A_I_base = A_I_full[keep_rows_I, :self.base_nvars_I].tocsr()
        b_I_base = b_I_full[keep_rows_I].copy()
        al_cols_I = np.arange(0, self.off_p, dtype=np.int32)
        self.free_cols_I = np.concatenate([
            np.arange(self.off_p, self.off_u5, dtype=np.int32),
            np.arange(self.off_tau, self.base_nvars_I, dtype=np.int32),
        ])
        A_I_al_full = A_I_base[:, al_cols_I].tocsr()
        A_I_free_full = A_I_base[:, self.free_cols_I].tocsr()
        al_only_mask = (np.diff(A_I_free_full.indptr) == 0)
        self.A_I_al_only = A_I_al_full[al_only_mask].tocsr()
        self.b_I_al_only = b_I_base[al_only_mask].copy()
        self.A_I_al_block = A_I_al_full[~al_only_mask].tocsc()
        self.A_I_free_block = A_I_free_full[~al_only_mask].tocsc()
        self.b_I_base = b_I_base[~al_only_mask].copy()
        self.dags_3879 = build_all_3879_lifted_dags(self.meta_I, self.t0)
        del A_I_full, b_I_full, bf_csr, u_any_csr, A_I_base, A_I_al_full, A_I_free_full

        self.tpl_cache: dict[Path, tuple[np.ndarray, np.ndarray]] = {}
        self.word_fitter_cache: dict = {}
        self.pinned_keys: set[tuple] = set()
        self.refresh_templates()
        print(f"P_I(L={self.L}) pricer ready [{time.time()-self.t0:.1f}s]!", flush=True)

    def refresh_templates(self) -> None:
        tpl_paths = [
            EXP / "joint_HBI_minimax_seam.npz",
            EXP / "joint_HBI_5926_coupled.npz",
            EXP / "joint_HBI_4557_7k_active.npz",
            EXP / "dw_extreme_points/ep_01.npz",
            OUT / "clamped_I_dist2sound_147k_zeroB7_exact_int.npz",
            *sorted(EXP.glob("joint_HBI_ep00_fullbf*_dw.npz")),
            *sorted(EXP.glob("joint_HBI_tpl_*.npz")),
        ]
        n_new = 0
        al_cols, um_cols = [], []
        for p in tpl_paths:
            if p not in self.tpl_cache:
                n_new += 1
                z = np.load(p)
                S_z = float(z["scale"]) if ("scale" in z and float(z["scale"]) > 10.0) else 1.0
                a5 = z["al5"].astype(np.float64) / S_z
                a6 = z["al6"].astype(np.float64) / S_z
                a7 = z["al7"].astype(np.float64) / S_z
                for arr, ks in ((a5, self.meta_I["a5_keys"]), (a6, self.meta_I["a6_keys"])):
                    for i, k in enumerate(ks.tolist()):
                        if k[0] in (5, 6) and (k[1] == 7 or k[2] == 7) and arr[i] < 0.0:
                            arr[i] = 0.0
                al_v = np.concatenate([a5, a6, a7])
                for _ in range(4):
                    v_ao = (self.A_I_al_only @ al_v) - self.b_I_al_only
                    bad_ao = np.flatnonzero(v_ao > 0.0)
                    if len(bad_ao) == 0:
                        break
                    for r_ao in bad_ao:
                        s_i, e_i = self.A_I_al_only.indptr[r_ao], self.A_I_al_only.indptr[r_ao + 1]
                        cols_ao = self.A_I_al_only.indices[s_i:e_i]
                        vals_ao = self.A_I_al_only.data[s_i:e_i]
                        al_v[cols_ao] += float(v_ao[r_ao]) / float(-vals_ao.sum()) + 1e-9
                assert float(((self.A_I_al_only @ al_v) - self.b_I_al_only).max()) <= 1e-12
                by_d = {5: al_v[:self.na5], 6: al_v[self.na5:self.na5 + self.na6], 7: al_v[self.na5 + self.na6:]}
                um_v = np.array([exact_max_cycle_with_path(d, ak_l, adj, by_d[d])[0] for d, ak_l, adj, _, _, _ in self.dags_3879], dtype=np.float64)
                self.tpl_cache[p] = (al_v, um_v)
            av, uv = self.tpl_cache[p]
            al_cols.append(av); um_cols.append(uv)
        if n_new > 0 or not hasattr(self, "L"):
            self.L = len(tpl_paths)
            self.TPL_al = np.column_stack(al_cols)
            self.TPL_um = np.column_stack(um_cols)
            M_lam = self.A_I_al_block @ self.TPL_al
            M_lam[(M_lam < 0.0) & (M_lam > -1e-7)] = 0.0
            M_lam[(M_lam > 0.0) & (M_lam < 1e-7)] = 1e-7
            self.A_I_lam_mat = csc_matrix(M_lam)
            print(f"  [refresh_templates: L={self.L} (+{n_new} new)]", flush=True)

    def get_word_matches(self, d: int, lk_t: tuple[int, ...]):
        cached = self.word_fitter_cache.get((d, lk_t))
        if cached is not None:
            return cached
        lk = list(lk_t)
        fit = gfp._make_sym_fitter(d, lk)
        r8_all = []
        if d <= 7:
            for i in range(d):
                for rl in self.rsst8_plain.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None: r8_all.append((-f[0] / 10.0, f[1]))
        for i in range(d):
            L_ = lk[i]
            if L_ <= 7:
                for rl in self.rsst8_plain.get(L_, ()):
                    f = fit(False, i, rl)
                    if f is not None: r8_all.append((+f[0] / 10.0, f[1]))
        b_all = []
        if d <= 8:
            for i in range(d):
                td_i = min(9, lk[i])
                for col, rls in self.unit_by_nu_tgt.get((d, td_i), ()):
                    for rl in rls:
                        rs = fit(True, i, rl)
                        if rs is not None: b_all.append((col, -1.0, rs[1]))
        td_u = min(9, d)
        for i in range(d):
            nu_i = lk[i]
            if nu_i <= 8:
                for col, rls in self.unit_by_nu_tgt.get((nu_i, td_u), ()):
                    for rl in rls:
                        rs = fit(False, i, rl)
                        if rs is not None: b_all.append((col, +1.0, rs[1]))
        self.word_fitter_cache[(d, lk_t)] = (r8_all, b_all)
        return r8_all, b_all

    def generate_ep(self, j_rnd: int) -> bool:
        ts = time.time()
        self.refresh_templates()
        raw_sh = json.loads(SHELLS_JSON.read_text(encoding="utf-8"))
        if W_CKPT.exists():
            w_ld = np.load(W_CKPT).astype(np.float64)
            w_anc = w_ld if len(w_ld) == self.K else (np.concatenate([w_ld, np.zeros(self.K - self.K_base)]) if len(w_ld) == self.K_base else self.hb_w0.copy())
        else:
            w_anc = self.hb_w0.copy()
        dual_d = np.load(DUAL_NPZ)
        supp_idx = [int(i) for i in dual_d["supp_idx"].tolist()]
        for idx in supp_idx:
            w = raw_sh[idx]
            self.pinned_keys.add((int(w["d"]), tuple(int(x) for x in w["link"]), tuple(sorted((int(k), int(v)) for k, v in w["witness_shell"].items()))))

        # Evaluate current slack on ALL shells using current step2u blended seam (not just ep_last!)
        _, _, _, ep_all = load_tightened_eps()
        base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
        ep_u = [ep for ep in ep_all if (ep["name"] in base_keep or "fullbf" in ep["name"] or "oneshot_r" in ep["name"])]
        a_path = EXP / "step2u_laser_a_ckpt.npy"
        if a_path.exists():
            a_u = np.load(a_path).astype(np.float64)
            a_v = np.zeros(len(ep_u), dtype=np.float64)
            nc = min(len(ep_u), len(a_u)); a_v[:nc] = np.maximum(0.0, a_u[:nc])
            a_v = a_v / a_v.sum() if a_v.sum() > 1e-6 else np.eye(len(ep_u))[-1]
        else:
            a_v = np.eye(len(ep_u))[-1]
        be_prev = sum(float(a_v[m]) * ep_u[m]["be"] for m in range(len(ep_u)))
        bf_prev = sum(float(a_v[m]) * ep_u[m]["bf"] for m in range(len(ep_u)))
        tau_prev = sum(float(a_v[m]) * ep_u[m]["tau"] for m in range(len(ep_u)))
        be_l = sum(float(a_v[m]) * np.array([ep_u[m]["be_lp"][ek] / SCALE_FIN for ek in self.eks]) for m in range(len(ep_u)))
        bf_l = sum(float(a_v[m]) * np.array([ep_u[m]["bf_lp"][fk] / SCALE_FIN for fk in self.fks]) for m in range(len(ep_u)))
        tau_l = sum(float(a_v[m]) * np.array([v / SCALE_FIN for v in ep_u[m]["tau_lp"]]) for m in range(len(ep_u)))

        by_w = defaultdict(list)
        for idx, w in enumerate(raw_sh):
            by_w[(int(w["d"]), tuple(int(x) for x in w["link"]))].append(idx)
        vec_rd = [None] * len(raw_sh)
        b0_all = np.zeros(len(raw_sh), dtype=np.float64)
        q_est = np.zeros(len(raw_sh), dtype=np.float64)
        for (d, lk_t), idxs in by_w.items():
            r8_all, b_all = self.get_word_matches(d, lk_t)
            base_d = float(6 - d)
            rhs_d = CERT_D10_14 if d >= 10 else 0.0
            for idx in idxs:
                sh_i = {int(k): int(v) for k, v in raw_sh[idx]["witness_shell"].items()}
                tot = base_d
                for val, cnds in r8_all:
                    if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                        tot += val
                rd: dict[int, float] = {}
                wv_sum = 0.0
                for col, sgn, cnds in b_all:
                    if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                        rd[col] = rd.get(col, 0.0) + sgn
                rd = {c_: v_ for c_, v_ in rd.items() if v_ != 0.0}
                for col, v_ in rd.items():
                    wv_sum += v_ * float(w_anc[col])
                vec_rd[idx] = rd
                b0_all[idx] = tot
                ge, gf, gt = exact_seam_gradient_for_shell(d, list(lk_t), sh_i, self.edge5_id, self.face12_id)
                sm = sum(v * be_l[k] for k, v in ge.items()) + sum(v * bf_l[k] for k, v in gf.items()) + sum(gt[j] * tau_l[j] for j in range(3))
                q_est[idx] = tot + wv_sum + sm - rhs_d

        sel = set(supp_idx)
        for idx, w in enumerate(raw_sh):
            k_sh = (int(w["d"]), tuple(int(x) for x in w["link"]), tuple(sorted((int(k), int(v)) for k, v in w["witness_shell"].items())))
            if k_sh in self.pinned_keys:
                sel.add(idx)
        order = np.argsort(-q_est)
        # Select up to 5,500 tightest shells (ALL dual-support + top ~4,400 B + top ~1,100 H)
        h_added = 0
        for idx in order.tolist():
            if len(sel) >= 5500:
                break
            d_i = int(raw_sh[idx]["d"])
            if d_i >= 8:
                if h_added < 1200 and (q_est[idx] > -0.05 or h_added < 600):
                    sel.add(int(idx)); h_added += 1
            else:
                if q_est[idx] > -0.025 or len(sel) < 3500:
                    sel.add(int(idx))
        sel_idx = sorted(sel)
        ns_sh = len(sel_idx)
        print(f"\n>>> ONESHOT JOINT P_I(L={self.L}) [rnd={j_rnd}]: {ns_sh:,} selected shells ({len(self.pinned_keys)} pinned dual-support) out of {len(raw_sh):,}...", flush=True)

        for pure_feas in (True,):
            K = self.K
            off_z = K; cur = K + 1
            off_u = {}; off_m = {}
            for td in (8, 9):
                off_u[td] = cur; cur += len(self.envs[td][0])
                off_m[td] = cur; cur += len(self.envs[td][1])
            off_m9fg = cur; cur += self.n_fg
            off_dm8 = cur; cur += len(self.envs[8][1])
            off_dm9 = cur; cur += len(self.envs[9][1])
            w_rad_box = 3.0 if pure_feas else 2.6
            w_anc_clip = np.clip(w_anc, self.hb_w0 - w_rad_box, self.hb_w0 + w_rad_box)
            w_anc_clip[self.is_nu8 & (~self.hits_9)] = self.hb_w0[self.is_nu8 & (~self.hits_9)]
            m89 = self.is_nu8 & self.hits_9
            w_anc_clip[m89] = np.clip(w_anc_clip[m89], 0.0, np.maximum(0.0, self.hb_w0[m89]))
            mb = self.broad_hat8 | self.broad_hat9
            w_anc_clip[mb] = np.minimum(w_anc_clip[mb], self.hb_w0[mb])
            use_reg = not pure_feas
            off_t0 = cur
            if use_reg: cur += K
            prox_diff_idx = np.flatnonzero(np.abs(w_anc_clip - self.hb_w0) > 1e-7) if use_reg else np.empty(0, dtype=np.int32)
            prox_same_mask = (np.abs(w_anc_clip - self.hb_w0) <= 1e-7) if use_reg else np.zeros(K, dtype=bool)
            off_tp = cur
            if use_reg: cur += len(prox_diff_idx)

            off_I_start = cur
            off_I_lam = off_I_start
            off_I_free = off_I_start + self.L
            old_to_new_I = {int(col): off_I_free + i for i, col in enumerate(self.free_cols_I)}
            col_tau = old_to_new_I[self.off_tau]
            col_be = old_to_new_I[self.off_be]
            col_bf = old_to_new_I[self.off_bf]
            col_p = old_to_new_I[self.off_p]
            col_s = old_to_new_I[self.off_s]
            col_bc = old_to_new_I[self.off_bc]
            off_bpos = off_I_free + len(self.free_cols_I)
            off_dbe = off_bpos + self.n_be
            off_dbf = off_dbe + self.n_be
            off_dtau = off_dbf + self.n_bf
            nvars = off_dtau + 3

            c = np.zeros(nvars, dtype=np.float64)
            c[off_z] = 1000.0
            if use_reg:
                c[off_dm8:off_dm8 + len(self.envs[8][1])] = 0.03
                c[off_dm9:off_dm9 + len(self.envs[9][1])] = 0.05
                c[off_t0:off_t0 + K] = 0.0002 * self.tier_l1_mult + np.where(prox_same_mask, 0.004, 0.0)
                if len(prox_diff_idx):
                    c[off_tp:off_tp + len(prox_diff_idx)] = 0.004
                # Proximal seam anchor to current blended step2u seam (50,000x smaller than c[z]=100!)
                # Keeps unconstrained beta_E/beta_F/tau locked to closed words -> ZERO collateral bounce!
                c[off_dbe:off_dbe + self.n_be] = 0.002
                c[off_dbf:off_dbf + self.n_bf] = 0.010
                c[off_dtau:off_dtau + 3] = 0.020
            c[col_be:col_be + self.n_be] = 0.0001
            c[off_bpos:off_bpos + self.n_be] = 0.0005
            c[col_bf:col_bf + self.n_bf] = 0.001
            c[col_tau:col_tau + 3] = 0.002

            bnds = []
            for k in range(K):
                if self.is_nu8[k] and not self.hits_9[k]:
                    v0 = float(self.hb_w0[k]); bnds.append((v0, v0))
                elif self.is_nu8[k] and self.hits_9[k]:
                    bnds.append((0.0, max(0.0, float(self.hb_w0[k]))))
                elif self.broad_hat8[k] or self.broad_hat9[k]:
                    bnds.append((float(self.hb_w0[k]) - w_rad_box, float(self.hb_w0[k])))
                else:
                    bnds.append((float(self.hb_w0[k]) - w_rad_box, float(self.hb_w0[k]) + w_rad_box))
            bnds += [(0.0, 5.0)]
            for td in (8, 9):
                bnds += [(0.0, 20.0)] * len(self.envs[td][0])
                if td == 9:
                    bnds += [(-2.0, 2.5)] * len(self.envs[9][1])
                else:
                    bnds += [(0.0, float(self.m8_caps[i])) for i in range(len(self.envs[8][1]))]
            bnds += [(0.0, float(self.fg_caps[i])) for i in range(self.n_fg)]
            bnds += [(0.0, 20.0)] * (len(self.envs[8][1]) + len(self.envs[9][1]))
            if use_reg:
                bnds += [(0.0, 10.0)] * (K + len(prox_diff_idx))
            bnds += [(0.0, 1.0)] * self.L
            be_hi = 0.50 if pure_feas else 0.45
            for col in self.free_cols_I:
                lo, hi = self.bnds_I_full[int(col)]
                if self.off_be <= int(col) < self.off_bf: bnds.append((-0.80, be_hi))
                elif self.off_bf <= int(col) < self.base_nvars_I: bnds.append((0.0, 0.35))
                elif self.off_tau <= int(col) < self.off_be: bnds.append((0.0, 0.25))
                elif self.off_p <= int(col) < self.off_s: bnds.append((-0.60, 0.60) if (lo is not None and lo < -0.01) else (0.0, 0.60))
                else: bnds.append((-3.5 if lo is None else lo, 3.5 if hi is None else hi))
            bnds += [(0.0, be_hi)] * self.n_be + [(0.0, 2.0)] * (self.n_be + self.n_bf + 3)

            ri, cj, vl, rb = [], [], [], []
            rs = 0
            for td in (8, 9):
                ek_t, _, _, rows_t = self.envs[td]
                for i, k in enumerate(ek_t):
                    ri.extend([rs, rs]); cj.extend([k, off_u[td] + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
                for tid, r8_c, rd in rows_t:
                    for (kind, iv), val in rd.items():
                        ri.append(rs); cj.append(iv if kind == "w" else (off_u[td] + iv)); vl.append(val)
                    ri.append(rs); cj.append(off_m[td] + tid); vl.append(-1.0)
                    if td in (8, 9):
                        ri.append(rs); cj.append(off_z); vl.append(-1.0)
                    rb.append(-r8_c); rs += 1
            for fid, (tid, h23_terms) in enumerate(self.fg_rows):
                ri.append(rs); cj.append(off_m[9] + tid); vl.append(1.0)
                for k, mult in h23_terms:
                    ri.append(rs); cj.append(k); vl.append(mult)
                ri.extend([rs, rs]); cj.extend([off_m9fg + fid, off_z]); vl.extend([-1.0, -1.0]); rb.append(0.0); rs += 1
            for i in range(len(self.envs[9][1])):
                ri.extend([rs, rs]); cj.extend([off_m[9] + i, off_dm9 + i]); vl.extend([1.0, -1.0]); rb.append(float(self.M0[9][i])); rs += 1
            for k in range(self.n_be):
                ri.extend([rs, rs]); cj.extend([col_be + k, off_bpos + k]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
                # Positive-deviation proximal penalty: dbe >= be - be_prev (NEVER penalizes lowering beta_E!)
                ri.extend([rs, rs]); cj.extend([col_be + k, off_dbe + k]); vl.extend([1.0, -1.0]); rb.append(float(be_prev[k])); rs += 1
            for k in range(self.n_bf):
                ri.extend([rs, rs]); cj.extend([col_bf + k, off_dbf + k]); vl.extend([1.0, -1.0]); rb.append(float(bf_prev[k])); rs += 1
            for k in range(3):
                ri.extend([rs, rs]); cj.extend([col_tau + k, off_dtau + k]); vl.extend([1.0, -1.0]); rb.append(float(tau_prev[k])); rs += 1
            if use_reg:
                for k in range(K):
                    w0k = float(self.hb_w0[k])
                    ri.extend([rs, rs]); cj.extend([k, off_t0 + k]); vl.extend([1.0, -1.0]); rb.append(w0k); rs += 1
                    ri.extend([rs, rs]); cj.extend([k, off_t0 + k]); vl.extend([-1.0, -1.0]); rb.append(-w0k); rs += 1
                for ip, kr in enumerate(prox_diff_idx):
                    k = int(kr); wak = float(w_anc_clip[k])
                    ri.extend([rs, rs]); cj.extend([k, off_tp + ip]); vl.extend([1.0, -1.0]); rb.append(wak); rs += 1
                    ri.extend([rs, rs]); cj.extend([k, off_tp + ip]); vl.extend([-1.0, -1.0]); rb.append(-wak); rs += 1
            A_hb_st = csc_matrix((vl, (ri, cj)), shape=(rs, nvars))
            b_hb_st = np.array(rb, dtype=np.float64)

            # Shell rows
            s_ri, s_cj, s_vl, s_rb = [], [], [], []
            for r_i, idx in enumerate(sel_idx):
                w = raw_sh[idx]
                d = int(w["d"]); lk = [int(x) for x in w["link"]]
                sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
                for col, val in vec_rd[idx].items():
                    s_ri.append(r_i); s_cj.append(col); s_vl.append(val)
                ge, gf, gt = exact_seam_gradient_for_shell(d, lk, sh_i, self.edge5_id, self.face12_id)
                for k, v in ge.items():
                    s_ri.append(r_i); s_cj.append(col_be + k); s_vl.append(v)
                for k, v in gf.items():
                    s_ri.append(r_i); s_cj.append(col_bf + k); s_vl.append(v)
                for j in range(3):
                    if gt[j]:
                        s_ri.append(r_i); s_cj.append(col_tau + j); s_vl.append(gt[j])
                s_ri.append(r_i); s_cj.append(off_z); s_vl.append(-1.0)
                pad = (2.0 * sum(ge.values()) + 4.0 * sum(gf.values()) + 2.0 * sum(gt)) / SCALE_FIN
                rhs_d = CERT_D10_14 if d >= 10 else 0.0
                mrg = 0.0002 if not pure_feas else 0.0
                s_rb.append(rhs_d - float(b0_all[idx]) - pad - mrg)
            A_sh = coo_matrix((s_vl, (s_ri, s_cj)), shape=(ns_sh, nvars)).tocsc()
            b_sh = np.array(s_rb, dtype=np.float64)

            A_I_comb = hstack([
                csc_matrix((self.A_I_free_block.shape[0], off_I_start)),
                self.A_I_lam_mat, self.A_I_free_block,
                csc_matrix((self.A_I_free_block.shape[0], nvars - off_bpos)),
            ], format="csc")

            ri_d, cj_d, vl_d, rb_d = [], [], [], []
            for r_d, (d_g, _ak, _adj, s_ids, bc_t, _mid) in enumerate(self.dags_3879):
                for m_i in range(self.L):
                    ri_d.append(r_d); cj_d.append(off_I_lam + m_i); vl_d.append(float(self.TPL_um[r_d, m_i]))
                acc: dict[int, float] = {}
                for si in s_ids: acc[col_s + si] = acc.get(col_s + si, 0.0) + 1.0
                for bci, mult in bc_t: acc[col_bc + bci] = acc.get(col_bc + bci, 0.0) + mult
                for col_i, val in acc.items():
                    ri_d.append(r_d); cj_d.append(col_i); vl_d.append(val)
                rb_d.append(T_TARGET_I - (6.0 - d_g))
            A_dags = coo_matrix((vl_d, (ri_d, cj_d)), shape=(len(self.dags_3879), nvars)).tocsc()
            b_dags = np.array(rb_d, dtype=np.float64)

            A_ub = sp_vstack([A_sh, A_hb_st, A_I_comb, A_dags], format="csc")
            b_ub = np.concatenate([b_sh, b_hb_st, self.b_I_base, b_dags])
            A_eq = csc_matrix((np.ones(self.L), (np.zeros(self.L, dtype=np.int32), np.arange(off_I_lam, off_I_lam + self.L, dtype=np.int32))), shape=(1, nvars))
            b_eq = np.array([1.0], dtype=np.float64)

            print(f"    Solving HiGHS IPM (pure={pure_feas}): shape={A_ub.shape}, nnz={A_ub.nnz:,}...", flush=True)
            res = linprog(
                c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds,
                method="highs-ipm",
                options={"disp": True, "run_crossover": False, "ipm_optimality_tolerance": 2e-4, "dual_feasibility_tolerance": 2e-4, "primal_feasibility_tolerance": 1e-6},
            )
            if res.x is None:
                print(f"    [Retry IPM with tol=5e-4 after: {res.message}]", flush=True)
                res = linprog(
                    c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds,
                    method="highs-ipm",
                    options={"disp": True, "run_crossover": False, "ipm_optimality_tolerance": 5e-4, "dual_feasibility_tolerance": 5e-4, "primal_feasibility_tolerance": 1e-6},
                )
            assert res.x is not None, f"Joint LP failed: {res.message}"
            x = res.x
            z_j = float(x[off_z])
            lam_j = np.maximum(0.0, x[off_I_lam:off_I_lam + self.L]); lam_j /= lam_j.sum()
            be_j = x[col_be:col_be + self.n_be].copy()
            bf_j = x[col_bf:col_bf + self.n_bf].copy()
            tau_j = x[col_tau:col_tau + 3].copy()
            al_full = (self.TPL_al @ lam_j).copy() + 2e-7
            al5_j = al_full[:self.na5]; al6_j = al_full[self.na5:self.na5 + self.na6]; al7_j = al_full[self.na5 + self.na6:]
            psi_j = snap_psi_envelope(al5_j, al6_j, al7_j, x[col_p:col_p + self.npsi] + 2e-7, self.meta_I["a5_keys"], self.meta_I["a6_keys"], self.meta_I["a7_keys"], self.meta_I["p_keys"])
            phi_j = x[col_s:col_s + self.ns_I].copy() + 5e-7
            bc_j = x[col_bc:col_bc + 4].copy() + 5e-8
            print(
                f"<<< ONESHOT P_I(L={self.L}) DONE in {time.time()-ts:.1f}s: z_joint={z_j:+.6f}, "
                f"lam={[round(float(v),3) for v in lam_j]}, tau={[round(float(v),4) for v in tau_j]}, max_be={be_j.max():+.4f}, max_bf={bf_j.max():.4f}",
                flush=True,
            )
            if z_j <= 5e-5:
                ep_name = f"joint_HBI_oneshot_r{j_rnd:02d}_dw.npz"
                np.savez_compressed(
                    EXP / ep_name,
                    share_56=np.array(0.5),
                    w_hb=x[:K].astype(np.float64),
                    beta_E=be_j.astype(np.float64),
                    beta_F=bf_j.astype(np.float64),
                    tau=tau_j.astype(np.float64),
                    tau_55q8=tau_j.astype(np.float64),
                    edge5_keys=self.ref_npz["edge5_keys"],
                    face12_keys=self.ref_npz["face12_keys"],
                    al5=al5_j, al6=al6_j, al7=al7_j,
                    psi=psi_j, phi=phi_j, bc=bc_j,
                    a5_keys=self.meta_I["a5_keys"], a6_keys=self.meta_I["a6_keys"], a7_keys=self.meta_I["a7_keys"],
                    p_keys=self.meta_I["p_keys"], s_keys=self.meta_I["s_keys"],
                    S6_mids=self.meta_I["S6_mids"], S7_mids=self.meta_I["S7_mids"],
                )
                subprocess.run([sys.executable, str(EXP / "certify_joint_I_half_exact_int.py"), ep_name], check=True)
                print(f"*** CERTIFIED {ep_name} IN ZERO-FLOAT EXACT-Z!! ***", flush=True)
                return True
        print("*** GENUINE P_I(L=15) BARRIER HIT ON STEP2U SHELLS!! ***", flush=True)
        return False


def main() -> None:
    resume_first = ("--resume-first" in sys.argv)
    pricer: OneshotPricer | None = None
    for cyc in range(1, 20):
        if resume_first and cyc == 1:
            print(f"\n==================== ENDGAME CYCLE {cyc} (RESUMING STEP 2U WITH LATEST CERTIFIED EP!) ====================", flush=True)
            r = subprocess.run([sys.executable, str(EXP / "step2u_clean_hb0_sparse_close.py")])
            if r.returncode == 0:
                print("\n*** STEP 2U EXITED 0 — COMPLETE PROOF ACHIEVED!! ***", flush=True)
                sys.exit(0)
            elif r.returncode == 2:
                print("\n>>> STEP 2U HIT NEW DUAL BARRIER — INVOKING ONESHOT P_I(L=15) PRICER! <<<", flush=True)
            else:
                print(f"*** STEP 2U FAILED WITH EXIT {r.returncode} ***", flush=True)
                sys.exit(r.returncode)
        if pricer is None:
            pricer = OneshotPricer()
        existing_r = [int(p.stem.split("_r")[1].split("_")[0]) for p in EXP.glob("joint_HBI_oneshot_r*_dw.npz") if "_r" in p.stem]
        j_rnd = (max(existing_r) + 1) if existing_r else 1
        print(f"\n==================== ENDGAME CYCLE {cyc} (generating EP r{j_rnd:02d}) ====================", flush=True)
        ok = pricer.generate_ep(j_rnd)
        if not ok:
            sys.exit(3)
        print(f"\n>>> LAUNCHING STEP 2U WITH BRAND-NEW CERTIFIED r{j_rnd:02d}!! <<<", flush=True)
        r = subprocess.run([sys.executable, str(EXP / "step2u_clean_hb0_sparse_close.py")])
        if r.returncode == 0:
            print("\n*** STEP 2U EXITED 0 — COMPLETE PROOF ACHIEVED!! ***", flush=True)
            sys.exit(0)
        elif r.returncode == 2:
            print(f"\n>>> STEP 2U HIT NEW DUAL BARRIER — CYCLING TO r{j_rnd+1:02d}!! <<<", flush=True)
            continue
        else:
            print(f"*** STEP 2U FAILED WITH EXIT {r.returncode} ***", flush=True)
            sys.exit(r.returncode)


if __name__ == "__main__":
    main()
