#!/usr/bin/env python3
"""
Diagnostic 18b (~60s):
  In `diag_18`, `z=+0.399930` on T1/T2/T2b was a 100% artificial bug: `0.99985 - 0.59992 = 0.399930`
  because `env9` conservatively summed mutually-exclusive legacy RSST rules to 1.000 even though
  `w0_shrunk` ALREADY has exact `max_5g = 0.599908` and `0 / 12,055` open on `d = 9..14`!

  Here we omit redundant `env9` when `lock_h9=True` (and omit redundant `env8` when `lock_h8=True`)
  and test the TRUE feasibility on ALL 35,973 B-shells (`d = 5, 6, 7`):
    - T1_true: Lock ALL `hits_8` to `hb_w0` AND ALL `hits_9` to `0.99985 * hb_w0` (with 8BB guarded by pat_min_slack(M0[8])!).
      -> ZERO d=8..inf words can EVER open!
    - T1b_true: Same as T1_true, PLUS allow `hits_8` / `hits_9` rules to ONLY DECREASE (`w <= w0_shrunk`)? No, wait: decreasing a B->H rule HURTS B and HELPS H; check pure T1_true first, then T2_true (lock hits_9, free hits_8 under M0[8] / m8_b).
    - Also test T1_true with BOTH `K_t2 + bb_hat5_only` (`8,657`) AND `ALL K` (`10,441`, which only adds `B->B` 6v7 rules when H is locked)!
"""
from __future__ import annotations

from collections import Counter, defaultdict
from pathlib import Path
import pickle
import sys
import time
import warnings
import numpy as np

warnings.filterwarnings("ignore", category=RuntimeWarning)
warnings.filterwarnings("ignore", message=".*Unrecognized options.*")
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, csr_matrix, vstack as sp_vstack

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
P3 = OUT / "paper3_final_closure"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP), str(P3)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import test_HB_rsst8_bridge as br
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import build_airtight_hb_basis_8367, build_airtight_hb_basis_bb_hat567_h23
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import (
    load_crown12_9BB,
    load_crown12_BBB,
    corner_9bb_ids_for_word,
    corner_bbb_ids_for_word,
)

SCALE_FIN = 720_720
CAP_5G = 0.59992


def main():
    t0 = time.time()
    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

    _, eks, fks, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    ep_data = [ep for ep in ep_data_all if ep["name"] in keep_names]
    M = len(ep_data)

    b8367, _, _, _ = build_airtight_hb_basis_8367()
    K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23()
    K_full = len(hb_basis)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)
    rsst8_plain = defaultdict(list)
    for rl in ev.expand_signed_schemas(br.build_phi_rsst8_schemas()): rsst8_plain[rl[0]].append(rl)

    is_nu8_f = np.array([hb_basis[k][1] == 8 for k in range(K_full)], dtype=bool)
    hits_8_f = np.zeros(K_full, dtype=bool); hits_9_f = np.zeros(K_full, dtype=bool)
    has_sp3_f = np.zeros(K_full, dtype=bool); has_hf_f = np.zeros(K_full, dtype=bool)
    tier_f = np.zeros(K_full, dtype=np.int32); is_hat5_only_f = np.zeros(K_full, dtype=bool)
    for k, sc in enumerate(hb_basis):
        for ck, v in sc[3]:
            if ck == ".sp" and v[0] == 2:
                if v[1] <= 8 <= v[2]: hits_8_f[k] = True
                if v[2] >= 9: hits_9_f[k] = True
            if ck == ".sp" and v[0] == 3: has_sp3_f[k] = True
            if ck in (".hat", ".fan"): has_hf_f[k] = True
        if has_hf_f[k]:
            is_b = all((v[1], v[2]) in ((5, 7), (8, 9)) if ck == ".hat" else (v[2], v[3]) in ((5, 7), (8, 9))
                       for ck, v in sc[3] if ck in (".hat", ".fan"))
            tier_f[k] = 2 if is_b else 3
            if tier_f[k] == 3:
                is_hat5_only_f[k] = all(
                    ((v[1], v[2]) in ((5, 5), (5, 7), (6, 7), (6, 9), (8, 9))) if ck == ".hat"
                    else ((v[2], v[3]) in ((5, 5), (5, 7), (6, 7), (6, 9), (8, 9)))
                    for ck, v in sc[3] if ck in (".hat", ".fan")
                )
        elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in sc[3]):
            tier_f[k] = 1

    w0_shrunk = hb_w0.copy()
    w0_shrunk[hits_9_f] *= 0.99985

    with open(EXP / "step2v_v4_state.pkl", "rb") as f: v4 = pickle.load(f)
    sh_rows_v4 = v4["shell_rows"]; sh_seams_v4 = np.array(v4["shell_seams"], dtype=np.float64); raw_v4 = v4["raw_shell_store"]
    d_arr = np.array([int(raw["d"]) for raw in raw_v4], dtype=np.int32)
    idx_B = np.flatnonzero(d_arr <= 7)
    n_B = len(idx_B)

    def combined_crown_cnt(d, lk):
        cnt = Counter()
        for cid, m in corner_c6_ids_for_word(d, lk, c6_id).items(): cnt[cid] += m
        if d <= 7:
            for cid, m in corner_9bb_ids_for_word(d, lk, k9_id).items(): cnt[n_c8 + cid] += m
            for cid, m in corner_bbb_ids_for_word(d, lk, kb_id).items(): cnt[n_c8 + n_c9 + cid] += m
        return cnt

    fc_cache = {}
    fip = [0]; fix = []; fdt = []; b0_B = np.empty(n_B)
    for pos, j in enumerate(idx_B):
        raw = raw_v4[int(j)]; key = (int(raw["d"]), tuple(int(x) for x in raw["link"]))
        if key not in fc_cache: fc_cache[key] = combined_crown_cnt(key[0], list(key[1]))
        for cid, mult in fc_cache[key].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
        b0_B[pos] = sh_rows_v4[int(j)][1]
    F_B = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(n_B, n_f_tot))
    sm_B = sh_seams_v4[idx_B]

    # Exact M0[8] for pat_min_slack
    ek8_f, tg8_f, tid8_f, rows8_f = build_cell_coupled_3g_envelope(8, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain)
    m0_8 = np.full(len(tg8_f), -1e9)
    for tid, r8_c, rd in rows8_f:
        v = r8_c + sum(val * (max(0.0, float(hb_w0[ek8_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
        if v > m0_8[tid]: m0_8[tid] = v
    out8_fixed_f = [k for k in range(K_base) if is_nu8_f[k] and not hits_9_f[k] and not has_hf_f[k] and abs(float(hb_w0[k])) > 1e-9]
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    pat_min_slack_M08 = {}
    for lk in w8_all:
        inc = sum(float(m0_8[tid8_f[(min(lk[(i-1)%8],lk[(i+1)%8]), lk[i], max(lk[(i-1)%8],lk[(i+1)%8]))]]) for i in range(8) if lk[i] <= 8)
        fit = gfp._make_sym_fitter(8, lk)
        out_v = sum(float(hb_w0[k]) for k in out8_fixed_f for i in range(8) for rl in unit_rules_full[k] if fit(True, i, rl) is not None)
        q_stat = -2.0 + inc - out_v
        sl = (-q_stat - 0.002) if q_stat < -0.002 else 0.0
        c8_cnt = corner_c6_ids_for_word(8, lk, c6_id)
        if c8_cnt:
            sig = tuple(sorted(c8_cnt.items()))
            if sig not in pat_min_slack_M08 or sl < pat_min_slack_M08[sig]: pat_min_slack_M08[sig] = sl

    ip_fc = [0]; ix_fc = []; dt_fc = []; rb_fc = []
    for ka, kb, kc in alive_8bb:
        for cid, mult in Counter((ka, kb, kc)).items(): ix_fc.append(cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for kb, kc in alive_9bb:
        for cid, mult in Counter((kb, kc)).items(): ix_fc.append(n_c8 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for tup in alive_bbb:
        for cid, mult in Counter(tup).items(): ix_fc.append(n_c8 + n_c9 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for sig, sl in pat_min_slack_M08.items():
        for cid, mult in sig: ix_fc.append(cid); dt_fc.append(float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(sl)
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc)

    is_bb_hat5_f = (np.arange(K_full) >= K_8367) & (np.arange(K_full) < K_base) & (tier_f == 3) & is_hat5_only_f

    def test_lock(label: str, free_mask: np.ndarray, use_env8: bool = False, use_m8b: bool = False):
        # Fixed contribution from ALL non-free rules at w0_shrunk!
        free_ks = np.flatnonzero(free_mask).tolist()
        g2l = {k: i for i, k in enumerate(free_ks)}
        K = len(free_ks)

        ip = [0]; ix = []; dt = []; b0_eff = b0_B.copy()
        for pos, j in enumerate(idx_B):
            for kg, v in sh_rows_v4[int(j)][0].items():
                kl = g2l.get(kg)
                if kl is not None:
                    ix.append(kl); dt.append(v)
                else:
                    b0_eff[pos] += v * float(w0_shrunk[kg])
            ip.append(len(ix))
        S_B = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(n_B, K))

        # Optional env8 if hits_8 is free
        ek8, tg8, env8_rows, m8_cap = [], [], [], np.array([])
        if use_env8:
            # Build env8 over all K_base rules, plugging w0_shrunk for fixed ones!
            ek8_l = [k for k in ek8_f if free_mask[k]]
            ek8_g2l = {k: i for i, k in enumerate(ek8_l)}
            ek8 = ek8_l; tg8 = tg8_f
            m8_cap = m0_8.copy()
            if use_m8b:
                for i, tg in enumerate(tg8):
                    if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)):
                        m8_cap[i] = max(m8_cap[i], 0.24)
            seen = {}
            for tid, r8_c, rd in rows8_f:
                cst = r8_c; new_rd = {}
                for (kind, iv), val in rd.items():
                    gk = iv if kind == "w" else ek8_f[iv]
                    if free_mask[gk]:
                        key_t = ("w", g2l[gk]) if kind == "w" else ("u", ek8_g2l[gk])
                        new_rd[key_t] = new_rd.get(key_t, 0.0) + val
                    else:
                        wv = float(w0_shrunk[gk])
                        cst += val * (max(0.0, wv) if kind == "u" else wv)
                sig = (tid, tuple(sorted(new_rd.items())))
                if sig not in seen or cst > seen[sig]: seen[sig] = cst
            env8_rows = [(tid, cst, dict(terms)) for (tid, terms), cst in seen.items()]

        off_w = 0; off_al = K; off_z = K + M
        off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8)
        off_f = off_m8 + len(tg8)
        nvars = off_f + n_f_tot
        c = np.zeros(nvars); c[off_z] = 1.0

        bnds = []
        for gk in free_ks:
            w0 = float(w0_shrunk[gk])
            is_br = (hits_8_f[gk] or hits_9_f[gk]) and has_hf_f[gk] and not has_sp3_f[gk]
            hi = min(w0, w0 + 2.0) if is_br else (w0 + 2.0)
            bnds.append((w0 - 2.0, hi))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_cap[i])) for i in range(len(tg8))]
        bnds += [(-0.6, 0.6)] * n_f_tot

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for i, gk in enumerate(ek8):
            kl = g2l[gk]
            ri.extend([rs, rs]); cj.extend([off_w + kl, off_u8 + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
        for tid, cst, rd in env8_rows:
            for (kind, iv), val in rd.items():
                ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_u8 + iv)); vl.append(val)
            ri.extend([rs, rs]); cj.extend([off_m8 + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-cst); rs += 1
        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars)) if rs > 0 else csc_matrix((0, nvars))
        b_core = np.array(rb) if rs > 0 else np.zeros(0)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        act_sh = set(range(0, n_B, max(1, n_B // 5000)))
        act_fc = set(range(0, len(rb_fc), max(1, len(rb_fc) // 4000)))
        for rnd in range(8):
            tr = time.time()
            ia = np.array(sorted(act_sh), dtype=np.int32); ifc = np.array(sorted(act_fc), dtype=np.int32)
            Sa = S_B[ia].tocoo(); Fa = F_B[ia].tocoo(); sma = sm_B[ia]
            sr, sc = np.nonzero(sma)
            A_sh = csc_matrix(
                (np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(len(ia), -1.0)]),
                 (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(len(ia), dtype=np.int32)]),
                  np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(len(ia), off_z, dtype=np.int32)]))),
                shape=(len(ia), nvars),
            )
            FCa = FC_all[ifc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(len(ifc), nvars))
            A_ub = sp_vstack([A_sh, A_fc, A_core], format="csc")
            b_ub = np.concatenate([-b0_eff[ia], b_fc_all[ifc], b_core])
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-5})
            if not res.success:
                res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                              method="highs-ipm", options={"run_crossover": True, "ipm_optimality_tolerance": 1e-5})
            assert res.success, res.message
            w_v = res.x[off_w:off_w + K]; a_v = np.maximum(0.0, res.x[off_al:off_al + M]); a_v /= a_v.sum()
            f_v = res.x[off_f:off_f + n_f_tot]; z_v = float(res.x[off_z])
            v_sh = (S_B @ w_v + F_B @ f_v + b0_eff + sm_B @ a_v - z_v)
            v_fc = (FC_all @ f_v) - b_fc_all
            new_sh = np.array([int(i) for i in np.flatnonzero(v_sh > 5e-5) if int(i) not in act_sh], dtype=np.int32)
            new_fc = np.array([int(i) for i in np.flatnonzero(v_fc > 5e-5) if int(i) not in act_fc], dtype=np.int32)
            print(f"  [{label}] K_free={K} r={rnd} na={len(ia)} nfc={len(ifc)} z={z_v:+.6f} |f|={np.abs(f_v).max():.3f} +(sh={len(new_sh)},fc={len(new_fc)}) [{time.time()-tr:.1f}s]", flush=True)
            if len(new_sh) == 0 and len(new_fc) == 0: break
            if len(new_sh) > 0: act_sh.update(new_sh[np.argsort(-v_sh[new_sh])[:3000]].tolist())
            if len(new_fc) > 0: act_fc.update(new_fc[np.argsort(-v_fc[new_fc])[:3000]].tolist())
        if z_v > 1e-5 and res.ineqlin is not None and res.ineqlin.marginals is not None:
            y_sh = -res.ineqlin.marginals[:len(ia)]
            print(f"  DUAL[{label}] top 6 B-shells (sum y_sh={y_sh.sum():.4f}):", flush=True)
            for pos in np.argsort(-y_sh)[:6]:
                if y_sh[pos] < 1e-3: break
                raw = raw_v4[int(idx_B[ia[pos]])]
                print(f"    y={y_sh[pos]:.4f} d={raw['d']} link={raw['link']}", flush=True)
        return z_v

    # 1. Lock BOTH hits_8 and hits_9 to w0_shrunk; ONLY B->B free (K_t2+bb_hat5 vs ALL B->B)!
    bb_mask_clean = (~hits_8_f) & (~hits_9_f) & (~is_nu8_f) & ((tier_f <= 2) | is_bb_hat5_f)
    bb_mask_all = (~hits_8_f) & (~hits_9_f) & (~is_nu8_f) & (np.arange(K_full) < K_base)
    print("\n=== T1a: LOCK ALL H (hits_8 & hits_9 = w0_shrunk), FREE clean B->B + 3 crowns ===", flush=True)
    test_lock("T1a_lockH89_cleanBB", bb_mask_clean, use_env8=False)

    print("\n=== T1b: LOCK ALL H (hits_8 & hits_9 = w0_shrunk), FREE ALL B->B + 3 crowns ===", flush=True)
    test_lock("T1b_lockH89_allBB", bb_mask_all, use_env8=False)

    # 2. Lock ONLY hits_9 to w0_shrunk; FREE clean B->B + B->8 (under M0[8] or m8_b)!
    h8_free_clean = (~hits_9_f) & (~is_nu8_f) & ((tier_f <= 2) | is_bb_hat5_f)
    print("\n=== T2a: LOCK hits_9 = w0_shrunk, FREE clean B->B & B->8 (M0[8]) + 3 crowns ===", flush=True)
    test_lock("T2a_lockH9_M08", h8_free_clean, use_env8=True, use_m8b=False)

    print("\n=== T2b: LOCK hits_9 = w0_shrunk, FREE clean B->B & B->8 (m8_b) + 3 crowns ===", flush=True)
    test_lock("T2b_lockH9_m8b", h8_free_clean, use_env8=True, use_m8b=True)
    print(f"\nDone diag_18b in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
