#!/usr/bin/env python3
"""
Exact Converged Priority 1 Verdict Probe (`probe_p1_verdict.py`)
================================================================
Tests STRICTLY CONVERGED (`mv_fc < 1e-3`, `mv_fg8 < 1e-3`, `mv_fg9 < 1e-3`) pure feasibility
(`margin = 0.0`, `M = 53` exact-Z certified EPs, tiny `1e-3` proximal tie-breaker on `|w - w_cur|`
dominated `1e6x` by `c_z = 1000.0`, then re-verified with pure `c = e_z` if `z > 5e-5`!) of:
  - ALL 338 universe `d = 5` pentagons (`318` non-uncond) encoded via exact Junction-Tree EF (`w <= 2`)
  - PLUS tightest unique-word `d = 6, 7, 8, 9` binding shells from `fresh_hbw0_state.pkl` (`1,000` and `2,500`)
  - PLUS exact `FC`, `Fg8`, `Fg9` converged to `< 1e-3`!
across `bool2ring`, `full`, and `full_free8` (and `full_unbounded` if any barrier triggers!).

Whenever `z > 5e-5` triggers, re-solves with PURE `c = e_z` (zero tie-breaker), peels the exact
Junction-Tree dual flows into concrete 2-ring shells, checks & refines any lazy wide Pure-D
clauses, verifies exact seam gradients, and saves the exact concrete barrier certificate!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
import time
import numpy as np
from scipy.sparse import coo_matrix, csc_matrix, csr_matrix, vstack as sp_vstack

ATTACK_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(ATTACK_DIR))
import solve_r14_compact_jt_lp as s
import generate_from_first_principles as gfp


def test_regime_converged(ctx: dict, regime: str, n_tight_6789: int = 1000,
                          threads: int = 8, time_limit: float = 140.0) -> dict:
    t0 = time.time()
    eks, fks, ep_data = ctx["eks"], ctx["fks"], ctx["ep_data"]
    edge5_id, face12_id = ctx["edge5_id"], ctx["face12_id"]
    n_be, n_bf, M = len(eks), len(fks), len(ep_data)
    K = ctx["K"]
    n_c8, n_c9, n_cb, n_f_tot = ctx["n_c8"], ctx["n_c9"], ctx["n_cb"], ctx["n_f_tot"]

    w_lo, w_hi, free_ks, w_fixed, CAP_5G, box_rad, _ = s.build_regime_bounds(ctx, regime)
    Kf = len(free_ks)
    k_to_free = np.full(K, -1, dtype=np.int32)
    for j, k in enumerate(free_ks):
        k_to_free[int(k)] = j

    BE_MAT = np.array([[float(ep["be_lp"][k]) / s.SCALE_FIN for k in eks] for ep in ep_data], dtype=np.float64)
    BF_MAT = np.array([[float(ep["bf_lp"][k]) / s.SCALE_FIN for k in fks] for ep in ep_data], dtype=np.float64)
    TAU_MAT = np.array([[float(v) / s.SCALE_FIN for v in ep["tau_lp"]] for ep in ep_data], dtype=np.float64)

    w5_raw = [list(w) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w5_tasks = [(idx, 5, lk) for idx, lk in enumerate(w5_raw)]
    active_export_ks = set(int(k) for k in free_ks) | set(int(k) for k in np.flatnonzero(np.abs(w_fixed) > 1e-12))

    extra_clauses: dict[int, list[list[tuple[int, int]]]] = defaultdict(list)
    _, ef_d5, msg_d5 = s.export_words_ef(ctx, w5_tasks, max_clause_w=2, max_bag_prod=200000, allowed_ks=active_export_ks)
    print(f"\n=== REGIME={regime} (Kf={Kf}/{K}, M={M}, n_tight={n_tight_6789}) | d=5: {msg_d5} ===", flush=True)

    st = ctx["st"]
    w_cur = np.clip(st["w_cur"].astype(np.float64), w_lo, w_hi)
    f_cur = st["f_cur"].astype(np.float64)
    a_base = st["alpha_cur"].astype(np.float64)
    a_cur = np.zeros(M, dtype=np.float64); a_cur[:len(a_base)] = a_base; a_cur /= a_cur.sum()
    be0 = BE_MAT.T @ a_cur; bf0 = BF_MAT.T @ a_cur; tau0 = TAU_MAT.T @ a_cur

    best_per_word = {}
    for idx, (d_m, lk_t) in enumerate(st["shell_meta"]):
        if d_m <= 5:
            continue
        coeffs, b0 = st["shell_rows"][idx]
        val = b0 + sum(v * float(w_cur[k]) for k, v in coeffs.items())
        for cid, mult in st["shell_fcnts"][idx].items():
            val += mult * float(f_cur[cid])
        if d_m <= 7 and max(lk_t) >= 8:
            ge, gf, gt = s.exact_seam_gradient_for_shell(d_m, list(lk_t), st["raw_shell_store"][idx]["witness_shell"], edge5_id, face12_id)
            for ei, v in ge.items(): val += v * float(be0[ei])
            for fi, v in gf.items(): val += v * float(bf0[fi])
            for ti in range(3): val += gt[ti] * float(tau0[ti])
        prev = best_per_word.get((d_m, lk_t))
        if prev is None or val > prev[0]:
            best_per_word[(d_m, lk_t)] = (val, idx)

    top_sh_idx = [idx for _, idx in sorted(best_per_word.values(), key=lambda x: -x[0])[:n_tight_6789]]
    ip = [0]; ix = []; dt = []
    fip = [0]; fix = []; fdt = []
    gip = [0]; gix = []; gdt = []
    b_sh = np.empty(len(top_sh_idx), dtype=np.float64)
    for pos, idx in enumerate(top_sh_idx):
        coeffs, b0 = st["shell_rows"][idx]
        c_fix = 0.0
        for k, v in coeffs.items():
            j = int(k_to_free[k])
            if j >= 0: ix.append(j); dt.append(v)
            else: c_fix += v * float(w_fixed[k])
        ip.append(len(ix))
        b_sh[pos] = -b0 - c_fix
        for cid, mult in st["shell_fcnts"][idx].items():
            fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
        raw = st["raw_shell_store"][idx]
        if int(raw["d"]) <= 7 and max(raw["link"]) >= 8:
            ge, gf, gt = s.exact_seam_gradient_for_shell(int(raw["d"]), list(raw["link"]), raw["witness_shell"], edge5_id, face12_id)
        else:
            ge, gf, gt = ({}, {}, (0.0, 0.0, 0.0))
        for ei, v in ge.items(): gix.append(ei); gdt.append(float(v))
        for fi, v in gf.items(): gix.append(n_be + fi); gdt.append(float(v))
        for ti in range(3):
            if gt[ti]: gix.append(n_be + n_bf + ti); gdt.append(float(gt[ti]))
        gip.append(len(gix))
    na = len(top_sh_idx)
    S_sh = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(na, Kf))
    F_sh = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(na, n_f_tot))
    G_sh = csr_matrix((np.array(gdt), np.array(gix, dtype=np.int32), np.array(gip, dtype=np.int32)), shape=(na, n_be + n_bf + 3))

    fg_data = ctx["fg_data"]
    Fg8_all = fg_data["Fg8"]; c0_8 = fg_data["c0_8"]; fid_8 = fg_data["fid_8"]; M8_0 = fg_data["M8_0"]; arg8 = fg_data["arg8"]
    Fg9_all = fg_data["Fg9"]; c0_9 = fg_data["c0_9"]; fid_9 = fg_data["fid_9"]; M9_0 = fg_data["M9_0"]; arg9 = fg_data["arg9"]
    n_fg = len(fg_data["fg_list"])
    M9_anchor = np.minimum(CAP_5G, M9_0)
    Fg8_free = Fg8_all[:, free_ks].tocsr(); Fg9_free = Fg9_all[:, free_ks].tocsr()
    b_fg8_base = -c0_8 - (Fg8_all @ w_fixed)
    b_fg9_base = -c0_9 - (Fg9_all @ w_fixed)
    active_fg8_set = set(st["active_fg8_set"]) | set(int(x) for x in arg8.tolist())
    active_fg9_set = set(st["active_fg9_set"]) | set(int(x) for x in arg9.tolist())

    ip_fc = [0]; ix_fc = []; dt_fc = []
    for ka, kb, kc in ctx["alive_8bb"]:
        for cid, mult in Counter((ka, kb, kc)).items(): ix_fc.append(cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc))
    for kb, kc in ctx["alive_9bb"]:
        for cid, mult in Counter((kb, kc)).items(): ix_fc.append(n_c8 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc))
    for tup in ctx["alive_bbb"]:
        for cid, mult in Counter(tup).items(): ix_fc.append(n_c8 + n_c9 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc))
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(ip_fc) - 1, n_f_tot))
    active_fc_set = set(st["active_fc_set"])

    for ref_it in range(4):
        ok_wids = [wid for wid, _, _ in w5_tasks if ef_d5[wid]["status"] == "OK"]
        # Use proximal split w = w_cur + dp - dm (ZERO L1 rows!! Zero Cholesky blowup!!)
        # Wait: keep w directly and use tiny tw? No—w = w_cur + dp - dm adds ZERO rows and ONLY 1-to-1 linear cost!
        # Even cleaner: keep `w` + tiny `tw` (2*Kf rows is only 2 nnz/row, ZERO fill-in!) with c[off_z] = 1000.0, c[tw] = 1e-3!
        off_w = 0; off_f = Kf; off_tw = off_f + n_f_tot; off_tf = off_tw + Kf
        off_al = off_tf + n_f_tot; off_be = off_al + M; off_bf = off_be + n_be
        off_tau = off_bf + n_bf; off_dm8 = off_tau + 3; off_dm9 = off_dm8 + n_fg; off_z = off_dm9 + n_fg
        off_tb0 = off_z + 1

        tb_sig = {}; tb_list = []; wmap = {}
        for wid in ok_wids:
            wm = []
            for wt, bet, bft, taut in ef_d5[wid]["tbs"]:
                fw = tuple((int(k_to_free[k]), c) for k, c in wt if k_to_free[k] >= 0)
                cf = sum(float(c) * float(w_fixed[k]) for k, c in wt if k_to_free[k] < 0)
                if not fw and not bet and not bft and not taut:
                    wm.append((-1, cf))
                else:
                    sig = (fw, bet, bft, taut)
                    if sig not in tb_sig:
                        tb_sig[sig] = len(tb_list); tb_list.append(sig)
                    wm.append((tb_sig[sig], cf))
            wmap[wid] = wm
        n_tb = len(tb_list); off_m0 = off_tb0 + n_tb
        m_off = {}; n_m = 0; n_jt = 0
        for wid in ok_wids:
            for u, bg in enumerate(ef_d5[wid]["bags"]):
                m_off[(wid, u)] = off_m0 + n_m; n_m += bg["n_sep"]; n_jt += bg["n_st"]
            n_jt += 1
        nvars = off_m0 + n_m
        inv_s = 1.0 / float(s.SCALE_FIN)

        jr, jc, jd = [], [], []
        b_jt = np.empty(n_jt, dtype=np.float64)
        jt_slices = {}; jt_root_idx = {}
        rp = 0
        for wid in ok_wids:
            ew = ef_d5[wid]; wm = wmap[wid]; bags = ew["bags"]
            bsl = []
            for u, bg in enumerate(bags):
                r0 = rp; mu = m_off[(wid, u)]; co = [m_off[(wid, c)] for c in bg["children"]]
                for si in range(bg["n_st"]):
                    rhs = -bg["r_int"][si] * inv_s
                    jr.append(rp); jc.append(mu + bg["sep_ids"][si]); jd.append(-1.0)
                    for ci, csid in enumerate(bg["child_sids"][si]):
                        jr.append(rp); jc.append(co[ci] + csid); jd.append(1.0)
                    for tbid in bg["fired_tbs"][si]:
                        qid, cf = wm[tbid]; rhs -= cf
                        if qid >= 0: jr.append(rp); jc.append(off_tb0 + qid); jd.append(1.0)
                    b_jt[rp] = rhs; rp += 1
                bsl.append((r0, rp))
            jt_slices[wid] = bsl
            rhs = -ew["c0_int"] * inv_s
            for k, c in ew["uncond_w"]:
                j = int(k_to_free[k])
                if j >= 0: jr.append(rp); jc.append(off_w + j); jd.append(float(c))
                else: rhs -= float(c) * float(w_fixed[k])
            for cid, mult in ctx["combined_crown_cnt"](ew["d"], ew["link"]).items():
                jr.append(rp); jc.append(off_f + cid); jd.append(float(mult))
            if bags: jr.append(rp); jc.append(m_off[(wid, len(bags) - 1)]); jd.append(1.0)
            jr.append(rp); jc.append(off_z); jd.append(-1.0)
            b_jt[rp] = rhs; jt_root_idx[wid] = rp; rp += 1
        A_jt = coo_matrix((jd, (jr, jc)), shape=(n_jt, nvars)).tocsc()

        n_eq_seam = 1 + n_be + n_bf + 3
        n_eq = n_eq_seam + n_tb
        er, ec, ed = [], [], []
        for m in range(M): er.append(0); ec.append(off_al + m); ed.append(1.0)
        for ei in range(n_be):
            er.append(1 + ei); ec.append(off_be + ei); ed.append(1.0)
            for m in np.flatnonzero(np.abs(BE_MAT[:, ei]) > 1e-15): er.append(1 + ei); ec.append(off_al + int(m)); ed.append(-float(BE_MAT[m, ei]))
        for fi in range(n_bf):
            er.append(1 + n_be + fi); ec.append(off_bf + fi); ed.append(1.0)
            for m in np.flatnonzero(np.abs(BF_MAT[:, fi]) > 1e-15): er.append(1 + n_be + fi); ec.append(off_al + int(m)); ed.append(-float(BF_MAT[m, fi]))
        for ti in range(3):
            er.append(1 + n_be + n_bf + ti); ec.append(off_tau + ti); ed.append(1.0)
            for m in np.flatnonzero(np.abs(TAU_MAT[:, ti]) > 1e-15): er.append(1 + n_be + n_bf + ti); ec.append(off_al + int(m)); ed.append(-float(TAU_MAT[m, ti]))
        for qid, (fw, bet, bft, taut) in enumerate(tb_list):
            rr = n_eq_seam + qid
            er.append(rr); ec.append(off_tb0 + qid); ed.append(1.0)
            for j, c in fw: er.append(rr); ec.append(off_w + j); ed.append(-float(c))
            for ei, c in bet: er.append(rr); ec.append(off_be + ei); ed.append(-float(c))
            for fi, c2x in bft: er.append(rr); ec.append(off_bf + fi); ed.append(-0.5 * float(c2x))
            for ti, c in taut: er.append(rr); ec.append(off_tau + ti); ed.append(-float(c))
        A_eq = coo_matrix((ed, (er, ec)), shape=(n_eq, nvars)).tocsc()
        b_eq = np.zeros(n_eq); b_eq[0] = 1.0

        Sa = S_sh.tocoo(); Fa = F_sh.tocoo(); Ga = G_sh.tocoo()
        A_sh = csc_matrix(
            (np.concatenate([Sa.data, Fa.data, Ga.data, np.full(na, -1.0)]),
             (np.concatenate([Sa.row, Fa.row, Ga.row, np.arange(na, dtype=np.int32)]),
              np.concatenate([off_w + Sa.col, off_f + Fa.col, off_be + Ga.col, np.full(na, off_z, dtype=np.int32)]))),
            shape=(na, nvars),
        )

        # Tiny proximal L1 tie-breaker around (w_cur, f_cur) so Fg8/Fg9 converges in 1-2 rounds!
        n_wf = Kf + n_f_tot
        idx_wf = np.arange(n_wf, dtype=np.int32)
        A_l1 = csc_matrix(
            (np.concatenate([np.ones(n_wf), -np.ones(n_wf), -np.ones(n_wf), -np.ones(n_wf)]),
             (np.concatenate([idx_wf, idx_wf, n_wf + idx_wf, n_wf + idx_wf]),
              np.concatenate([idx_wf, off_tw + idx_wf, idx_wf, off_tw + idx_wf]))),
            shape=(2 * n_wf, nvars),
        )
        wf_0 = np.concatenate([w_cur[free_ks], f_cur])
        b_l1 = np.concatenate([wf_0, -wf_0])

        c_reg = np.zeros(nvars)
        c_reg[off_z] = 1000.0
        c_reg[off_tw:off_tw + Kf] = 1e-3
        c_reg[off_tf:off_tf + n_f_tot] = 1e-3
        c_reg[off_dm8:off_dm8 + n_fg] = 1e-2
        c_reg[off_dm9:off_dm9 + n_fg] = 1e-2

        c_pure = np.zeros(nvars); c_pure[off_z] = 1.0

        f_bound = 2.5 if regime == "full_unbounded" else 0.75
        bnds = (
            [(float(w_lo[k]), float(w_hi[k])) for k in free_ks]
            + [(-f_bound, f_bound)] * n_f_tot
            + [(0.0, 2.0 * box_rad + 0.1)] * Kf
            + [(0.0, 2.0 * f_bound + 0.1)] * n_f_tot
            + [(0.0, 1.0)] * M
            + [(-2.5, 2.5)] * (n_be + n_bf + 3)
            + [(0.0, 1.0)] * n_fg
            + [(0.0, max(0.0, CAP_5G - float(M9_anchor[i]))) for i in range(n_fg)]
            + [(0.0, None)]
            + [(-35.0, 35.0)] * (n_tb + n_m)
        )

        z_final = 1.0; converged = False
        A_ub_last = None; b_ub_last = None
        for rnd in range(8):
            ts = time.time()
            idx_fc = np.array(sorted(active_fc_set), dtype=np.int32); nfc = len(idx_fc)
            idx_g8 = np.array(sorted(active_fg8_set), dtype=np.int32); ng8 = len(idx_g8)
            idx_g9 = np.array(sorted(active_fg9_set), dtype=np.int32); ng9 = len(idx_g9)
            FCa = FC_all[idx_fc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars))
            G8a = Fg8_free[idx_g8].tocoo()
            A_g8 = csc_matrix((np.concatenate([G8a.data, np.full(ng8, -1.0)]),
                               (np.concatenate([G8a.row, np.arange(ng8, dtype=np.int32)]),
                                np.concatenate([off_w + G8a.col, off_dm8 + fid_8[idx_g8]]))), shape=(ng8, nvars))
            G9a = Fg9_free[idx_g9].tocoo()
            A_g9 = csc_matrix((np.concatenate([G9a.data, np.full(ng9, -1.0), np.full(ng9, -1.0)]),
                               (np.concatenate([G9a.row, np.arange(ng9, dtype=np.int32), np.arange(ng9, dtype=np.int32)]),
                                np.concatenate([off_w + G9a.col, off_dm9 + fid_9[idx_g9], np.full(ng9, off_z, dtype=np.int32)]))), shape=(ng9, nvars))
            A_ub = sp_vstack([A_jt, A_sh, A_fc, A_g8, A_g9, A_l1], format="csc")
            b_ub = np.concatenate([b_jt, b_sh, np.zeros(nfc), M8_0[fid_8[idx_g8]] + b_fg8_base[idx_g8],
                                   M9_anchor[fid_9[idx_g9]] + b_fg9_base[idx_g9], b_l1])
            x, rd_ub, rd_eq, msg = s.solve_lp_fast(c_reg, A_ub, b_ub, A_eq, b_eq, bnds, method="ipm",
                                                   time_limit=time_limit, threads=threads, disp=False, crossover=False, tol=5e-6)
            if x is None:
                print(f"  [ref{ref_it}.r{rnd}] FAILED ({time.time()-ts:.1f}s): {msg}", flush=True)
                return {"regime": regime, "n_tight": n_tight_6789, "status": "lp_failed", "msg": msg}
            w_out = w_fixed.copy(); w_out[free_ks] = x[off_w:off_w + Kf]
            f_out = x[off_f:off_f + n_f_tot]
            dm8_out = x[off_dm8:off_dm8 + n_fg]; dm9_out = x[off_dm9:off_dm9 + n_fg]
            z_final = float(x[off_z])
            v_fc = FC_all @ f_out
            v_g8 = (Fg8_all @ w_out + c0_8) - (M8_0[fid_8] + dm8_out[fid_8])
            v_g9 = (Fg9_all @ w_out + c0_9) - (M9_anchor[fid_9] + dm9_out[fid_9] + z_final)
            mv_fc = float(v_fc.max()); mv_g = max(float(v_g8.max()), float(v_g9.max()))
            add_f = [int(i) for i in np.flatnonzero(v_fc > 1e-4) if int(i) not in active_fc_set]
            add_g8 = []; pg8 = Counter()
            for i in sorted([int(r) for r in np.flatnonzero(v_g8 > 1e-4) if int(r) not in active_fg8_set], key=lambda r: -v_g8[r]):
                fi = int(fid_8[i])
                if pg8[fi] < 3: add_g8.append(i); pg8[fi] += 1
                if len(add_g8) >= 1200: break
            add_g9 = []; pg9 = Counter()
            for i in sorted([int(r) for r in np.flatnonzero(v_g9 > 1e-4) if int(r) not in active_fg9_set], key=lambda r: -v_g9[r]):
                fi = int(fid_9[i])
                if pg9[fi] < 3: add_g9.append(i); pg9[fi] += 1
                if len(add_g9) >= 1200: break
            print(f"  [ref{ref_it}.r{rnd}] rows={A_ub.shape[0]:,} nnz={A_ub.nnz+A_eq.nnz:,} z={z_final:+.6f} "
                  f"+fc={len(add_f)} +g={len(add_g8)+len(add_g9)} mv=({mv_fc:+.5f},{mv_g:+.5f}) [{time.time()-ts:.1f}s]", flush=True)
            A_ub_last, b_ub_last = A_ub, b_ub
            if mv_fc < 5e-4 and mv_g < 5e-4:
                converged = True
                break
            active_fc_set.update(add_f[:4000]); active_fg8_set.update(add_g8); active_fg9_set.update(add_g9)

        if not converged:
            print(f"  [WARN] REGIME={regime} did not converge Fg8/Fg9 within 8 rounds!", flush=True)
            return {"regime": regime, "n_tight": n_tight_6789, "status": "unconverged", "z_last": z_final}

        if z_final <= 5e-5:
            print(f"*** REGIME={regime} (n_tight={n_tight_6789}): STRICTLY CONVERGED FEASIBLE (z=0.000000, mv<5e-4) [{time.time()-t0:.1f}s] ***", flush=True)
            return {"regime": regime, "n_tight": n_tight_6789, "status": "CONVERGED_FEASIBLE", "z_pure": z_final, "elapsed_s": round(time.time() - t0, 1)}

        # z_final > 5e-5 -> Re-solve with PURE c = e_z (NO L1 tie-breaker!) on the converged active set for exact Farkas duals!
        ts_p = time.time()
        A_ub_pure = A_ub_last[:A_ub_last.shape[0] - A_l1.shape[0], :]
        b_ub_pure = b_ub_last[:len(b_ub_last) - len(b_l1)]
        xp, rd_ub_p, rd_eq_p, msgp = s.solve_lp_fast(c_pure, A_ub_pure, b_ub_pure, A_eq, b_eq, bnds, method="ipm",
                                                     time_limit=time_limit, threads=threads, disp=False, crossover=False, tol=1e-7)
        if xp is None:
            return {"regime": regime, "n_tight": n_tight_6789, "status": "pure_solve_failed", "msg": msgp}
        z_pure = float(xp[off_z])
        print(f"  [PURE-VERIFY] z_pure = {z_pure:+.6f} [{time.time()-ts_p:.1f}s]", flush=True)
        if z_pure <= 5e-5:
            return {"regime": regime, "n_tight": n_tight_6789, "status": "CONVERGED_FEASIBLE", "z_pure": z_pure, "elapsed_s": round(time.time() - t0, 1)}

        y_ub = np.maximum(0.0, -rd_ub_p)
        y_jt = y_ub[:n_jt]; y_sh = y_ub[n_jt:n_jt + na]
        n_act_w = 0; n_peel = 0; n_ok_c = 0; n_blk = 0
        new_blk = defaultdict(list)
        peeled_shells = []
        for wid in ok_wids:
            yr = float(y_jt[jt_root_idx[wid]])
            if yr <= 1e-8: continue
            n_act_w += 1
            ew = ef_d5[wid]
            yb = [y_jt[r0:r1] for (r0, r1) in jt_slices[wid]]
            peeled = s.peel_dual_shells_from_ef(ew, yb, yr)
            n_peel += len(peeled)
            for lam, blks in peeled:
                ok_l, pl = s.lift_block_shell_or_find_blocking_clauses(ew, blks)
                if ok_l:
                    n_ok_c += 1; peeled_shells.append((lam, ew["d"], ew["link"], pl))
                else:
                    n_blk += 1
                    for cl_vc in pl:
                        if cl_vc not in extra_clauses[wid] and cl_vc not in new_blk[wid]:
                            new_blk[wid].append(cl_vc)
        n_act_sh = int((y_sh > 1e-8).sum())
        print(f"  [BARRIER-AUDIT ref{ref_it}] z_pure={z_pure:+.6f} | act_d5_JT={n_act_w}, act_6789_flat={n_act_sh}, "
              f"peeled={n_peel} (concrete_ok={n_ok_c}, wide_blocked={n_blk})", flush=True)
        if n_blk > 0:
            re_w = []
            for wid, cls in new_blk.items():
                extra_clauses[wid].extend(cls)
                ew = ef_d5[wid]; re_w.append((wid, ew["d"], ew["link"]))
            _, ef_re, msg_re = s.export_words_ef(ctx, re_w, max_clause_w=2, max_bag_prod=200000, allowed_ks=active_export_ks,
                                                 extra_clauses={wid: extra_clauses[wid] for wid, _, _ in re_w})
            for wid, ew in ef_re.items(): ef_d5[wid] = ew
            print(f"  [LAZY-REFINE] Re-exported {len(re_w)} words: {msg_re}", flush=True)
            continue

        gE_eq = rd_eq_p[1:1 + n_be]; gF_eq = rd_eq_p[1 + n_be:1 + n_be + n_bf]; gT_eq = rd_eq_p[1 + n_be + n_bf:1 + n_be + n_bf + 3]
        print(f"*** REGIME={regime}: CONCRETE PURE-D-AVOIDING FARKAS BARRIER z_pure={z_pure:+.6f} "
              f"(act_d5={n_act_w}, act_flat={n_act_sh}, peeled_concrete={n_ok_c}, ||g_E||_1={np.abs(gE_eq).sum():.4f}) ***", flush=True)
        out_p = ATTACK_DIR / f"verdict_barrier_{regime}_{n_tight_6789}.json"
        out_p.write_text(json.dumps({
            "regime": regime, "n_tight": n_tight_6789, "z_pure": z_pure, "M": M,
            "n_act_d5_jt": n_act_w, "n_act_flat": n_act_sh, "n_peeled_concrete": n_ok_c,
            "gE_l1": float(np.abs(gE_eq).sum()), "gF_l1": float(np.abs(gF_eq).sum()),
            "peeled_d5": [{"lam": lam, "d": dd, "link": lk, "shell": {str(k): v for k, v in sh.items()}} for lam, dd, lk, sh in peeled_shells[:80]],
        }, indent=2), encoding="utf-8")
        return {"regime": regime, "n_tight": n_tight_6789, "status": "CONCRETE_BARRIER", "z_pure": z_pure,
                "n_act_d5_jt": n_act_w, "n_act_flat": n_act_sh, "n_peeled_concrete": n_ok_c,
                "elapsed_s": round(time.time() - t0, 1)}

    return {"regime": regime, "n_tight": n_tight_6789, "status": "ref_cap"}


def main() -> int:
    t0 = time.time()
    ctx = s.load_all_context(t0)
    results = []
    for reg, nt in [("bool2ring", 1000), ("full", 1000), ("full", 2500)]:
        res = test_regime_converged(ctx, reg, n_tight_6789=nt, threads=8, time_limit=140.0)
        results.append(res)
        # If `full` hits a concrete barrier, immediately test `full_free8` AND `full_unbounded`!
        if reg == "full" and res.get("status") == "CONCRETE_BARRIER":
            for extra_reg in ("full_free8", "full_unbounded"):
                results.append(test_regime_converged(ctx, extra_reg, n_tight_6789=nt, threads=8, time_limit=140.0))

    summary = {"regime_verdicts": results, "elapsed_s": round(time.time() - t0, 1)}
    out_json = ATTACK_DIR / "p1_verdict_summary.json"
    out_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== SAVED {out_json} [{time.time()-t0:.1f}s] ===", flush=True)
    print(json.dumps(summary, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
