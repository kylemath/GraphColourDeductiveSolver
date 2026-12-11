#!/usr/bin/env python3
"""
Diagnostic 25b: Exact dissection of the `z_pure = +0.000402` dual barrier across ALL 124,573 shells!
  Why `diag_25` got 0.000000 on `y > 1e-8`: dropping 12,454 tiny-dual rows allowed `+45.4` shell
  violations (`1e-9 * 45.4` summed > `4e-4`).
  Here we run FULL active-set over ALL 124,573 shells (seeded with `supp_pos` + `active_fc_set`):
    1. FAST `9B`-crown tests (~35s each, monotonicity: z(all) <= z(9B)):
       - `A1_free_fg_CAP5G_9B` (ONLY `d >= 15` hard cap `CAP_5G = 0.59994` on 5-grams; baseline `m8_b`)
       - `A2_free_m8_9B` (free `m8_cap = 1.5`; baseline `fg_tight9`)
       - `A3_free_both_9B` (BOTH free `fg = CAP_5G` AND free `m8 = 1.5`)
    2. Exact `K1_baseline_all` reproduction (`z_pure = +0.000402`) + exact dump of top 25 binding
       `env8` / `env9` / `fg5` triples carrying the `41.3%` envelope dual mass!
    3. If `A3_free_both_9B` STILL has `z > 1e-5`, escalate to `A3_free_both_all`, `K5_86EP_9B`, `K6_ALLK_9B`!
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
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_airtight_hb_basis_bb_hat567_h23,
    build_exact_5g_h23_coupling,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import load_crown12_9BB, load_crown12_BBB

CAP_5G = 0.59994


def main():
    t0 = time.time()
    db = np.load(P3 / "v4_dual_barrier.npz")
    y_sh_saved = db["y_sh"]
    supp_pos = np.flatnonzero(y_sh_saved > 0.0).astype(np.int32)
    supp_e6 = np.flatnonzero(y_sh_saved > 1e-6).astype(np.int32)
    st = pickle.load(open(P3 / "paper3_v4_locked8_state.pkl", "rb"))
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]
    sh_seams = np.array(st["shell_seams"], dtype=np.float64)
    ns = len(sh_rows)
    saved_fc = set(st["active_fc_set"])
    print(f"Loaded state: ns={ns:,}, supp(>0)={len(supp_pos):,}, supp(>1e-6)={len(supp_e6):,}, saved_z={float(db['z_pure']):+.6f}", flush=True)

    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

    b8367, _, _, _ = build_airtight_hb_basis_8367(); K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23(); K_full = len(hb_basis)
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

    is_bb_hat5_f = (np.arange(K_full) >= K_8367) & (np.arange(K_full) < K_base) & (tier_f == 3) & is_hat5_only_f
    active_nb = np.flatnonzero((np.arange(K_full) < K_base) & ((tier_f <= 2) | is_bb_hat5_f)).tolist()
    active_h23 = list(range(K_base, K_full))
    active_ks = active_nb + active_h23
    K_nb = len(active_nb); K = len(active_ks)
    loc_b = [hb_basis[k] for k in active_ks]; loc_u = [unit_rules_full[k] for k in active_ks]
    loc_nu8 = is_nu8_f[active_ks]; loc_h9 = hits_9_f[active_ks]
    loc_br = (hits_8_f | hits_9_f)[active_ks] & has_hf_f[active_ks] & (~has_sp3_f[active_ks])
    loc_w0 = np.array([float(hb_w0[k]) for k in active_ks])

    envs_base = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain) for td in (8, 9)}
    M0_base = {}
    for td in (8, 9):
        ek_f, tg_f, tid_f, rows_f = envs_base[td]
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0_base[td] = (tid_f, np.minimum(m0, CAP_5G if td == 9 else 10.0))

    envs = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_b[:K_nb], loc_u[:K_nb], rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            sig = (tid, tuple(sorted(rd.items())))
            if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
        envs[td] = (ek, tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
    ek8, tg8, tid8_m, env8_rows = envs[8]; ek9, tg9, tid9_m, env9_rows = envs[9]
    fg_list, _, fg_rows = build_exact_5g_h23_coupling(loc_u, K_nb, tid9_m)

    m8_b = np.array([float(M0_base[8][1][M0_base[8][0][tg]]) for tg in tg8])
    for i, tg in enumerate(tg8):
        if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)): m8_b[i] = max(m8_b[i], 0.24)
        elif tg[1] <= 7 and min(tg[0], tg[2]) >= 8: m8_b[i] = max(m8_b[i], 0.50)

    _tight9 = {
        (7, 5, 7): CAP_5G, (7, 6, 7): 0.330, (6, 5, 7): CAP_5G, (7, 7, 7): 0.330,
        (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
        (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
        (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
        (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
    }
    fg_tight9 = np.array([
        min(CAP_5G, max(float(M0_base[9][1][M0_base[9][0][tg9[tid]]]), _tight9.get(tg9[tid], float(M0_base[9][1][M0_base[9][0][tg9[tid]]]) + 0.02)))
        for tid, _ in fg_rows
    ])

    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    pat_min_slack = {}
    for lk in w8_all:
        inc = sum(float(m8_b[tid8_m[(min(lk[(i-1)%8],lk[(i+1)%8]), lk[i], max(lk[(i-1)%8],lk[(i+1)%8]))]]) for i in range(8) if lk[i] <= 8)
        q_stat = -2.0 + inc
        sl = (-q_stat - 0.002) if q_stat < -0.002 else 0.0
        c8_cnt = corner_c6_ids_for_word(8, lk, c6_id)
        if c8_cnt:
            sig = tuple(sorted(c8_cnt.items()))
            if sig not in pat_min_slack or sl < pat_min_slack[sig]: pat_min_slack[sig] = sl
    ip_fc = [0]; ix_fc = []; dt_fc = []; rb_fc = []
    for ka, kb, kc in alive_8bb:
        for cid, mult in Counter((ka, kb, kc)).items(): ix_fc.append(cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    n_alive_8bb = len(alive_8bb)
    for kb, kc in alive_9bb:
        for cid, mult in Counter((kb, kc)).items(): ix_fc.append(n_c8 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for tup in alive_bbb:
        for cid, mult in Counter(tup).items(): ix_fc.append(n_c8 + n_c9 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    n_alive_fc = len(rb_fc)
    for sig, sl in pat_min_slack.items():
        for cid, mult in sig: ix_fc.append(cid); dt_fc.append(float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(sl)
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc)
    FC_9B = FC_all[n_alive_8bb:n_alive_fc, n_c8:].tocsr()
    b_fc_9B = b_fc_all[n_alive_8bb:n_alive_fc]

    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
    for idx in range(ns):
        for k, v in sh_rows[idx][0].items(): ix.append(k); dt.append(v)
        ip.append(len(ix))
        for cid, mult in sh_fcnts[idx].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
    S_all = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(ns, K))
    F_all = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(ns, n_f_tot))
    F_9B = F_all[:, n_c8:].tocsr()
    b0_all = np.array([r[1] for r in sh_rows], dtype=np.float64)
    M = sh_seams.shape[1]

    def solve_full_as(name: str, free_fg=False, free_m8=False, crown_mode="9B", dump_dual=False):
        ts = time.time()
        m8_cap = np.full(len(tg8), 1.5) if free_m8 else m8_b
        fg_cap = np.full(len(fg_rows), CAP_5G) if free_fg else fg_tight9
        if crown_mode == "none":
            nf = 0; F_u = None; FC_u = None; b_fc_u = None
        elif crown_mode == "9B":
            nf = n_c9 + n_cb; F_u = F_9B; FC_u = FC_9B; b_fc_u = b_fc_9B
        else:
            nf = n_f_tot; F_u = F_all; FC_u = FC_all; b_fc_u = b_fc_all

        off_w = 0; off_al = K; off_z = K + M
        off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8); off_u9 = off_m8 + len(tg8); off_m9 = off_u9 + len(ek9)
        off_f = off_m9 + len(tg9); nvars = off_f + nf
        c = np.zeros(nvars); c[off_z] = 1.0
        bnds = []
        for k in range(K):
            w0 = float(loc_w0[k])
            if loc_nu8[k] and not loc_h9[k]: bnds.append((w0, w0))
            elif loc_nu8[k] and loc_h9[k]: bnds.append((0.0, max(0.0, w0)))
            else: bnds.append((w0 - 2.8, min(w0, w0 + 2.8) if loc_br[k] else (w0 + 2.8)))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_cap[i])) for i in range(len(tg8))]
        bnds += [(0.0, None)] * len(ek9) + [(-2.0, 3.0)] * len(tg9)
        if nf > 0: bnds += [(-0.8, 0.8)] * nf

        ri = []; cj = []; vl = []; rb = []; rs = 0; rmeta = []
        for tag, ek_t, off_ut, off_mt, tg_t, rows_t in (("8", ek8, off_u8, off_m8, tg8, env8_rows), ("9", ek9, off_u9, off_m9, tg9, env9_rows)):
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs]); cj.extend([off_w + k, off_ut + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rmeta.append(("u"+tag, tg_t[0])); rs += 1
            for tid, r8_c, rd in rows_t:
                for (kind, iv), val in rd.items():
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_mt + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rmeta.append(("env"+tag, tg_t[tid])); rs += 1
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
            for k_h, mult in h23_terms:
                ri.append(rs); cj.append(off_w + k_h); vl.append(float(mult))
            ri.append(rs); cj.append(off_z); vl.append(-1.0)
            rb.append(float(fg_cap[fid])); rmeta.append(("fg5", (tg9[tid], float(fg_cap[fid])))); rs += 1
        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
        b_core = np.array(rb)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        act_sh = set(supp_pos.tolist())
        if crown_mode == "9B":
            act_fc = set(range(FC_9B.shape[0]))
        elif crown_mode == "all":
            act_fc = set(saved_fc)
        else:
            act_fc = set()

        for rnd in range(10):
            tr = time.time()
            idx_a = np.array(sorted(act_sh), dtype=np.int32); na = len(idx_a)
            Sa = S_all[idx_a].tocoo(); sma = sh_seams[idx_a]; sr, sc = np.nonzero(sma)
            if nf > 0:
                ifc = np.array(sorted(act_fc), dtype=np.int32); nfc = len(ifc)
                Fa = F_u[idx_a].tocoo()
                A_sh = csc_matrix((np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                                   (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                                    np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                                  shape=(na, nvars))
                FCa = FC_u[ifc].tocoo()
                A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars))
                A_ub = sp_vstack([A_sh, A_fc, A_core], format="csc")
                b_ub = np.concatenate([-b0_all[idx_a], b_fc_u[ifc], b_core])
            else:
                nfc = 0
                A_sh = csc_matrix((np.concatenate([Sa.data, sma[sr, sc], np.full(na, -1.0)]),
                                   (np.concatenate([Sa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                                    np.concatenate([off_w + Sa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                                  shape=(na, nvars))
                A_ub = sp_vstack([A_sh, A_core], format="csc")
                b_ub = np.concatenate([-b0_all[idx_a], b_core])

            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-5})
            if not res.success:
                res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                              method="highs-ipm", options={"run_crossover": True, "ipm_optimality_tolerance": 1e-5})
            assert res.success, res.message
            w_v = res.x[:K]; a_v = res.x[off_al:off_al + M]; z_v = float(res.x[off_z])
            f_v = res.x[off_f:off_f + nf] if nf > 0 else np.zeros(0)
            v_sh = S_all @ w_v + (F_u @ f_v if nf > 0 else 0.0) + b0_all + sh_seams @ a_v - z_v
            nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 3e-5) if int(i) not in act_sh], dtype=np.int32)
            if nf > 0 and crown_mode == "all":
                v_fc = (FC_u @ f_v) - b_fc_u
                nfc_n = np.array([int(i) for i in np.flatnonzero(v_fc > 3e-5) if int(i) not in act_fc], dtype=np.int32)
            else:
                nfc_n = np.empty(0, dtype=np.int32)
            print(f"    [{name} r={rnd} na={na} nfc={nfc} z={z_v:+.6f} +({len(nsh)},{len(nfc_n)}) dt={time.time()-tr:.1f}s]", flush=True)
            if len(nsh) == 0 and len(nfc_n) == 0:
                break
            if len(nsh) > 0: act_sh.update(nsh[np.argsort(-v_sh[nsh])[:3000]].tolist())
            if len(nfc_n) > 0: act_fc.update(nfc_n[np.argsort(-v_fc[nfc_n])[:3500]].tolist())

        print(f"  ==> [{name:24s}] CONVERGED z_pure={z_v:+.6f} |f|={(np.abs(f_v).max() if nf>0 else 0.0):.3f} [{time.time()-ts:.1f}s]", flush=True)
        if dump_dual and res.ineqlin is not None and res.ineqlin.marginals is not None:
            y = -res.ineqlin.marginals
            y_sh = y[:na]; y_fc = y[na:na + nfc]; y_core = y[na + nfc:]
            print(f"    Dual mass: y_sh={y_sh.sum():.4f}, y_fc={y_fc.sum():.4f}, y_core={y_core.sum():.4f}", flush=True)
            by_tag = defaultdict(float)
            for idx_c in np.flatnonzero(y_core > 1e-5):
                tag, info = rmeta[int(idx_c)]
                if tag == "fg5": by_tag[("fg5", info[0], round(info[1], 4))] += float(y_core[idx_c])
                elif tag == "env8": by_tag[("env8", info, round(float(m8_cap[tid8_m[info]]), 4))] += float(y_core[idx_c])
                elif tag == "env9": by_tag[("env9", info, 0.0)] += float(y_core[idx_c])
            print("    Top 25 binding envelope triples (env8 / fg5 / env9):")
            for (tag, tg, capv), yv in sorted(by_tag.items(), key=lambda x: -x[1])[:25]:
                print(f"      {tag:6s} {str(tg):12s} cap={capv:.4f}: y={yv:.5f}")
            # Also check variable upper/lower bound duals on m8!
            if res.upper is not None and res.upper.marginals is not None:
                ym8 = -res.upper.marginals[off_m8:off_m8 + len(tg8)]
                print(f"    Top 15 binding m8 UPPER BOUNDS (sum={ym8.sum():.4f}):")
                for i in np.argsort(-ym8)[:15]:
                    if ym8[i] > 1e-4:
                        print(f"      m8_ub  {str(tg8[int(i)]):12s} cap={m8_cap[int(i)]:.4f}: y={ym8[int(i)]:.5f}")
        return z_v

    print("\n=== PHASE 1: FAST 9B-CROWN KNOBS ON ALL 124,573 SHELLS ===", flush=True)
    z_a1 = solve_full_as("A1_free_fg_CAP5G_9B", free_fg=True, free_m8=False, crown_mode="9B")
    z_a2 = solve_full_as("A2_free_m8_9B", free_fg=False, free_m8=True, crown_mode="9B")
    z_a3 = solve_full_as("A3_free_both_9B", free_fg=True, free_m8=True, crown_mode="9B")

    print("\n=== PHASE 2: EXACT K1_baseline_all DUAL BREAKDOWN ===", flush=True)
    z_k1 = solve_full_as("K1_baseline_all", free_fg=False, free_m8=False, crown_mode="all", dump_dual=True)

    if z_a3 > 1e-5:
        print("\n=== PHASE 3: A3_free_both_all (ALL 3 CROWNS) ===", flush=True)
        solve_full_as("A3_free_both_all", free_fg=True, free_m8=True, crown_mode="all", dump_dual=True)

    print(f"\nDone diag_25b in {time.time()-t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
