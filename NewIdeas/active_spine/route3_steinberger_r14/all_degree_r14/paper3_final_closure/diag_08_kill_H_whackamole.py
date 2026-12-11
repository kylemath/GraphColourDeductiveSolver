#!/usr/bin/env python3
"""
Diagnostic 08 (~60 seconds):
  KILLING `H`-ZONE 2-RING WHACK-A-MOLE ONCE AND FOR ALL!
  We just discovered why `d = 8, 9, 10` reopened 7,266 words in O1.I2:
    Even `tier == 1` rules on `u in B -> v in H` constrain `sp[0], sp[4], sp[5], sp[6]` of `u`,
    which lie in `v`'s 2-ring! O1.I2 put `478` NEGATIVE weights (`L1 = 17.05`, down to `-0.499`)
    on those rules to cheat existing `d = 8, 9` witness shells, and B&B immediately dodged them!

  Here we test FOUR clean zero-tier-3, pure-1-ring-on-H formulations on all 81,267 shells:
    1. Pure-1-ring-H (`ZERO t2 on H`, `ZERO t3` everywhere!) on all 80,241 unique shells
    2. Pure-1-ring-H + `w[k] >= 0` on ALL `tier == 1` `B -> 8, 9` rules (ZERO negative 2-ring-to-H!)
    3. Pure-1-ring-H + EXACT `M_8` envelope (`env8`) closing ALL 25,395 `d = 8` words statically!
       (Wait: note some `d=8` words are Pure-D reducible on 2-ring, so we check `z_pure` BOTH on
        ALL 25,395 `d=8` words AND on non-reducible `d=8` words!)
    4. Pure-1-ring-H + `w[k] >= 0` on ALL `tier == 1` `B -> 8, 9` + `M_8` on ALL 25,395 `d=8` words
       + `M_9` on ALL 5,220 active `d=9` words!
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
from hb_airtight_basis import build_airtight_hb_basis_bb_hat567_h23
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import load_crown12_9BB, load_crown12_BBB

CAP_5G = 0.59992


def main():
    t0 = time.time()
    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

    _, _, _, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    ep_data = [ep for ep in ep_data_all if ep["name"] in keep_names]
    M = len(ep_data)

    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23()
    K_full = len(hb_basis)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)
    rsst8_plain = defaultdict(list)
    for rl in ev.expand_signed_schemas(br.build_phi_rsst8_schemas()):
        rsst8_plain[rl[0]].append(rl)

    tier_full = np.zeros(K_full, dtype=np.int32)
    h89_full = np.zeros(K_full, dtype=bool)
    nu8_full = np.zeros(K_full, dtype=bool)
    for k, sc in enumerate(hb_basis):
        nu8_full[k] = (sc[1] == 8)
        has_hf = False
        for ck, v in sc[3]:
            if ck == ".sp" and v[0] == 2 and v[2] >= 8: h89_full[k] = True
            if ck in (".hat", ".fan"): has_hf = True
        if has_hf:
            is_b = all((v[1], v[2]) in ((5, 7), (8, 9)) if ck == ".hat" else (v[2], v[3]) in ((5, 7), (8, 9))
                       for ck, v in sc[3] if ck in (".hat", ".fan"))
            tier_full[k] = 2 if is_b else 3
        elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in sc[3]):
            tier_full[k] = 1

    active_ks_t2 = np.flatnonzero(tier_full <= 2)
    loc_tier = tier_full[active_ks_t2]
    loc_h89 = h89_full[active_ks_t2]
    loc_nu8 = nu8_full[active_ks_t2]
    pureH_mask = ~((loc_tier == 2) & (loc_h89 | loc_nu8))
    pureH_cols = np.flatnonzero(pureH_mask).tolist()
    t2_to_pH = {k: i for i, k in enumerate(pureH_cols)}
    K_pH = len(pureH_cols)
    pH_basis = [hb_basis[int(active_ks_t2[k])] for k in pureH_cols]
    pH_units = [unit_rules_full[int(active_ks_t2[k])] for k in pureH_cols]
    pH_tier = np.array([int(loc_tier[k]) for k in pureH_cols], dtype=np.int32)
    pH_h89 = np.array([bool(loc_h89[k]) for k in pureH_cols], dtype=bool)
    pH_nu8 = np.array([bool(loc_nu8[k]) for k in pureH_cols], dtype=bool)
    pH_t1_to89 = (pH_tier == 1) & pH_h89 & (~pH_nu8)
    print(f"K_pH={K_pH}, pH_t1_to89={int(pH_t1_to89.sum())}, pH_t0_to89={int(((pH_tier==0) & pH_h89 & (~pH_nu8)).sum())}", flush=True)

    # Exact envelopes env8 and env9 on pH_basis!
    envs = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, pH_basis, pH_units, rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            sig = (tid, tuple(sorted(rd.items())))
            if sig not in seen or r8_c > seen[sig]:
                seen[sig] = r8_c
        envs[td] = (ek, tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
        print(f"  env{td}: u={len(ek)}, tg={len(tg)}, dedup_rows={len(envs[td][3])}", flush=True)

    # Load all 81,267 shells & deduplicate under pureH_cols
    with open(P3 / "paper3_zero_t3_state.pkl", "rb") as f:
        st = pickle.load(f)
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]; sh_seams = st["shell_seams"]; raws = st["raw_shell_store"]
    act_d9_words = sorted(st["act_by_d"][9])
    best_sh = {}
    for idx in range(len(sh_rows)):
        rd, b0 = sh_rows[idx]
        rd_p = tuple(sorted((t2_to_pH[k], v) for k, v in rd.items() if k in t2_to_pH))
        sm = sh_seams[idx]
        sm_r = tuple(round(x, 6) for x in sm) if any(sm) else ()
        fc_t = tuple(sorted(sh_fcnts[idx].items()))
        sig = (rd_p, sm_r, fc_t)
        if sig not in best_sh or b0 > best_sh[sig][0]:
            best_sh[sig] = (float(b0), idx)
    uniq_sh = [idx for _, idx in best_sh.values()]
    n_sh = len(uniq_sh)

    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
    b0_sh = np.empty(n_sh); sm_sh = np.empty((n_sh, M)); d_sh = np.empty(n_sh, dtype=np.int32)
    for j, idx in enumerate(uniq_sh):
        rd, b0 = sh_rows[idx]
        for k, v in rd.items():
            kp = t2_to_pH.get(k)
            if kp is not None:
                ix.append(kp); dt.append(v)
        ip.append(len(ix))
        for cid, mult in sh_fcnts[idx].items():
            fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
        b0_sh[j] = b0; sm_sh[j] = sh_seams[idx]; d_sh[j] = int(raws[idx]["d"])
    S_sh = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(n_sh, K_pH))
    F_sh = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(n_sh, n_f_tot))

    # Build ALL 25,395 static M_8 d=8 rows AND all 5,220 static M_9 d=9 rows!
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    tid8 = envs[8][2]; tid9 = envs[9][2]
    out8_by_tgt = defaultdict(list)
    for kp in range(K_pH):
        if pH_nu8[kp]:
            rls = pH_units[kp]
            lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
            for td in range(max(5, lo), min(9, hi) + 1):
                out8_by_tgt[td].append((kp, rls))
    d8_m8_rows = []
    for lk in w8_all:
        mc = Counter()
        for i in range(8):
            if lk[i] <= 8:
                mc[tid8[(min(lk[(i - 1) % 8], lk[(i + 1) % 8]), lk[i], max(lk[(i - 1) % 8], lk[(i + 1) % 8]))]] += 1
        fit = gfp._make_sym_fitter(8, lk)
        oc = Counter()
        for i in range(8):
            for kp, rls in out8_by_tgt.get(min(9, lk[i]), ()):
                for rl in rls:
                    res_f = fit(True, i, rl)
                    if res_f is not None and len(res_f[1]) == 0:
                        oc[kp] += 1
        fc = corner_c6_ids_for_word(8, lk, c6_id)
        d8_m8_rows.append((mc, oc, fc))
    d9_m9_rows = []
    for lk in act_d9_words:
        mc = Counter()
        for i in range(9):
            if lk[i] <= 8:
                mc[tid9[(min(lk[(i - 1) % 9], lk[(i + 1) % 9]), lk[i], max(lk[(i - 1) % 9], lk[(i + 1) % 9]))]] += 1
        d9_m9_rows.append(mc)

    # FC_all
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
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc)

    def run_test(label, nonneg_t1_to89=False, zero_t1_to89=False, use_static_m8=False, use_static_m9=False):
        ts = time.time()
        ek8, tg8, _, rows8 = envs[8]
        ek9, tg9, _, rows9 = envs[9]
        off_w = 0; off_al = K_pH; off_z = K_pH + M; cur = off_z + 1
        off_u9 = cur; cur += len(ek9)
        off_m9 = cur; cur += len(tg9)
        off_u8 = cur; cur += len(ek8) if use_static_m8 else 0
        off_m8 = cur; cur += len(tg8) if use_static_m8 else 0
        off_f = cur; cur += n_f_tot
        nvars = cur

        c = np.zeros(nvars); c[off_z] = 1.0
        bnds = []
        for kp in range(K_pH):
            if zero_t1_to89 and pH_t1_to89[kp]:
                bnds.append((0.0, 0.0))
            elif nonneg_t1_to89 and pH_t1_to89[kp]:
                bnds.append((0.0, 2.5))
            else:
                bnds.append((-2.5, 2.5))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        bnds += [(0.0, None)] * len(ek9) + [(-2.0, CAP_5G)] * len(tg9)
        if use_static_m8:
            bnds += [(0.0, None)] * len(ek8) + [(-2.0, 2.5)] * len(tg8)
        bnds += [(-1.0, 1.0)] * n_f_tot

        # Core: env9 (+ env8 if use_static_m8)
        ri = []; cj = []; vl = []; rb = []; rs = 0
        for i_u, k_u in enumerate(ek9):
            ri.extend([rs, rs]); cj.extend([off_w + k_u, off_u9 + i_u]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
        for tid, r8_c, rd in rows9:
            for (kind, iv), val in rd.items():
                ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_u9 + iv)); vl.append(val)
            ri.extend([rs, rs]); cj.extend([off_m9 + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
        if use_static_m8:
            for i_u, k_u in enumerate(ek8):
                ri.extend([rs, rs]); cj.extend([off_w + k_u, off_u8 + i_u]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            for tid, r8_c, rd in rows8:
                for (kind, iv), val in rd.items():
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_u8 + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_m8 + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
        b_core = np.array(rb)

        # Build unified pool of checkable constraints: shells + (optional static d=8 / d=9)
        keep_sh = np.ones(n_sh, dtype=bool)
        if use_static_m8: keep_sh &= (d_sh != 8)
        if use_static_m9: keep_sh &= (d_sh != 9)
        sh_idx_keep = np.flatnonzero(keep_sh)

        # Build full CSR for the pool (`A_pool @ x <= b_pool`) so active-set check is ONE matrix-vector multiply!
        # Part 1: shells
        S_k = S_sh[sh_idx_keep].tocoo(); F_k = F_sh[sh_idx_keep].tocoo(); sm_k = sm_sh[sh_idx_keep]
        n1 = len(sh_idx_keep)
        sr, sc = np.nonzero(sm_k)
        p_ri = [S_k.row, F_k.row, sr.astype(np.int32), np.arange(n1, dtype=np.int32)]
        p_cj = [off_w + S_k.col, off_f + F_k.col, (off_al + sc).astype(np.int32), np.full(n1, off_z, dtype=np.int32)]
        p_vl = [S_k.data, F_k.data, sm_k[sr, sc], np.full(n1, -1.0)]
        p_rb = [-b0_sh[sh_idx_keep]]
        p_d = [d_sh[sh_idx_keep]]
        cur_r = n1

        if use_static_m8:
            r8_i = []; c8_j = []; v8_l = []
            for wi, (mc, oc, fc) in enumerate(d8_m8_rows):
                r_id = cur_r + wi
                for tid, mult in mc.items(): r8_i.append(r_id); c8_j.append(off_m8 + tid); v8_l.append(float(mult))
                for kp, mult in oc.items(): r8_i.append(r_id); c8_j.append(off_w + kp); v8_l.append(-float(mult))
                for cid, mult in fc.items(): r8_i.append(r_id); c8_j.append(off_f + cid); v8_l.append(float(mult))
                r8_i.append(r_id); c8_j.append(off_z); v8_l.append(-1.0)
            p_ri.append(np.array(r8_i, dtype=np.int32)); p_cj.append(np.array(c8_j, dtype=np.int32)); p_vl.append(np.array(v8_l))
            p_rb.append(np.full(len(d8_m8_rows), 2.0)); p_d.append(np.full(len(d8_m8_rows), 8, dtype=np.int32))
            cur_r += len(d8_m8_rows)

        if use_static_m9:
            r9_i = []; c9_j = []; v9_l = []
            for wi, mc in enumerate(d9_m9_rows):
                r_id = cur_r + wi
                for tid, mult in mc.items(): r9_i.append(r_id); c9_j.append(off_m9 + tid); v9_l.append(float(mult))
                r9_i.append(r_id); c9_j.append(off_z); v9_l.append(-1.0)
            p_ri.append(np.array(r9_i, dtype=np.int32)); p_cj.append(np.array(c9_j, dtype=np.int32)); p_vl.append(np.array(v9_l))
            p_rb.append(np.full(len(d9_m9_rows), 3.0)); p_d.append(np.full(len(d9_m9_rows), 9, dtype=np.int32))
            cur_r += len(d9_m9_rows)

        A_pool = csr_matrix((np.concatenate(p_vl), (np.concatenate(p_ri), np.concatenate(p_cj))), shape=(cur_r, nvars))
        b_pool = np.concatenate(p_rb); d_pool = np.concatenate(p_d)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        act_p = set(range(0, cur_r, max(1, cur_r // 6000)))
        act_fc = set(range(0, len(rb_fc), 12))
        z_v = 1.0
        for rnd in range(15):
            tr = time.time()
            ia = np.array(sorted(act_p), dtype=np.int32)
            ifc = np.array(sorted(act_fc), dtype=np.int32)
            FCa = FC_all[ifc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(len(ifc), nvars))
            res = linprog(c, A_ub=sp_vstack([A_pool[ia].tocsc(), A_fc, A_core], format="csc"),
                          b_ub=np.concatenate([b_pool[ia], b_fc_all[ifc], b_core]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-7})
            assert res.success, res.message
            x = res.x; z_v = float(x[off_z])
            vp = (A_pool @ x) - b_pool
            vf = (FC_all @ x[off_f:off_f + n_f_tot]) - b_fc_all
            mvp = float(vp.max()); mvf = float(vf.max())
            new_p = np.array([int(i) for i in np.flatnonzero(vp > 5e-5) if int(i) not in act_p], dtype=np.int32)
            new_f = np.array([int(i) for i in np.flatnonzero(vf > 5e-5) if int(i) not in act_fc], dtype=np.int32)
            print(f"  [{label}] r={rnd:2d} na={len(ia):5d} nfc={len(ifc):5d} z={z_v:+.6f} mv=({mvp:.5f},{mvf:.5f}) +({len(new_p)},{len(new_f)}) [{time.time()-tr:.1f}s]", flush=True)
            if len(new_p) == 0 and len(new_f) == 0:
                if z_v > 1e-4:
                    y_a = -res.ineqlin.marginals[:len(ia)]
                    by_d_y = Counter()
                    for ii in np.flatnonzero(y_a > 1e-4): by_d_y[int(d_pool[ia[int(ii)]])] += float(y_a[ii])
                    print(f"    DUAL by_d (sum={y_a.sum():.4f}): { {d: round(v, 4) for d, v in sorted(by_d_y.items())} }", flush=True)
                break
            if len(new_p) > 0: act_p.update(new_p[np.argsort(-vp[new_p])[:3000]].tolist())
            if len(new_f) > 0: act_fc.update(new_f[np.argsort(-vf[new_f])[:3000]].tolist())
        print(f"==> [{label}] FINAL z_pure = {z_v:+.6f} [{time.time()-ts:.1f}s]\n", flush=True)
        return z_v

    run_test("1. Pure-1r-H on 80k shells", nonneg_t1_to89=False)
    run_test("2. Pure-1r-H + (t1->89 >= 0) on 80k shells", nonneg_t1_to89=True)
    run_test("3. Pure-1r-H + (t1->89 == 0: PURE t0->89!)", zero_t1_to89=True)
    run_test("4. Pure-1r-H + STATIC M_8 on ALL 25,395 d=8!", use_static_m8=True)
    run_test("5. Pure-1r-H + STATIC M_8 + STATIC M_9 (5220 d=9)!", use_static_m8=True, use_static_m9=True)
    print(f"All done in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
