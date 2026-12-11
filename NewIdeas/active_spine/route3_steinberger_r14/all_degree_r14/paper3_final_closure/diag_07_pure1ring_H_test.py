#!/usr/bin/env python3
"""
Diagnostic 07 (~40 seconds):
  THE GAME-CHANGER TEST!
  We saw in O1.I2 that `152` `tier == 2` rules touching `H = {8, 9+}` (`t2 -> 89` and `t2 nu=8`)
  were the SOLE cause of 2-ring whack-a-mole on `d = 8, 9, 10` (7,266 open words!).
  If we ZERO ALL `tier == 2` rules touching `H` (`h89 | nu8`), then:
    - EVERY `d = 8, 9, 10..14` word is 100% PURE 1-RING (ZERO 2-ring dependence -> 1 exact row per word,
      ZERO whack-a-mole on `H` EVER!!).
    - We can even enforce ALL `25,395` `d = 8` words simultaneously via active-set in 0.05s!

  Tests (on ALL `81,267` shells in `paper3_zero_t3_state.pkl` + ALL `25,395` `d=8` words!):
    1. Pure-1-ring `H` + `tier <= 2` on `(B, B)` + `8BB + 9BB + BBB` + `CAP_5G` (32 EPs) on `81,267` shells
    2. Same + ALL `25,395` `d = 8` words enforced simultaneously!!
    3. (If #2 > 0): Same + ALL `86` EPs!
    4. (If #2 > 0): Same + `t2 -> 89` with `w >= 0` ONLY (still zero cheating on `d=8,9`? Note: `w >= 0` on `B->8,9`
       still can fire on `d=8,9` if 2-ring matches, handled by `env9` & `d=8` static UB, so #2 = 0 is MUCH better!).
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

    # Indices in paper3_zero_t3_state.pkl are into active_ks_t2 = flatnonzero(tier_full <= 2)
    active_ks_t2 = np.flatnonzero(tier_full <= 2)
    K_t2 = len(active_ks_t2)
    loc_tier = tier_full[active_ks_t2]
    loc_h89 = h89_full[active_ks_t2]
    loc_nu8 = nu8_full[active_ks_t2]
    # Pure-1-ring H mask inside K_t2:
    pureH_mask = ~((loc_tier == 2) & (loc_h89 | loc_nu8))
    pureH_cols = np.flatnonzero(pureH_mask).tolist()
    t2_to_pH = {k: i for i, k in enumerate(pureH_cols)}
    K_pH = len(pureH_cols)
    pH_basis = [hb_basis[int(active_ks_t2[k])] for k in pureH_cols]
    pH_units = [unit_rules_full[int(active_ks_t2[k])] for k in pureH_cols]
    pH_w0 = np.array([float(hb_w0[int(active_ks_t2[k])]) if loc_tier[k] <= 1 else 0.0 for k in pureH_cols], dtype=np.float64)
    print(f"Pure-1-ring-H basis: K_pH={K_pH} (dropped {K_t2 - K_pH} H-touching tier-2 rules; ZERO tier-3!)", flush=True)

    # Exact env9 on pH_basis (100% 1-ring! ek9 only has ~11 wide-1-ring sp[5..7] vars -> keep u9 cleanly!)
    ek9, tg9, _, rows9 = build_cell_coupled_3g_envelope(9, pH_basis, pH_units, rsst8_plain)
    env9_seen = {}
    for tid, r8_c, rd in rows9:
        sig = (tid, tuple(sorted(rd.items())))
        if sig not in env9_seen or r8_c > env9_seen[sig]:
            env9_seen[sig] = r8_c
    env9_rows = [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in env9_seen.items()]
    print(f"env9: u9={len(ek9)} (all pure 1-ring!), dedup rows={len(env9_rows)}", flush=True)

    # Load all 81,267 shells from paper3_zero_t3_state.pkl & deduplicate under pureH_cols!
    with open(P3 / "paper3_zero_t3_state.pkl", "rb") as f:
        st = pickle.load(f)
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]; sh_seams = st["shell_seams"]; raws = st["raw_shell_store"]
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
    by_d_u = Counter(int(raws[i]["d"]) for i in uniq_sh)
    print(f"81,267 shells collapsed to {len(uniq_sh):,} unique pure-1-ring-H shells: {dict(sorted(by_d_u.items()))} [{time.time()-t0:.1f}s]", flush=True)

    # Build ALL 25,395 EXACT pure-1-ring d=8 word rows!!
    t1 = time.time()
    unit_by_nu_tgt = defaultdict(list)
    for k_p, rls in enumerate(pH_units):
        nu = rls[0][0]
        lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, lo), min(9, hi) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_p, rls))
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    d8_ip = [0]; d8_ix = []; d8_dt = []
    d8_fip = [0]; d8_fix = []; d8_fdt = []
    for lk in w8_all:
        fit = gfp._make_sym_fitter(8, lk)
        rd = Counter()
        for i in range(8):
            for col, rls in unit_by_nu_tgt.get((8, min(9, lk[i])), ()):
                for rl in rls:
                    res_f = fit(True, i, rl)
                    if res_f is not None:
                        assert len(res_f[1]) == 0, f"Unexpected 2-ring cond on d=8: {res_f}"
                        rd[col] -= 1
            if lk[i] <= 8:
                for col, rls in unit_by_nu_tgt.get((lk[i], 8), ()):
                    for rl in rls:
                        res_f = fit(False, i, rl)
                        if res_f is not None:
                            assert len(res_f[1]) == 0, f"Unexpected 2-ring cond on ->8: {res_f}"
                            rd[col] += 1
        for col, v in sorted(rd.items()):
            if v != 0:
                d8_ix.append(col); d8_dt.append(float(v))
        d8_ip.append(len(d8_ix))
        for cid, mult in sorted(corner_c6_ids_for_word(8, lk, c6_id).items()):
            d8_fix.append(cid); d8_fdt.append(float(mult))
        d8_fip.append(len(d8_fix))
    S_d8 = csr_matrix((np.array(d8_dt), np.array(d8_ix, dtype=np.int32), np.array(d8_ip, dtype=np.int32)), shape=(len(w8_all), K_pH))
    F_d8 = csr_matrix((np.array(d8_fdt), np.array(d8_fix, dtype=np.int32), np.array(d8_fip, dtype=np.int32)), shape=(len(w8_all), n_f_tot))
    print(f"Built ALL {len(w8_all):,} EXACT pure-1-ring d=8 rows in {time.time()-t1:.2f}s (0 2-ring conds!)!", flush=True)

    # Build S_sh, F_sh, sm_sh, b0_sh for uniq_sh + FC_all for all 34,989 alive crowns
    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
    b0_sh = np.empty(len(uniq_sh)); sm_sh = np.empty((len(uniq_sh), M))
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
        b0_sh[j] = b0; sm_sh[j] = sh_seams[idx]
    S_sh = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(len(uniq_sh), K_pH))
    F_sh = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(len(uniq_sh), n_f_tot))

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

    def run_activeset_pure_z(label, include_all_d8=False):
        ts = time.time()
        if include_all_d8:
            # Drop d=8 shells from uniq_sh and append ALL 25,395 exact d=8 word rows!
            non8 = [j for j, idx in enumerate(uniq_sh) if int(raws[idx]["d"]) != 8]
            S_tot = sp_vstack([S_sh[non8], S_d8], format="csr")
            F_tot = sp_vstack([F_sh[non8], F_d8], format="csr")
            sm_tot = np.vstack([sm_sh[non8], np.zeros((len(w8_all), M))])
            b0_tot = np.concatenate([b0_sh[non8], np.full(len(w8_all), -2.0)])
            d_tot = np.array([int(raws[uniq_sh[j]]["d"]) for j in non8] + [8] * len(w8_all), dtype=np.int32)
        else:
            S_tot, F_tot, sm_tot, b0_tot = S_sh, F_sh, sm_sh, b0_sh
            d_tot = np.array([int(raws[idx]["d"]) for idx in uniq_sh], dtype=np.int32)
        ntot = S_tot.shape[0]

        off_w = 0; off_al = K_pH; off_z = K_pH + M; off_u9 = off_z + 1; off_f = off_u9 + len(ek9); nvars = off_f + n_f_tot
        c = np.zeros(nvars); c[off_z] = 1.0
        bnds = [(-2.5, 2.5)] * K_pH + [(0.0, 1.0)] * M + [(0.0, None)] + [(0.0, None)] * len(ek9) + [(-1.0, 1.0)] * n_f_tot
        # env9 core: w[k] - u9[i] <= 0, and sum val * w/u - z <= CAP_5G - r8_c!
        ri = []; cj = []; vl = []; rb = []; rs = 0
        for i_u, k_u in enumerate(ek9):
            ri.extend([rs, rs]); cj.extend([off_w + k_u, off_u9 + i_u]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
        for tid, r8_c, rd in env9_rows:
            for (kind, iv), val in rd.items():
                ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_u9 + iv)); vl.append(val)
            ri.append(rs); cj.append(off_z); vl.append(-1.0); rb.append(CAP_5G - r8_c); rs += 1
        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
        b_core = np.array(rb)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        # Active set!
        act_sh = set(range(0, ntot, max(1, ntot // 5000)))
        act_fc = set(range(0, len(rb_fc), 12))
        for rnd in range(15):
            tr = time.time()
            ia = np.array(sorted(act_sh), dtype=np.int32)
            ifc = np.array(sorted(act_fc), dtype=np.int32)
            Sa = S_tot[ia].tocoo(); Fa = F_tot[ia].tocoo(); sma = sm_tot[ia]
            sr, sc = np.nonzero(sma)
            A_sh = csc_matrix(
                (np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(len(ia), -1.0)]),
                 (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(len(ia), dtype=np.int32)]),
                  np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(len(ia), off_z, dtype=np.int32)]))),
                shape=(len(ia), nvars),
            )
            FCa = FC_all[ifc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(len(ifc), nvars))
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"),
                          b_ub=np.concatenate([-b0_tot[ia], b_fc_all[ifc], b_core]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-7})
            assert res.success, res.message
            w_v = res.x[off_w:off_w + K_pH]; a_v = np.maximum(0.0, res.x[off_al:off_al + M]); a_v /= a_v.sum()
            f_v = res.x[off_f:off_f + n_f_tot]; z_v = float(res.x[off_z])
            viol_sh = (S_tot @ w_v + F_tot @ f_v + b0_tot + sm_tot @ a_v) - z_v
            viol_fc = (FC_all @ f_v) - b_fc_all
            mv_sh = float(viol_sh.max()); mv_fc = float(viol_fc.max())
            new_sh = np.flatnonzero(viol_sh > 2e-5)
            new_sh = np.array([int(i) for i in new_sh if int(i) not in act_sh], dtype=np.int32)
            new_fc = np.flatnonzero(viol_fc > 2e-5)
            new_fc = np.array([int(i) for i in new_fc if int(i) not in act_fc], dtype=np.int32)
            print(f"  [{label}] rnd={rnd:2d} na={len(ia):5d} nfc={len(ifc):5d} z={z_v:+.6f} max_v=({mv_sh:.5f},{mv_fc:.5f}) +({len(new_sh)},{len(new_fc)}) [{time.time()-tr:.1f}s]", flush=True)
            if len(new_sh) == 0 and len(new_fc) == 0:
                if z_v > 1e-4:
                    y_a = -res.ineqlin.marginals[:len(ia)]
                    nz = np.flatnonzero(y_a > 1e-4)
                    by_d_y = Counter()
                    for ii in nz: by_d_y[int(d_tot[ia[int(ii)]])] += float(y_a[ii])
                    print(f"    DUAL by_d (sum={y_a.sum():.4f}): { {d: round(v, 4) for d, v in sorted(by_d_y.items())} }", flush=True)
                break
            if len(new_sh) > 0:
                act_sh.update(new_sh[np.argsort(-viol_sh[new_sh])[:3000]].tolist())
            if len(new_fc) > 0:
                act_fc.update(new_fc[np.argsort(-viol_fc[new_fc])[:3000]].tolist())
        print(f"==> [{label}] FINAL z_pure = {z_v:+.6f} (total_rows={ntot:,}) [{time.time()-ts:.1f}s]\n", flush=True)
        return z_v

    run_activeset_pure_z("1. PURE-1-RING-H on 81k shells", include_all_d8=False)
    run_activeset_pure_z("2. PURE-1-RING-H + ALL 25,395 d=8!", include_all_d8=True)
    print(f"Done in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
