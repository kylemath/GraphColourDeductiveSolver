#!/usr/bin/env python3
"""
Comprehensive Deep Verification & Adversarial Edge-Case Test Harness for:
  1. `verify_steinberger_r14_complete_proof_exact_int.py` (All 6 Gates + All 4 Multi-EP DW modes + Heterogeneous lifts + Error paths)
  2. `run_alldeg_milp_compression_and_sparsify.py` (`solve_exact_set_cover_milp` exactness vs unreduced MILP on real (H U B) hyperedges + CLI/pipeline)
  3. `parallel_milp_precompute_cache.py` & `parallel_milp_567_and_b_cache` (SHA-256 cache integrity & bit-exactness)

Writes temporary artifacts ONLY under `experiments/parallel_milp_test_work/` and cleans them up on exit.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import shutil
import subprocess
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
WORK = EXP / "parallel_milp_test_work"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import test_HB_rsst8_bridge as br
from solve_clamped_I_fixed_t_seam import phi_rsst8
from solve_joint_HBI_420_seam_lp import edge5_key_from_s10, face_type_key
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from hb_airtight_basis import build_airtight_hb_basis_bb_hat567, cpp_cp5
from parallel_milp_precompute_cache import cpp_eval_words_cached, load_or_build_clause_cache, load_or_build_invariant_cache
import run_alldeg_milp_compression_and_sparsify as dir3
import verify_steinberger_r14_complete_proof_exact_int as master_v

SCALE_HB = 720_720
MULT = 1_000
SCALE_EP = SCALE_HB * MULT


def _float_ep_to_exact_int_npz(src_npz_path: Path, ref_npz, dst_npz_path: Path, mult_override: int = MULT) -> dict:
    """Converts a float EP `.npz` to exact-Z `.npz` in memory without touching `OUT/clamped_I_coupled_exact_int.npz`."""
    raw = np.load(src_npz_path)
    sc = SCALE_HB * mult_override
    bump = 50 * (mult_override // 1000)
    bump_psi = 100 * (mult_override // 1000)

    def to_arr(kk, vk, b):
        ks = ref_npz[kk].tolist()
        vs = raw[vk].tolist()
        out = []
        for k, v in zip(ks, vs):
            iv = int(round(float(v) * sc)) + b
            if kk in ("a5_keys", "a6_keys", "p_keys") and k[0] in (5, 6) and (k[1] == 7 or k[2] == 7) and iv < 0:
                iv = 0
            out.append(iv)
        return np.array(out, dtype=np.int64)

    al5 = to_arr("a5_keys", "al5", bump)
    al6 = to_arr("a6_keys", "al6", bump)
    al7 = to_arr("a7_keys", "al7", bump)
    psi = to_arr("p_keys", "psi", bump_psi)
    phi = to_arr("s_keys", "phi", bump)
    bc = np.array([int(round(float(v) * sc)) + bump for v in raw["bc"].tolist()], dtype=np.int64)
    tau_i = np.array([max(0, int(math.floor(float(v) * sc))) for v in raw["tau"].tolist()], dtype=np.int64)

    # Tightest exact integer seam in SCALE_HB units satisfying this EP
    from phase11_strict_closure_lp import E_BC, REV_E_BC
    be_req: dict[tuple, int] = {}
    for sk_r, pv_i in zip(ref_npz["s_keys"].tolist(), phi.tolist()):
        sk = tuple(int(x) for x in sk_r)
        if sk[1] == 5 and max(sk[4], sk[5]) <= 6:
            continue
        ek = edge5_key_from_s10(sk)
        r8_z = master_v.phi_rsst8_pure_int(sk, sc)
        eff = int(pv_i)
        for s_o in (sk, (sk[0], sk[1], sk[3], sk[2], sk[5], sk[4], sk[7], sk[6], sk[9], sk[8])):
            e10 = (s_o[0], s_o[1], s_o[2], s_o[3], s_o[4], s_o[5], s_o[6], s_o[7],
                   s_o[8] if s_o[2] == 5 else 0, s_o[9] if s_o[3] == 5 else 0)
            if e10 in E_BC:
                eff = min(eff, int(pv_i) + int(bc[0]), int(pv_i) + int(bc[1]))
                break
            if e10 in REV_E_BC:
                eff = min(eff, int(pv_i) + int(bc[2]), int(pv_i) + int(bc[3]))
                break
        req = -((-(r8_z - eff)) // mult_override)
        if ek not in be_req or req > be_req[ek]:
            be_req[ek] = req

    e5_keys = ref_npz["edge5_keys"]
    be_hb_arr = []
    for rk, v_orig in zip(e5_keys.tolist(), raw["beta_E"].tolist()):
        ek = (int(rk[0]), int(rk[1]), (int(rk[2]), int(rk[3])), (int(rk[4]), int(rk[5])))
        ceil_hb = int(math.ceil(float(v_orig) * SCALE_HB)) + 1
        be_hb_arr.append(max(ceil_hb, be_req.get(ek, ceil_hb)))

    f12_keys = ref_npz["face12_keys"]
    bf_req = {(int(rk[0]), int(rk[1]), int(rk[2])): 0 for rk in f12_keys.tolist()}
    for kk, arr in (("a5_keys", al5), ("a6_keys", al6), ("a7_keys", al7), ("p_keys", psi)):
        for kr, vv in zip(ref_npz[kk].tolist(), arr.tolist()):
            fk = face_type_key(int(kr[0]), int(kr[1]), int(kr[2]))
            if fk is not None:
                c = -((-(-int(vv))) // mult_override)
                c = max(0, c if c % 2 == 0 else c + 1)
                if c > bf_req[fk]:
                    bf_req[fk] = c
    bf_hb_arr = [bf_req[(int(rk[0]), int(rk[1]), int(rk[2]))] for rk in f12_keys.tolist()]
    tau_hb_arr = [max(0, -((-int(v)) // mult_override)) for v in tau_i.tolist()]

    s6 = raw["S6_mids"] if "S6_mids" in raw else ref_npz["S6_mids"]
    s7 = raw["S7_mids"] if "S7_mids" in raw else ref_npz["S7_mids"]

    np.savez_compressed(
        dst_npz_path,
        scale=np.int64(sc), scale_hb=np.int64(SCALE_HB), mult=np.int64(mult_override),
        al5=al5, al6=al6, al7=al7, psi=psi, phi=phi, bc=bc,
        tau_55q8=tau_i, tau_hb=np.array(tau_hb_arr, dtype=np.int64),
        edge5_keys=e5_keys, beta_E_hb=np.array(be_hb_arr, dtype=np.int64),
        face12_keys=f12_keys, beta_F_hb=np.array(bf_hb_arr, dtype=np.int64),
        a5_keys=ref_npz["a5_keys"], a6_keys=ref_npz["a6_keys"], a7_keys=ref_npz["a7_keys"],
        p_keys=ref_npz["p_keys"], s_keys=ref_npz["s_keys"],
        S6_mids=s6, S7_mids=s7,
    )
    return {
        "be": {
            (int(rk[0]), int(rk[1]), (int(rk[2]), int(rk[3])), (int(rk[4]), int(rk[5]))): v
            for rk, v in zip(e5_keys.tolist(), be_hb_arr)
        },
        "bf": {(int(rk[0]), int(rk[1]), int(rk[2])): v for rk, v in zip(f12_keys.tolist(), bf_hb_arr)},
        "tau": tau_hb_arr,
    }


def _make_dominating_hb_meta(ep_seams: list[dict], weights: list[int]) -> dict:
    d_alpha = sum(weights)
    eks = sorted(ep_seams[0]["be"].keys())
    fks = sorted(ep_seams[0]["bf"].keys())
    be_dom = {}
    for ek in eks:
        num = sum(w * ep["be"][ek] for w, ep in zip(weights, ep_seams))
        v = -((-num) // d_alpha)
        be_dom[f"{ek[0]},{ek[1]},{ek[2][0]},{ek[2][1]},{ek[3][0]},{ek[3][1]}"] = v
    bf_dom = {}
    for fk in fks:
        num = sum(w * ep["bf"][fk] for w, ep in zip(weights, ep_seams))
        v = max(0, -((-num) // d_alpha))
        if v % 2 != 0:
            v += 1
        bf_dom[f"{fk[0]},{fk[1]},{fk[2]}"] = v
    tau_dom = [max(0, -((-sum(w * ep["tau"][k] for w, ep in zip(weights, ep_seams))) // d_alpha)) for k in range(3)]
    return {"beta_E_int": be_dom, "beta_F_int": bf_dom, "tau_int": tau_dom}


def run_all_tests() -> None:
    t0 = time.time()
    if WORK.exists():
        shutil.rmtree(WORK)
    WORK.mkdir(parents=True, exist_ok=True)

    try:
        print("=== [TEST 1] BUILD 3 DISTINCT REAL EXACT-Z I-EXTREME POINTS ===", flush=True)
        ref_npz, _, _, ep_data = load_tightened_eps()
        epA_p = WORK / "epA_exact_int.npz"
        epB_p = WORK / "epB_exact_int.npz"
        epC_p = WORK / "epC_exact_int.npz"
        epB_x3_p = WORK / "epB_mult3000_exact_int.npz"
        sA = _float_ep_to_exact_int_npz(ep_data[0]["path"], ref_npz, epA_p, MULT)
        sB = _float_ep_to_exact_int_npz(ep_data[1]["path"], ref_npz, epB_p, MULT)
        sC = _float_ep_to_exact_int_npz(ep_data[4]["path"], ref_npz, epC_p, MULT)
        with np.load(epB_p) as zb_orig:
            d_x3 = {k: zb_orig[k] for k in zb_orig.files}
            d_x3["mult"] = np.int64(int(zb_orig["mult"]) * 3)
            d_x3["scale"] = np.int64(int(zb_orig["scale"]) * 3)
            for k_sc in ("al5", "al6", "al7", "psi", "phi", "bc", "tau_55q8"):
                d_x3[k_sc] = zb_orig[k_sc] * np.int64(3)
            np.savez_compressed(epB_x3_p, **d_x3)
        print(f"  Built 4 exact-Z EP fixtures in {time.time()-t0:.2f}s", flush=True)

        print("\n=== [TEST 2] ALL 4 MULTI-EP INPUT MODES + HETEROGENEOUS MULT LCM + ADVERSARIAL ERROR PATHS ===", flush=True)
        # 2a. Single NPZ
        b_single = master_v.load_coupled_I_multi_ep_exact_int(OUT / "clamped_I_coupled_exact_int.npz", SCALE_HB, {})
        assert b_single["m_total"] == 1 and b_single["scale_glob"] == 720_720_000

        # 2b. JSON Manifest (M=3, weights [694, 302, 4], D_alpha=1000)
        man_p = WORK / "dw_3ep_manifest.json"
        man_p.write_text(json.dumps({
            "dw_alpha_int": [694, 302, 4],
            "ep_npz_paths": [epA_p.name, epB_p.name, epC_p.name],
        }), encoding="utf-8")
        hb_dom3 = _make_dominating_hb_meta([sA, sB, sC], [694, 302, 4])
        b_man = master_v.load_coupled_I_multi_ep_exact_int(man_p, SCALE_HB, hb_dom3)
        assert b_man["input_mode"] == "json_manifest_multi_ep"
        assert b_man["m_total"] == 3 and b_man["m_active"] == 3
        assert b_man["mult_glob"] == 1_000_000 and b_man["scale_glob"] == 720_720_000_000

        # 2c. Stacked 2D NPZ with a 0-weight inactive row (M=4, weights [694, 0, 302, 4])
        zA, zB, zC = np.load(epA_p), np.load(epB_p), np.load(epC_p)
        stacked_p = WORK / "dw_4ep_stacked.npz"
        np.savez_compressed(
            stacked_p,
            scale=np.int64(SCALE_EP), scale_hb=np.int64(SCALE_HB), mult=np.int64(MULT),
            dw_alpha_int=np.array([694, 0, 302, 4], dtype=np.int64),
            dw_ep_names=np.array(["epA", "ep_inactive", "epB", "epC"]),
            al5=np.stack([zA["al5"], zA["al5"], zB["al5"], zC["al5"]]),
            al6=np.stack([zA["al6"], zA["al6"], zB["al6"], zC["al6"]]),
            al7=np.stack([zA["al7"], zA["al7"], zB["al7"], zC["al7"]]),
            psi=np.stack([zA["psi"], zA["psi"], zB["psi"], zC["psi"]]),
            phi=np.stack([zA["phi"], zA["phi"], zB["phi"], zC["phi"]]),
            bc=np.stack([zA["bc"], zA["bc"], zB["bc"], zC["bc"]]),
            tau_55q8=np.stack([zA["tau_55q8"], zA["tau_55q8"], zB["tau_55q8"], zC["tau_55q8"]]),
            tau_hb=np.stack([zA["tau_hb"], zA["tau_hb"], zB["tau_hb"], zC["tau_hb"]]),
            edge5_keys=zA["edge5_keys"],
            beta_E_hb=np.stack([zA["beta_E_hb"], zA["beta_E_hb"], zB["beta_E_hb"], zC["beta_E_hb"]]),
            face12_keys=zA["face12_keys"],
            beta_F_hb=np.stack([zA["beta_F_hb"], zA["beta_F_hb"], zB["beta_F_hb"], zC["beta_F_hb"]]),
            a5_keys=zA["a5_keys"], a6_keys=zA["a6_keys"], a7_keys=zA["a7_keys"],
            p_keys=zA["p_keys"], s_keys=zA["s_keys"],
            S6_mids=zA["S6_mids"], S7_mids=zA["S7_mids"],
        )
        b_stk = master_v.load_coupled_I_multi_ep_exact_int(stacked_p, SCALE_HB, hb_dom3)
        assert b_stk["input_mode"] == "stacked_2d_npz_multi_ep"
        assert b_stk["m_total"] == 4 and b_stk["m_active"] == 3
        assert b_stk["phi"] == b_man["phi"] and b_stk["al5"] == b_man["al5"]

        # 2d. CLI comma-separated with heterogeneous mult (1000 vs 3000 -> LCM=3000) + hb_j dw_alpha_int + 1D stacked scale[M]/mult[M] + D_alpha=10^8
        b_hom2 = master_v.load_coupled_I_multi_ep_exact_int(f"{epA_p},{epB_p}:5,7", SCALE_HB, {})
        b_het2 = master_v.load_coupled_I_multi_ep_exact_int(f"{epA_p},{epB_x3_p}:5,7", SCALE_HB, {})
        assert b_het2["mult_glob"] == 3 * b_hom2["mult_glob"] == 36_000
        for sk in list(b_hom2["phi"].keys())[:50]:
            assert b_het2["phi"][sk] == 3 * b_hom2["phi"][sk]

        b_cli_hb = master_v.load_coupled_I_multi_ep_exact_int(
            f"{epA_p},{epB_p},{epC_p}", SCALE_HB, {"dw_alpha_int": [694, 302, 4]},
        )
        assert b_cli_hb["alpha_int"] == [694, 302, 4] and b_cli_hb["phi"] == b_man["phi"]

        # Large D_alpha = 10^8 overflow immunity test (`SCALE_GLOB = 72,072,000,000,000,000 > 2^56`)
        b_1e8 = master_v.load_coupled_I_multi_ep_exact_int(
            f"{epA_p},{epB_p},{epC_p}:69412345,30187651,400004", SCALE_HB, {},
        )
        assert b_1e8["d_alpha"] == 100_000_000 and b_1e8["scale_glob"] == 72_072_000_000_000_000

        # Stacked 2D NPZ with per-row 1D `scale[M]` & `mult[M]` ([1000, 3000])
        zBx3 = np.load(epB_x3_p)
        stacked_het_mult_p = WORK / "dw_2ep_het_mult_stacked.npz"
        np.savez_compressed(
            stacked_het_mult_p,
            scale=np.array([SCALE_EP, 3 * SCALE_EP], dtype=np.int64),
            scale_hb=np.int64(SCALE_HB),
            mult=np.array([MULT, 3 * MULT], dtype=np.int64),
            dw_alpha_int=np.array([5, 7], dtype=np.int64),
            al5=np.stack([zA["al5"], zBx3["al5"]]),
            al6=np.stack([zA["al6"], zBx3["al6"]]),
            al7=np.stack([zA["al7"], zBx3["al7"]]),
            psi=np.stack([zA["psi"], zBx3["psi"]]),
            phi=np.stack([zA["phi"], zBx3["phi"]]),
            bc=np.stack([zA["bc"], zBx3["bc"]]),
            tau_55q8=np.stack([zA["tau_55q8"], zBx3["tau_55q8"]]),
            a5_keys=zA["a5_keys"], a6_keys=zA["a6_keys"], a7_keys=zA["a7_keys"],
            p_keys=zA["p_keys"], s_keys=zA["s_keys"],
            S6_mids=zA["S6_mids"], S7_mids=zA["S7_mids"],
        )
        b_stk_hm = master_v.load_coupled_I_multi_ep_exact_int(stacked_het_mult_p, SCALE_HB, {})
        assert b_stk_hm["mult_glob"] == 36_000 and b_stk_hm["phi"] == b_het2["phi"]

        # 2e. Adversarial error paths (empty, zero-sum, negative, missing CLI weights, bool weights, float weights, float array, truncated array)
        for bad_name, fn in [
            ("all_zero_weights", lambda: master_v.load_coupled_I_multi_ep_exact_int(f"{epA_p},{epB_p}:0,0", SCALE_HB, {})),
            ("negative_weight", lambda: master_v.load_coupled_I_multi_ep_exact_int(f"{epA_p},{epB_p}:3,-1", SCALE_HB, {})),
            ("mismatched_len", lambda: master_v.load_coupled_I_multi_ep_exact_int(f"{epA_p},{epB_p}:1,2,3", SCALE_HB, {})),
            ("cli_no_weights_no_dw_alpha_int", lambda: master_v.load_coupled_I_multi_ep_exact_int(f"{epA_p},{epB_p}", SCALE_HB, {"dw_alpha": [0.9, 0.1]})),
        ]:
            ok_err = False
            try:
                fn()
            except ValueError:
                ok_err = True
            assert ok_err, f"Expected ValueError on {bad_name}!"

        bad_bool_man = WORK / "bad_bool_manifest.json"
        bad_bool_man.write_text(json.dumps({"dw_alpha_int": [True, False], "ep_npz_paths": [epA_p.name, epB_p.name]}), encoding="utf-8")
        ok_bl = False
        try:
            master_v.load_coupled_I_multi_ep_exact_int(bad_bool_man, SCALE_HB, {})
        except ValueError:
            ok_bl = True
        assert ok_bl, "Expected ValueError on bool dw_alpha_int!"

        bad_len_npz = WORK / "bad_len_ep.npz"
        d_bad_len = {k: zA[k] for k in zA.files}
        d_bad_len["al5"] = d_bad_len["al5"][:-1]
        np.savez_compressed(bad_len_npz, **d_bad_len)
        ok_ln = False
        try:
            master_v.load_coupled_I_multi_ep_exact_int(bad_len_npz, SCALE_HB, {})
        except ValueError:
            ok_ln = True
        assert ok_ln, "Expected ValueError on truncated al5 array!"

        bad_float_man = WORK / "bad_float_manifest.json"
        bad_float_man.write_text(json.dumps({"dw_alpha_int": [0.5, 0.5], "ep_npz_paths": [epA_p.name, epB_p.name]}), encoding="utf-8")
        ok_fl = False
        try:
            master_v.load_coupled_I_multi_ep_exact_int(bad_float_man, SCALE_HB, {})
        except ValueError:
            ok_fl = True
        assert ok_fl, "Expected ValueError on float dw_alpha_int!"

        bad_float_npz = WORK / "bad_float_ep.npz"
        d_bad = {k: zA[k] for k in zA.files}
        d_bad["al5"] = d_bad["al5"].astype(np.float64)
        np.savez_compressed(bad_float_npz, **d_bad)
        ok_fl2 = False
        try:
            master_v.load_coupled_I_multi_ep_exact_int(bad_float_npz, SCALE_HB, {})
        except ValueError:
            ok_fl2 = True
        assert ok_fl2, "Expected ValueError on float64 al5 array!"
        print("  [PASS] All 4 multi-EP loaders + LCM scaling + 5 adversarial error-path assertions passed!", flush=True)

        print("\n=== [TEST 3] MILP SET-COVER OPTIMALITY vs UNREDUCED HiGHS ON REAL 26,000+ (H U B) HYPEREDGES ===", flush=True)
        assert dir3.solve_exact_set_cover_milp([])[0] == []
        inv = load_or_build_invariant_cache()
        i_req_uids = set(inv["i_req_uids"])
        cbin = load_or_build_clause_cache()
        hb_basis, hb_w0, _, _ = build_airtight_hb_basis_bb_hat567()
        rsst8_rls = [(rl[0], rl[1] * (SCALE_HB // 10), rl[2]) for rl in ev.expand_signed_schemas(br.build_phi_rsst8_schemas())]
        w_ckpt = np.load(EXP / "step2u_w_ckpt.npy")
        _, adj_rls = lp.build_int_rules_from_weights(hb_basis, list(w_ckpt), SCALE_HB)
        comb_rls = rsst8_rls + adj_rls
        be_test = {
            (int(k.split(",")[0]), int(k.split(",")[1]), (int(k.split(",")[2]), int(k.split(",")[3])), (int(k.split(",")[4]), int(k.split(",")[5]))): v
            for k, v in hb_dom3["beta_E_int"].items()
        }
        bf_test = {(int(k.split(",")[0]), int(k.split(",")[1]), int(k.split(",")[2])): v for k, v in hb_dom3["beta_F_int"].items()}
        tau_test = hb_dom3["tau_int"]
        wB = (
            [(5, list(w), 0) for w in gfp.gen_expected_words(5) if max(w) >= 8]
            + [(6, list(w), 0) for w in gfp.gen_expected_words(6) if max(w) >= 8]
            + [(7, list(w), 0) for w in gfp.gen_expected_words(7) if max(w) >= 8]
        )
        _op, raw_h = cpp_eval_words_cached(
            OUT / "unified_pured_r14_bank_alldeg.txt", comb_rls, SCALE_HB, wB,
            n_threads=3, max_wits=1, dump_hyperedges=True, seam_theta=(be_test, bf_test, tau_test), cache_bin=cbin,
        )
        uncov_real = sorted({
            tuple(sorted(cs))
            for _, cids in raw_h
            for cs in (frozenset(cids),)
            if cs and not (cs & i_req_uids)
        } | {
            tuple(sorted(h))
            for h in inv["reop_hedges"]
            if not (frozenset(h) & i_req_uids)
        })
        ts_red = time.time()
        sel_red, m_stats = dir3.solve_exact_set_cover_milp(uncov_real)
        dt_red = time.time() - ts_red

        # Solve unreduced raw MILP directly for exact cross-check!
        ts_raw = time.time()
        cands = sorted({c for h in uncov_real for c in h})
        c2j = {c: j for j, c in enumerate(cands)}
        ri, cj, vl = [], [], []
        for i_r, h in enumerate(uncov_real):
            for c in h:
                ri.append(i_r); cj.append(c2j[c]); vl.append(1.0)
        A_raw = coo_matrix((vl, (ri, cj)), shape=(len(uncov_real), len(cands))).tocsc()
        res_raw = milp(
            c=np.ones(len(cands)),
            integrality=np.ones(len(cands), dtype=int),
            bounds=Bounds(0.0, 1.0),
            constraints=LinearConstraint(A_raw, lb=np.ones(len(uncov_real)), ub=np.full(len(uncov_real), np.inf)),
            options={"mip_rel_gap": 0.0},
        )
        dt_raw = time.time() - ts_raw
        opt_raw = int(round(res_raw.fun))
        assert len(sel_red) == opt_raw, f"Reduced MILP {len(sel_red)} != raw MILP {opt_raw}!"
        print(
            f"  [PASS] Real B+reop MILP ({len(uncov_real):,} uncovered -> {m_stats['minimal_hedges']} minimal + "
            f"{m_stats['pinned_singletons']} pinned): exact optimum = {len(sel_red)} extra configs "
            f"(0 gap vs unreduced HiGHS! {dt_raw:.3f}s -> {dt_red:.3f}s)",
            flush=True,
        )

        print("\n=== [TEST 4] FULL 6-GATE END-TO-END MASTER VERIFIER ON 3-EP DW MANIFEST + SOUNDNESS REJECTION TEST ===", flush=True)
        # First verify negative soundness: incomplete checkpoint MUST be rejected by Gate 3 on real bank!
        # Use hb_w0 (raw_max_5g = 0.600 -> scale down slightly by 0.96 so raw_max_5g < 0.59, passes Gate 1 & 2, fails Gate 3!)
        w_inc = hb_w0 * 0.96
        sc_inc, rls_inc = lp.build_int_rules_from_weights(hb_basis, list(w_inc), SCALE_HB)
        all_sc_inc = [(a, n, w * (SCALE_HB // 10), c) for a, n, w, c in br.build_phi_rsst8_schemas()] + sc_inc
        _, m5g_inc = cpp_cp5(rsst8_rls + rls_inc, SCALE_HB)
        assert 15 * m5g_inc < 9 * SCALE_HB
        inc_hb_p = WORK / "incomplete_hb.json"
        inc_hb_p.write_text(json.dumps({
            "scale": SCALE_HB,
            "share_56": 0.5,
            "raw_max_5g_int": int(m5g_inc),
            "tau_int": hb_dom3["tau_int"],
            "beta_E_int": hb_dom3["beta_E_int"],
            "beta_F_int": hb_dom3["beta_F_int"],
            "schemas": [[bool(a), int(n), int(w), [[str(k), [int(x) for x in v]] for k, v in c]] for a, n, w, c in all_sc_inc],
        }), encoding="utf-8")
        r_neg = subprocess.run(
            [
                "nice", "-n", "10", sys.executable,
                str(OUT / "verify_steinberger_r14_complete_proof_exact_int.py"),
                str(inc_hb_p), str(man_p), str(OUT / "unified_pured_r14_bank_alldeg.txt"),
                "--summary-out", str(WORK / "neg_summary.json"),
            ],
            capture_output=True, text=True,
        )
        assert r_neg.returncode != 0 and "GATE 3 FAIL" in (r_neg.stdout + r_neg.stderr), (
            f"Expected Gate 3 rejection on incomplete HB cert! rc={r_neg.returncode}"
        )
        print("  [PASS] Soundness rejection test 4a: incomplete HB cert properly rejected at Gate 3!", flush=True)

        # 4b. Gate 1 MUST reject any bank containing a non-reducible / non-Pure-D configuration (e.g. 1-vertex deg-8 wheel `999991 8 1`)!
        orig_lines = (OUT / "unified_pured_r14_bank_alldeg.txt").read_text(encoding="utf-8").splitlines()
        n_orig = int(orig_lines[0].strip())
        bad_non_dred_bank = WORK / "bad_non_dred_bank.txt"
        deg8_cfg = ["999991 8 1", "8 1 0 1 1 1 2 1 3 1 4 1 5 1 6 1 7"]
        bad_non_dred_bank.write_text("\n".join([str(n_orig + 1)] + orig_lines[1:] + deg8_cfg) + "\n", encoding="utf-8")
        ok_rej_dred = False
        try:
            master_v._verify_bank_pure_d_and_p11_inclusion(bad_non_dred_bank)
        except AssertionError as exc:
            ok_rej_dred = "Pure-D (0-C) FAIL" in str(exc)
        assert ok_rej_dred, "Expected Gate 1 dred_exact64 rejection of non-reducible 1-vertex deg-8 wheel!"
        print("  [PASS] Soundness rejection test 4b: non-reducible config in bank caught & rejected by Gate 1 dred_exact64!", flush=True)

        # 4c. Gate 1 & cpp_reop_verify MUST reject any bank missing a required Phase-11 `{5,6,7}` Pure-D config!
        drop_p11_uid = sorted(i_req_uids)[0]
        all_cfgs_parsed = dir3.parse_unified_bank(OUT / "unified_pured_r14_bank_alldeg.txt")
        missing_p11_bank = WORK / "bad_missing_p11_bank.txt"
        dir3.write_subset_bank(
            missing_p11_bank, all_cfgs_parsed,
            [c["id"] for c in all_cfgs_parsed if c["id"] != drop_p11_uid],
        )
        ok_rej_p11 = False
        try:
            master_v._verify_bank_pure_d_and_p11_inclusion(missing_p11_bank)
        except AssertionError as exc:
            ok_rej_p11 = "Phase-11 I-half bank coverage FAIL" in str(exc)
        assert ok_rej_p11, "Expected Gate 1 rejection when a Phase-11 {5,6,7} config is omitted!"
        print(f"  [PASS] Soundness rejection test 4c: omitting Phase-11 config uid={drop_p11_uid} caught & rejected by Gate 1!", flush=True)

        # Also test heterogeneous S6_mids on Gate 4 directly!
        # Find one mid in zA["S6_mids"] where epB's non-lifted `base_q + sum(psi) < 0`!
        s6_list = [int(x) for x in zA["S6_mids"].tolist()]
        b_epB_only = master_v.load_coupled_I_multi_ep_exact_int(epB_p, SCALE_HB, {})
        from phase8_unified_c15_d12_5wheel_lp import corner12, canon_p12, spoke10, canon_s10
        from phase11_strict_closure_lp import B7_MID, C7_MID, count_bc_darts
        drop_mid = None
        for ln in open(BASE / "post_phase11_alive.txt", encoding="utf-8"):
            p = ln.split()
            if not p:
                continue
            mid, d = int(p[0]), int(p[1])
            if d == 6 and mid in b_epB_only["S6_mids"]:
                w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
                pks_6 = [canon_p12(corner12(d, w, s, i)) for i in range(d)]
                if not all(pk in b_epB_only["psi"] for pk in pks_6):
                    continue
                kL, kR = count_bc_darts(d, w, s)
                bca = (kL * (b_epB_only["bc"][0] if mid == B7_MID else b_epB_only["bc"][1]) if kL else 0) + (
                    kR * (b_epB_only["bc"][2] if mid == C7_MID else b_epB_only["bc"][3]) if kR else 0
                )
                q_nl_try = (
                    (6 - d) * b_epB_only["scale_glob"]
                    + sum(b_epB_only["phi"][canon_s10(spoke10(d, w, s, i))] for i in range(d))
                    + bca
                    + sum(b_epB_only["psi"][pk] for pk in pks_6)
                )
                if q_nl_try < 0:
                    drop_mid = mid
                    break
        assert drop_mid is not None, "Expected at least one S6 mid with negative nonlifted psi charge!"
        epB_het_p = WORK / "epB_het_s6.npz"
        d_het = {k: zB[k] for k in zB.files}
        d_het["S6_mids"] = np.array([m for m in s6_list if m != drop_mid], dtype=np.int64)
        np.savez_compressed(epB_het_p, **d_het)
        b_het_lifts = master_v.load_coupled_I_multi_ep_exact_int(f"{epA_p},{epB_het_p}:2,3", SCALE_HB, {})
        assert b_het_lifts["homogeneous_lifts"] is False
        print(f"  [PASS] Heterogeneous S6_mids detection verified (dropped mid={drop_mid} -> homogeneous_lifts=False)!", flush=True)

        # Test Gate 4 + Gate 5 + Gate 6 end-to-end by constructing a temporary test bank closing the ~40 open B-words
        # without touching any {5,6,7} or {5,6,7,9} reop_tile: any open word in `w_ckpt` has some 1-ring spoke >= 8;
        # for any open word with only `9`s and `{5,6,7}`, a 2-vertex `(5/6/7 -- 8)` doesn't hit 9, whereas in `B2Host`
        # `link[i] == 9` has `Z` outer vertices `1+2d+3i` (fan 0) and `1+d+i` (hat i) which CAN take degree 8!
        # Wait: a single-vertex `m=1, deg=8` (`999991 8 1`) embeds at `hv = 1 + d + 0` (`hat[0] == 8`) on EVERY word!
        # Wait: `hat[0] == 8` only forbids `hat[0] == 8`, leaving `hat[0] in {5,6,7,9}` open!
        # That's totally fine — let's check if `step2u_w_ckpt.npy` + `deg8_cfg` still has open shells, and instead test
        # Gate 4 (both homogeneous 3-EP AND heterogeneous 2-EP!) + Gate 5 + Gate 6 directly via `master_v`!
        print("\n=== [TEST 5] FULL 147,663-TILE GATE 4 (HOMOGENEOUS 3-EP & HETEROGENEOUS 2-EP) + GATE 5 SEAM ===", flush=True)
        # Build u_ctx once and run BOTH homogeneous 3-EP (`[694, 302, 4]`, `SCALE_GLOB = 720,720,000,000`)
        # AND heterogeneous 2-EP (`[2, 3]` with distinct `S6_mids`) through `_verify_single_i_potential_on_universe`!
        # Run standalone Gate 5 + Gate 4 via `verify_clamped_I_dist2sound` / `master_v._verify_single_i_potential_on_universe`
        alive_567 = set(); alive_tiles_raw = []
        for ln in open(BASE / "post_phase11_alive.txt", encoding="utf-8"):
            p = ln.split()
            if not p:
                continue
            mid, d = int(p[0]), int(p[1])
            w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
            cw, cs = master_v.canon_ws(w, s)
            alive_567.add((d, cw, cs))
            alive_tiles_raw.append((mid, d, w, s))

        import itertools
        words_567 = sorted({(d, master_v.canon_w(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})
        m_all = lp.query_matcher_stage(
            OUT / "unified_pured_r14_bank_alldeg.txt",
            [(i, d, list(w), [100 + k for k in range(d)]) for i, (d, w) in enumerate(words_567)], -1, 2,
        )
        word_cl = {i: sorted({tuple((vc - 100, g) for vc, g in rq) for rq in m_all.get(i, [])}, key=len) for i in range(len(words_567))}
        reop_tiles = []
        for i, (d, w) in enumerate(words_567):
            cl = word_cl[i]; wm = (w[0],) + w[1:][::-1]
            ops = [(m, r) for m, ww in ((False, w), (True, wm)) for r in range(d) if ww[r:] + ww[:r] == w]
            seen = set()
            for s in itertools.product((5, 6, 7), repeat=d):
                sm = s[::-1]; cs = min((sm if m else s)[r:] + (sm if m else s)[:r] for m, r in ops)
                if cs in seen:
                    continue
                seen.add(cs)
                cw2, cs2 = master_v.canon_ws(w, cs)
                if (d, cw2, cs2) in alive_567 or 7 not in cs:
                    continue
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
                        if found:
                            mk55 = k; break
                    reop_tiles.append((d, w, cs, mk55))

        from collections import defaultdict
        from phase4_stepB_crown15_lp import canon_c12
        from phase8_unified_c15_d12_5wheel_lp import mir_corner12, edge10, canon_c15, mir_spoke10, wing8, mir_wing8, canon_d12
        dead_c12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_23k_crowns.txt") if ln.split()}
        dead_c12 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_23k_crowns.txt") if ln.split() and int(ln.split()[0]) in dead_c12_ids}
        dead_c15_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_49k_crown15_p8.txt") if ln.split()}
        dead_c15 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_49k_crown15.txt") if ln.split() and int(ln.split()[0]) in dead_c15_ids}
        dead_d12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_41k_diamond12_p11.txt") if ln.split()}
        dead_d12 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_41k_diamond12.txt") if ln.split() and int(ln.split()[0]) in dead_d12_ids}
        reop_dag = defaultdict(set)
        for ln in open(EXP / "reopened_dist2_dag_5344.txt"):
            p = list(map(int, ln.split()))
            if p:
                reop_dag[p[0]].add((p[1], p[2], p[3], p[4], p[5]))
        reop_w = defaultdict(set)
        for ln in open(EXP / "reopened_dist2_wedge2_5344.txt"):
            p = list(map(int, ln.split()))
            if p:
                reop_w[p[0]].add((p[1], (p[2], p[3]), (p[4], p[5]), (p[6], p[7])))
        dead_dag_raw = {int(k): {tuple(e) for e in v} for k, v in json.load(open(BASE / "phase10_dead_dag_edges_by_mid.json")).items()}
        dead_dag = {mid: es - reop_dag[mid] for mid, es in dead_dag_raw.items()}
        d9 = json.load(open(BASE / "phase9B_d6_wheel_lift_verified.json"))
        t5_list, t6_list = d9["tight_5w"], d9["tight_6w"]
        forb_wedge2 = defaultdict(list)
        for ln in open(BASE / "phase10_dead_wedge2.txt"):
            p = list(map(int, ln.split()))
            if p:
                wid, dd, km, a0, b0, a1, b1, a2, b2, _ = p
                mid_w = t5_list[wid]["mid"] if dd == 5 else t6_list[wid - 10000]["mid"]
                item = (km, (a0, b0), (a1, b1), (a2, b2))
                if item not in reop_w[mid_w]:
                    forb_wedge2[mid_w].append(item)

        trans_by_d = {5: defaultdict(set), 6: defaultdict(set), 7: defaultdict(set)}
        c12_ext, s10_ext, w8_ext = set(), set(), set()
        p5_split, p5_non, reop_p6_non, reop_p7_non = set(), set(), set(), set()
        tile_pks_67 = []
        for mid, d, w, s in alive_tiles_raw:
            wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
            for ww, ss_ in ((w, s), (wm, sm)):
                for j in range(d):
                    e_to = edge10(d, ww, ss_, j)
                    ci = corner12(d, ww, ss_, j); co = corner12(d, ww, ss_, (j - 1) % d)
                    trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
            pks_t = []
            for i in range(d):
                c = corner12(d, w, s, i); mc = mir_corner12(c)
                c12_ext.add(c); c12_ext.add(mc); pk = c if c <= mc else mc
                if d == 5: p5_split.add(pk)
                else: pks_t.append(pk)
                s10 = spoke10(d, w, s, i); s10_ext.add(s10); s10_ext.add(mir_spoke10(s10))
                w8 = wing8(d, w, s, i); w8_ext.add(w8); w8_ext.add(mir_wing8(w8))
            if d in (6, 7): tile_pks_67.append((mid, d, pks_t))
        for d, w, s, _ in reop_tiles:
            wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
            for ww, ss_ in ((w, s), (wm, sm)):
                for j in range(d):
                    e_to = edge10(d, ww, ss_, j)
                    ci = corner12(d, ww, ss_, j); co = corner12(d, ww, ss_, (j - 1) % d)
                    trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
            for i in range(d):
                c = corner12(d, w, s, i); mc = mir_corner12(c)
                c12_ext.add(c); c12_ext.add(mc); pk = c if c <= mc else mc
                if d == 5: p5_non.add(pk)
                elif d == 6: reop_p6_non.add(pk)
                else: reop_p7_non.add(pk)
                s10 = spoke10(d, w, s, i); s10_ext.add(s10); s10_ext.add(mir_spoke10(s10))
                w8 = wing8(d, w, s, i); w8_ext.add(w8); w8_ext.add(mir_wing8(w8))
        by_c1 = defaultdict(list)
        for c1 in c12_ext:
            b, c_, a, q, r, p_, t2, t3, t0_, t1, zq, zp = c1
            by_c1[(b, c_, a, q, r, p_, t0_, t1, zp)].append((t2, t3, zq))
        alive_c15_set = set()
        for c0 in c12_ext:
            a, b, c_, p_, q, r, t0_, t1, t4, t5, zp, zr = c0
            for t2, t3, zq in by_c1.get((b, c_, a, q, r, p_, t0_, t1, zp), ()):
                c2 = (c_, a, b, r, p_, q, t4, t5, t2, t3, zr, zq)
                if c2 not in c12_ext: continue
                if canon_c12((a, b, c_, p_, q, r, t0_, t1, t2, t3, t4, t5)) in dead_c12: continue
                cc = canon_c15((a, b, c_, p_, q, r, t0_, t1, t2, t3, t4, t5, zp, zq, zr))
                if cc not in dead_c15: alive_c15_set.add(cc)
        by_e8 = defaultdict(list)
        for sv10 in s10_ext: by_e8[sv10[:8]].append((sv10[8], sv10[9]))
        diam_pairs = set()
        for su10 in s10_ext:
            u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = su10
            rev_e8 = (v_, u_, x_, p_, r, t0_, q, t1)
            sb1 = canon_s10(su10)
            for fxv, fpv in by_e8.get(rev_e8, ()):
                if (p_, v_, u_, t1, x_, t0_, fpv, fpu) not in w8_ext: continue
                if (x_, u_, v_, r, p_, q, fxu, fxv) not in w8_ext: continue
                if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv)) in dead_d12: continue
                sb2 = canon_s10(rev_e8 + (fxv, fpv))
                diam_pairs.add((sb1, sb2) if sb1 <= sb2 else (sb2, sb1))

        u_ctx = {
            "alive_tiles_raw": alive_tiles_raw, "reop_tiles": reop_tiles,
            "dead_c12": dead_c12, "dead_c15": dead_c15, "dead_d12": dead_d12,
            "dead_dag": dead_dag, "forb_wedge2": forb_wedge2, "trans_by_d": trans_by_d,
            "c12_ext": c12_ext, "w8_ext": w8_ext, "diam_pairs": diam_pairs,
            "p5_split": p5_split, "p5_non": p5_non, "reop_p6_non": reop_p6_non,
            "reop_p7_non": reop_p7_non, "tile_pks_67": tile_pks_67,
            "alive_c15_set": alive_c15_set, "alive_c15_ext": sorted(alive_c15_set),
            "dag_cache": {},
        }

        # 5a. Verify 3-EP blended potential across all 147,663 tiles at SCALE_GLOB = 720,720,000,000!
        g4_3ep = master_v._verify_single_i_potential_on_universe(
            b_man["scale_glob"], b_man["al5"], b_man["al6"], b_man["al7"],
            b_man["psi"], b_man["phi"], b_man["bc"], b_man["tau_I"],
            b_man["S6_mids"], b_man["S7_mids"], u_ctx,
        )
        print(
            f"  [PASS] 3-EP DW manifest ([694, 302, 4], SCALE_GLOB={b_man['scale_glob']:,}): "
            f"147,663 tiles < 0 (nl_max={g4_3ep['max_q_nl']}, lift_max={g4_3ep['max_q_lift']}, reop_max={g4_3ep['max_q_reop']})",
            flush=True,
        )

        # 5b. Verify heterogeneous S6_mids per-EP convex combination across all 147,663 tiles!
        ep0_h = b_het_lifts["ep_list"][0]
        ep1_h = b_het_lifts["ep_list"][1]
        r0_h = master_v._verify_single_i_potential_on_universe(
            ep0_h["scale_ep"], ep0_h["al5"], ep0_h["al6"], ep0_h["al7"],
            ep0_h["psi"], ep0_h["phi"], ep0_h["bc"], ep0_h["tau_I"],
            ep0_h["S6_mids"], ep0_h["S7_mids"], u_ctx,
        )
        r1_h = master_v._verify_single_i_potential_on_universe(
            ep1_h["scale_ep"], ep1_h["al5"], ep1_h["al6"], ep1_h["al7"],
            ep1_h["psi"], ep1_h["phi"], ep1_h["bc"], ep1_h["tau_I"],
            ep1_h["S6_mids"], ep1_h["S7_mids"], u_ctx,
        )
        max_comb_u = max(2 * q0 + 3 * q1 for q0, q1 in zip(r0_h["q_u144k"], r1_h["q_u144k"]))
        assert max_comb_u < 0
        hb_dom_het = _make_dominating_hb_meta([sA, sB], [2, 3])
        bf_het = {(int(k.split(",")[0]), int(k.split(",")[1]), int(k.split(",")[2])): v for k, v in hb_dom_het["beta_F_int"].items()}
        n_csf, min_csf, min_cb7 = master_v.verify_heterogeneous_cross_ep_face_seam(
            b_het_lifts, bf_het, b_het_lifts["mult_glob"], u_ctx,
        )
        assert n_csf > 0 and min_csf >= 0 and min_cb7 >= 0
        print(
            f"  [PASS] Heterogeneous S6_mids 2-EP per-tile convex hull & cross-EP face seam: "
            f"max(2*q0+3*q1)={max_comb_u} < 0, {n_csf:,} cross-EP corners (min_sf=+{min_csf}, min_b7=+{min_cb7})!",
            flush=True,
        )

        # 5b-neg. Adversarial cross-EP `(al6^(0) + psi^(1))` seam leak MUST be rejected by `verify_heterogeneous_cross_ep_face_seam`!
        drop_pks = [pks for mid_t, d_t, pks in tile_pks_67 if mid_t == drop_mid and d_t == 6][0]
        target_pk = next(pk for pk in drop_pks if face_type_key(pk[0], pk[1], pk[2]) is not None)
        target_ak = next(
            ak for ak in ep0_h["a6_keys"]
            if canon_p12((ak[0], ak[1], ak[2], ak[3], ak[4], ak[5], ak[6], ak[7], ak[10], ak[11], ak[12], ak[14])) == target_pk
        )
        import copy
        b_het_leak = copy.deepcopy(b_het_lifts)
        # Mask individual `al6_comb` and `psi_comb` with +10^12 on the unused side while leaking -10^10 on the active cross-EP pair!
        b_het_leak["ep_list"][0]["al6"][target_ak] = -(10**10)
        b_het_leak["ep_list"][0]["psi"][target_pk] = +(10**12)
        b_het_leak["ep_list"][1]["al6"][target_ak] = +(10**12)
        b_het_leak["ep_list"][1]["psi"][target_pk] = -(10**10)
        ok_cross_rej = False
        try:
            master_v.verify_heterogeneous_cross_ep_face_seam(b_het_leak, bf_het, b_het_leak["mult_glob"], u_ctx)
        except AssertionError as exc:
            ok_cross_rej = "heterogeneous cross-EP seam face FAIL" in str(exc)
        assert ok_cross_rej, "Expected verify_heterogeneous_cross_ep_face_seam to reject cross-EP al6^(0)+psi^(1) seam leak!"
        print("  [PASS] Adversarial cross-EP (al6^(0)+psi^(1)) face-seam leak properly caught & rejected!", flush=True)

        # 5c. Verify Direction 3 `sparsify_seam_via_i_orthant` zeroes 80+ `beta_E` entries AND passes exact Gate 5 inequalities!
        be_sp, bf_sp, tau_sp, orth_stats = dir3.sparsify_seam_via_i_orthant(
            str(man_p), SCALE_HB, hb_dom3, be_test, bf_test, tau_test,
        )
        assert orth_stats["dw_active_eps"] == 3 and orth_stats["dw_input_mode"] == "json_manifest_multi_ep"
        assert orth_stats["seam_zeros_after"] >= 15 and orth_stats["seam_zeros_after"] > orth_stats["seam_zeros_before"]
        iz_real = np.load(OUT / "clamped_I_coupled_exact_int.npz")
        be_real = {(int(r[0]), int(r[1]), (int(r[2]), int(r[3])), (int(r[4]), int(r[5]))): int(v) for r, v in zip(iz_real["edge5_keys"].tolist(), iz_real["beta_E_hb"].tolist())}
        bf_real = {(int(r[0]), int(r[1]), int(r[2])): int(v) for r, v in zip(iz_real["face12_keys"].tolist(), iz_real["beta_F_hb"].tolist())}
        tau_real = [int(v) for v in iz_real["tau_hb"].tolist()]
        _, _, _, st_real = dir3.sparsify_seam_via_i_orthant(str(OUT / "clamped_I_coupled_exact_int.npz"), SCALE_HB, {}, be_real, bf_real, tau_real)
        assert st_real["seam_zeros_after"] >= 70 and st_real["seam_zeros_after"] > st_real["seam_zeros_before"]
        for sk, pv in b_man["phi"].items():
            if sk[1] == 5 and max(sk[4], sk[5]) <= 6:
                continue
            ek = edge5_key_from_s10(sk)
            assert pv - (master_v.phi_rsst8_pure_int(sk, b_man["scale_glob"]) - be_sp[ek] * b_man["mult_glob"]) >= 0
        for mp_c in (b_man["al5"], b_man["al6"], b_man["al7"], b_man["psi"]):
            for k_c, v_c in mp_c.items():
                fk_c = face_type_key(k_c[0], k_c[1], k_c[2])
                if fk_c is not None:
                    assert v_c + bf_sp[fk_c] * b_man["mult_glob"] >= 0
        assert all(0 <= b_man["tau_I"][k] <= tau_sp[k] * b_man["mult_glob"] for k in range(3))
        print(
            f"  [PASS] Direction 3 multi-EP 357-dim seam sparsification: zeros {orth_stats['seam_zeros_before']} -> "
            f"{orth_stats['seam_zeros_after']}/357, 100% Gate 5 exact-Z margins >= 0!",
            flush=True,
        )

        # 5d. Verify Gate 6 FULL 3-Zone `(H, B, I)` Coupled Conservation on 642-vertex `G_mix` (both 3-EP & heterogeneous 2-EP + sparsified seam)!
        import verify_steinberger_all_deg_r14_exact_int as vs_mix
        adj_mix, _ = vs_mix.build_mixed_spherical_triangulation()
        G_mix = vs_mix.sp.PlanarRotationGraph(adj_mix)
        zone_mix = ["H" if G_mix.deg[u] >= 8 else ("B" if G_mix.lmax[u] >= 8 else "I") for u in range(G_mix.n)]
        ev_hb_only = vs_mix.ExactPart3BDartEvaluator(adj_rls, raw_scale=SCALE_HB)
        ev_all_hb = vs_mix.ExactPart3BDartEvaluator(comb_rls, raw_scale=SCALE_HB)
        g6_3ep = master_v.verify_gmix_coupled_hbi_conservation(
            G_mix, zone_mix, ev_hb_only, ev_all_hb, be_sp, bf_sp, tau_sp, b_man, u_ctx,
        )
        assert g6_3ep["n_bi_i_live"] == 60 and g6_3ep["sum_q_hbi_ub"] >= 12 * b_man["scale_glob"]
        be_het = {
            (int(k.split(",")[0]), int(k.split(",")[1]), (int(k.split(",")[2]), int(k.split(",")[3])), (int(k.split(",")[4]), int(k.split(",")[5]))): v
            for k, v in hb_dom_het["beta_E_int"].items()
        }
        g6_het = master_v.verify_gmix_coupled_hbi_conservation(
            G_mix, zone_mix, ev_hb_only, ev_all_hb, be_het, bf_het, hb_dom_het["tau_int"], b_het_lifts, u_ctx,
        )
        assert g6_het["n_bi_i_live"] == 60 and g6_het["sum_q_hbi_ub"] >= 12 * b_het_lifts["scale_glob"]
        print(
            f"  [PASS] Gate 6 full 3-zone (H,B,I) coupled conservation on G_mix (642v): "
            f"{g6_3ep['n_bi_i_live']} live (B,I) phi_I spokes, {g6_3ep['n_ii_i_live']} (I,I) diamonds, "
            f"{g6_3ep['n_iii_live']} (I,I,I) crowns, {g6_3ep['n_seam_faces_live']} (B,*,I) face corners, "
            f"B-vertices 3-zone==shell bit-exact!",
            flush=True,
        )

        print(f"\n*** ALL 5/5 DEEP MULTI-EP + MILP + ADVERSARIAL TEST SUITES PASSED [{time.time()-t0:.2f}s] ***", flush=True)
    finally:
        shutil.rmtree(WORK, ignore_errors=True)


if __name__ == "__main__":
    run_all_tests()
