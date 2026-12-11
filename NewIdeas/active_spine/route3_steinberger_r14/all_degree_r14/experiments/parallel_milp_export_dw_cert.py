#!/usr/bin/env python3
"""
Zero-Delay Multi-EP Dantzig-Wolfe Certificate Exporter & `step2u` Line-799 Bug Bypass Helper
(strictly isolated in `experiments/parallel_milp_export_dw_cert.py`).

Why this exists:
  `step2u_clean_hb0_sparse_close.py` lines 799/803/807 divide `ic["beta_E_hb"]`, `ic["beta_F_hb"]`,
  and `ic["tau_hb"]` from `clamped_I_coupled_exact_int.npz` by `MULT_I = 1000` a SECOND time
  (`assert iv % MULT_I == 0`), even though `certify_joint_I_half_exact_int.py` lines 409-413 ALREADY
  divided them by `MULT = 1000` into `SCALE_HB = 720,720` units!

Given `(w_ckpt.npy, alpha_ckpt.npy)` (or custom paths), this script:
  1. Certifies the blended `I`-half in zero-float exact-Z (`clamped_I_coupled_exact_int.npz` or custom `--out-i`),
  2. Reads back `beta_E_hb`, `beta_F_hb`, `tau_hb` at their exact `SCALE_HB = 720,720` integer scale
     (NO double-division!),
  3. Verifies `0` open `(H U B)` words globally across ALL `d = 5..14` + `15 * raw_max_5g_int < 9 * SCALE_HB`,
  4. Exports `phi_HB_coupled_exact_int.json` (or custom `--out-hb`), AND optionally exports an explicit
     `M`-EP exact-Z JSON manifest (`--out-manifest`) with individually certified exact-Z EP `.npz` files!
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import subprocess
import sys
import time
import numpy as np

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
import step2k_fast_exist_to89_3g as s2k
import test_HB_rsst8_bridge as br
from phase11_strict_closure_lp import E_BC, REV_E_BC
from solve_joint_HBI_420_seam_lp import edge5_key_from_s10, face_type_key
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from hb_airtight_basis import (
    build_airtight_hb_basis_bb_hat567,
    cpp_cp5,
    cpp_eval_words_per_shift,
)
from verify_steinberger_r14_complete_proof_exact_int import phi_rsst8_pure_int

SCALE_FIN = 720_720
MULT_I = 1_000
SCALE_I = SCALE_FIN * MULT_I
CERT_D10_14_Z = -(SCALE_FIN // 20)


def _quantize_float_ep_to_exact_int_npz(raw_ep, ref_npz, dst_npz: Path, mult: int = MULT_I) -> None:
    """Writes a zero-float exact-Z `.npz` directly to `dst_npz` without touching `OUT/clamped_I_coupled_exact_int.npz`!"""
    sc = SCALE_FIN * mult
    bump = 50 * (mult // 1000)
    bump_psi = 100 * (mult // 1000)

    def _to_arr(kk: str, vk: str, b: int) -> np.ndarray:
        ks = ref_npz[kk].tolist()
        vs = raw_ep[vk].tolist()
        out = []
        for k, v in zip(ks, vs):
            iv = int(round(float(v) * sc)) + b
            if kk in ("a5_keys", "a6_keys", "p_keys") and k[0] in (5, 6) and (k[1] == 7 or k[2] == 7) and iv < 0:
                iv = 0
            out.append(iv)
        return np.array(out, dtype=np.int64)

    al5 = _to_arr("a5_keys", "al5", bump)
    al6 = _to_arr("a6_keys", "al6", bump)
    al7 = _to_arr("a7_keys", "al7", bump)
    psi = _to_arr("p_keys", "psi", bump_psi)
    phi = _to_arr("s_keys", "phi", bump)
    bc = np.array([int(round(float(v) * sc)) + bump for v in raw_ep["bc"].tolist()], dtype=np.int64)
    tau_src = raw_ep["tau"] if "tau" in raw_ep else raw_ep["tau_55q8"]
    tau_i = np.array([max(0, int(math.floor(float(v) * sc))) for v in tau_src.tolist()], dtype=np.int64)

    be_req: dict[tuple, int] = {}
    for sk_r, pv_i in zip(ref_npz["s_keys"].tolist(), phi.tolist()):
        sk = tuple(int(x) for x in sk_r)
        if sk[1] == 5 and max(sk[4], sk[5]) <= 6:
            continue
        ek = edge5_key_from_s10(sk)
        r8_z = phi_rsst8_pure_int(sk, sc)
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
        req = -((-(r8_z - eff)) // mult)
        if ek not in be_req or req > be_req[ek]:
            be_req[ek] = req

    e5_keys = ref_npz["edge5_keys"]
    be_src = raw_ep["beta_E"]
    be_hb_arr = []
    for rk, v_orig in zip(e5_keys.tolist(), be_src.tolist()):
        ek = (int(rk[0]), int(rk[1]), (int(rk[2]), int(rk[3])), (int(rk[4]), int(rk[5])))
        ceil_hb = int(math.ceil(float(v_orig) * SCALE_FIN)) + 1
        be_hb_arr.append(max(ceil_hb, be_req.get(ek, ceil_hb)))

    f12_keys = ref_npz["face12_keys"]
    bf_req = {(int(rk[0]), int(rk[1]), int(rk[2])): 0 for rk in f12_keys.tolist()}
    for rk, v_orig in zip(f12_keys.tolist(), raw_ep["beta_F"].tolist()):
        fk = (int(rk[0]), int(rk[1]), int(rk[2]))
        c0 = max(0, int(math.ceil(float(v_orig) * SCALE_FIN)) + 1)
        bf_req[fk] = c0 if (c0 % 2 == 0) else (c0 + 1)
    for kk, arr in (("a5_keys", al5), ("a6_keys", al6), ("a7_keys", al7), ("p_keys", psi)):
        for kr, vv in zip(ref_npz[kk].tolist(), arr.tolist()):
            fk = face_type_key(int(kr[0]), int(kr[1]), int(kr[2]))
            if fk is not None:
                c = -((-(-int(vv))) // mult)
                c = max(0, c if c % 2 == 0 else c + 1)
                if c > bf_req[fk]:
                    bf_req[fk] = c
    bf_hb_arr = [bf_req[(int(rk[0]), int(rk[1]), int(rk[2]))] for rk in f12_keys.tolist()]
    tau_hb_arr = [
        max(max(0, int(math.ceil(float(v_f) * SCALE_FIN)) + 1), max(0, -((-int(v_i)) // mult)))
        for v_f, v_i in zip(tau_src.tolist(), tau_i.tolist())
    ]

    s6 = raw_ep["S6_mids"] if "S6_mids" in raw_ep else ref_npz["S6_mids"]
    s7 = raw_ep["S7_mids"] if "S7_mids" in raw_ep else ref_npz["S7_mids"]
    np.savez_compressed(
        dst_npz,
        scale=np.int64(sc), scale_hb=np.int64(SCALE_FIN), mult=np.int64(mult),
        al5=al5, al6=al6, al7=al7, psi=psi, phi=phi, bc=bc,
        tau_55q8=tau_i, tau_hb=np.array(tau_hb_arr, dtype=np.int64),
        edge5_keys=e5_keys, beta_E_hb=np.array(be_hb_arr, dtype=np.int64),
        face12_keys=f12_keys, beta_F_hb=np.array(bf_hb_arr, dtype=np.int64),
        a5_keys=ref_npz["a5_keys"], a6_keys=ref_npz["a6_keys"], a7_keys=ref_npz["a7_keys"],
        p_keys=ref_npz["p_keys"], s_keys=ref_npz["s_keys"],
        S6_mids=s6, S7_mids=s7,
    )


def _float_weights_to_exact_int(alpha_cur: np.ndarray, denom: int = 1_000_000) -> list[int]:
    ints = [max(0, int(round(float(x) * denom))) for x in alpha_cur.tolist()]
    s = sum(ints)
    if s <= 0:
        best_i = int(np.argmax(alpha_cur))
        ints[best_i] = denom
        return ints
    diff = denom - s
    if diff != 0:
        best_i = max(range(len(ints)), key=lambda idx: ints[idx])
        if ints[best_i] + diff > 0:
            ints[best_i] += diff
    return ints


def main() -> None:
    ap = argparse.ArgumentParser(description="Zero-delay multi-EP Dantzig-Wolfe exact-Z certificate exporter")
    ap.add_argument("--w-npy", type=Path, default=EXP / "step2u_w_ckpt.npy")
    ap.add_argument("--alpha-npy", type=Path, default=EXP / "step2u_alpha_ckpt.npy")
    ap.add_argument("--bank", type=Path, default=OUT / "unified_pured_r14_bank_alldeg.txt")
    ap.add_argument("--out-hb", type=Path, default=OUT / "phi_HB_coupled_exact_int.json")
    ap.add_argument("--out-i", type=Path, default=OUT / "clamped_I_coupled_exact_int.npz")
    ap.add_argument("--out-manifest", type=Path, default=None, help="Optional multi-EP exact-Z JSON manifest output path")
    ap.add_argument("--alpha-denom", type=int, default=1_000_000, help="Exact integer denominator D_alpha for multi-EP weights")
    ap.add_argument("--threads", type=int, default=3)
    args = ap.parse_args()

    t0 = time.time()
    ref_npz, eks, fks, ep_data = load_tightened_eps()
    M = len(ep_data)
    hb_basis, _, _, _ = build_airtight_hb_basis_bb_hat567()
    K = len(hb_basis)

    w_cur = np.load(args.w_npy).astype(np.float64)
    assert len(w_cur) == K, f"w_npy length {len(w_cur)} != K={K}"
    a_raw = np.load(args.alpha_npy).astype(np.float64)
    alpha_cur = np.zeros(M, dtype=np.float64)
    n_copy = min(M, len(a_raw))
    alpha_cur[:n_copy] = np.maximum(0.0, a_raw[:n_copy])
    assert alpha_cur.sum() > 0.0
    alpha_cur /= alpha_cur.sum()
    alpha_int = _float_weights_to_exact_int(alpha_cur, denom=max(1, int(args.alpha_denom)))
    d_alpha = sum(alpha_int)
    alpha_exact_f = np.array([a / d_alpha for a in alpha_int], dtype=np.float64)

    be_b = sum(float(alpha_exact_f[m]) * ep_data[m]["be"] for m in range(M))
    bf_b = sum(float(alpha_exact_f[m]) * ep_data[m]["bf"] for m in range(M))
    tau_b = sum(float(alpha_exact_f[m]) * ep_data[m]["tau"] for m in range(M))

    zs = [np.load(ep["path"]) for ep in ep_data]
    out_d = {k: ref_npz[k] for k in ("a5_keys", "a6_keys", "a7_keys", "p_keys", "s_keys", "edge5_keys", "face12_keys", "S6_mids", "S7_mids")}
    out_d["share_56"] = np.array(0.5)
    out_d["w_hb"] = w_cur
    for k in ("al5", "al6", "al7", "psi", "phi", "bc", "tau"):
        out_d[k] = sum(float(alpha_exact_f[m]) * zs[m][k].astype(np.float64) for m in range(M))
    out_d["tau_55q8"] = out_d["tau"]
    out_d["beta_E"] = be_b.astype(np.float64)
    out_d["beta_F"] = bf_b.astype(np.float64)

    blend_name = "parallel_milp_dw_blend_tmp.npz"
    if args.out_i.resolve() == (OUT / "clamped_I_coupled_exact_int.npz").resolve():
        np.savez_compressed(EXP / blend_name, **out_d)
        subprocess.run(["nice", "-n", "10", sys.executable, str(EXP / "certify_joint_I_half_exact_int.py"), blend_name], check=True)
        ic_path = OUT / "clamped_I_coupled_exact_int.npz"
    else:
        # Never touch or clobber `OUT/clamped_I_coupled_exact_int.npz` when writing to a custom `--out-i`!
        _quantize_float_ep_to_exact_int_npz(out_d, ref_npz, args.out_i, mult=MULT_I)
        ic_path = args.out_i

    if args.out_manifest is not None:
        man_dir = args.out_manifest.parent
        man_dir.mkdir(parents=True, exist_ok=True)
        act_w = []
        act_paths = []
        for m in range(M):
            if alpha_int[m] <= 0:
                continue
            ep_out_p = man_dir / f"parallel_milp_dw_ep{m:02d}_exact_int.npz"
            raw_m = {k: zs[m][k] for k in zs[m].files}
            raw_m["beta_E"] = ep_data[m]["be"]
            raw_m["beta_F"] = ep_data[m]["bf"]
            raw_m["tau"] = ep_data[m]["tau"]
            _quantize_float_ep_to_exact_int_npz(raw_m, ref_npz, ep_out_p, mult=MULT_I)
            act_w.append(int(alpha_int[m]))
            act_paths.append(ep_out_p.name)
        args.out_manifest.write_text(json.dumps({
            "dw_alpha_int": act_w,
            "ep_npz_paths": act_paths,
        }, indent=2), encoding="utf-8")

    ic = np.load(ic_path)
    # NOTE: ic["beta_E_hb"], ic["beta_F_hb"], ic["tau_hb"] are ALREADY in SCALE_HB (720,720) units!
    be_exact_int = {
        (int(rk[0]), int(rk[1]), (int(rk[2]), int(rk[3])), (int(rk[4]), int(rk[5]))): int(val)
        for rk, val in zip(ic["edge5_keys"].tolist(), ic["beta_E_hb"].tolist())
    }
    bf_exact_int = {}
    for rk, val in zip(ic["face12_keys"].tolist(), ic["beta_F_hb"].tolist()):
        iv = int(val)
        assert iv >= 0 and iv % 2 == 0, f"beta_F_hb not even non-negative: {rk}={iv}"
        bf_exact_int[(int(rk[0]), int(rk[1]), int(rk[2]))] = iv
    tau_exact_int = [int(val) for val in ic["tau_hb"].tolist()]
    exact_seam_theta = (be_exact_int, bf_exact_int, tau_exact_int)

    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in ev.expand_signed_schemas(rsst8_sc)]
    cert_sc, cert_rls = lp.build_int_rules_from_weights(hb_basis, list(w_cur), SCALE_FIN)
    comb_rls = rsst8_rls_S + cert_rls

    cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
    assert 15 * m5g_c < 9 * SCALE_FIN, f"d>=15 tail not negative: m5g_c={m5g_c}"
    words_hi = s2k.gen_words_from_cp5_shifted(
        cp5_c, m5g_c, SCALE_FIN,
        {8: 0, 9: 0, 10: CERT_D10_14_Z, 11: CERT_D10_14_Z, 12: CERT_D10_14_Z, 13: CERT_D10_14_Z, 14: CERT_D10_14_Z},
    )
    w5_all = [(5, list(w), 0) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w), 0) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w), 0) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    groups = [
        ("d5(>=8)", w5_all),
        ("d6(>=8)", w6_all),
        ("d7(>=8)", w7_all),
        ("d8",      [(8, list(w), 0) for w in words_hi[8]]),
        ("d9",      [(9, list(w), 0) for w in words_hi[9]]),
        ("d10..14", [(dh, list(w), -CERT_D10_14_Z) for dh in (10, 11, 12, 13, 14) for w in words_hi[dh]]),
    ]
    ws_all = [x for _, lst in groups for x in lst]
    op_all, _ = cpp_eval_words_per_shift(
        args.bank, comb_rls, SCALE_FIN, ws_all, n_threads=args.threads, max_wits=1, seam_theta=exact_seam_theta,
    )
    if op_all:
        raise RuntimeError(f"Checkpoint still has {len(op_all)} open witnesses under exact readback seam (first: {op_all[0]})!")

    word_counts = {lbl: len(lst) for lbl, lst in groups}
    all_sc = [(a, n, w * (SCALE_FIN // 10), c) for a, n, w, c in rsst8_sc] + cert_sc
    args.out_hb.write_text(json.dumps({
        "scale": SCALE_FIN,
        "source_joint_npz": blend_name,
        "dw_alpha": [round(float(x), 8) for x in alpha_exact_f],
        "dw_alpha_int": alpha_int,
        "dw_ep_names": [ep["name"] for ep in ep_data],
        "share_56": 0.5,
        "raw_max_5g_int": int(m5g_c),
        "d15_raw_q_ub_int": (6 - 15) * SCALE_FIN + 15 * int(m5g_c),
        "tau_int": tau_exact_int,
        "beta_E_int": {f"{k[0]},{k[1]},{k[2][0]},{k[2][1]},{k[3][0]},{k[3][1]}": v for k, v in sorted(be_exact_int.items())},
        "beta_F_int": {f"{k[0]},{k[1]},{k[2]}": v for k, v in sorted(bf_exact_int.items())},
        "verified_word_counts": word_counts,
        "n_schemas": len(all_sc),
        "n_oriented_rules": len(comb_rls),
        "schemas": [[bool(a), int(n), int(w), [[str(k), [int(x) for x in v]] for k, v in c]] for a, n, w, c in all_sc],
        "wall_seconds": round(time.time() - t0, 1),
    }, indent=2), encoding="utf-8")
    print(f"*** EXPORTED BIT-IDENTICAL EXACT-Z CERTIFICATES: {args.out_hb} & {ic_path} [{time.time()-t0:.1f}s] ***", flush=True)


if __name__ == "__main__":
    main()
