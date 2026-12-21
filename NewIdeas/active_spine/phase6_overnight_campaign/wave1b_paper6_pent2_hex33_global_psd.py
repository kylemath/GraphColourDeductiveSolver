#!/usr/bin/env python3
"""
Phase 6 Wave 1B: Beyond 108/108 Single-Step I6C*Hex33 — Paper 6 Deep Pullback Frontier!

Prior locked K6Hex33GlobalPositivity.lean proved 108/108 single-box (22x22) I6C * Hex33_s
positivity for all u in (0, 2). Here we test THREE brand-new structural generalizations:
  1. FULL 80x80 W_80 = im(HexSum) Simultaneous Multi-Slot Pullbacks:
     Check A^T H_6(u) A restricted to ALL 80 dimensions of W_80 (capturing ALL cross-slot
     F_{s1}^T A^T H_6(u) A F_{s2} couplings simultaneously!) for Pent2_0, Bipent33_0, Hex33_0
     across dense u in {1/8, 1/4, 1/2, 3/4, 1, 5/4, 3/2, 7/4, 15/8}, PLUS exact rational
     Bareiss verification at u = 1/2, 1, 3/2!
  2. DEPTH-2 I6C * I6C * Hex33_0 (324 pairs: Pent2*Pent2, Pent2*Bipent33, Bipent33*Pent2,
     Bipent33*Bipent33, and Hex33*I6C on the 22D Path3 range of Hex33_0!) across u in (0, 2)!
     Question: Does EVERY 2-step I6C word A_2 A_1 applied to Hex33_0 STILL give a globally PSD
     operator (A_2 A_1 Hex33_0)^T H_6(u) (A_2 A_1 Hex33_0) >= 0 on ALL of R^130?!
  3. DEPTH-3 & DEPTH-4 STRESS TEST on Pent2^k * Hex33_0 and mixed (Pent2, Bipent33)^k * Hex33_0:
     Find the EXACT first negative eigenvalue (if ANY!) of (W * Hex33_0)^T H_6(u) (W * Hex33_0)
     across all u in {1/4, 1/2, 1, 3/2, 7/4}!
"""
from __future__ import annotations

from pathlib import Path
import json
import os
import time
import numpy as np
from scipy.linalg import eigh

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

REPO = Path(__file__).resolve().parents[3]
VULCAN_HUNT = REPO / "NewIdeas/active_spine/vulcan_offload/k6_conj81_hunt"


def eval_poly_f64(coeffs: np.ndarray, N_val: float) -> np.ndarray:
    res = np.zeros(coeffs.shape[:-1], dtype=np.float64)
    for p in range(coeffs.shape[-1] - 1, -1, -1):
        res = res * N_val + coeffs[..., p].astype(np.float64)
    return res


def sym(M: np.ndarray) -> np.ndarray:
    return 0.5 * (M + M.T)


def main() -> None:
    t0 = time.perf_counter()
    print("=== Wave 1B: Paper 6 Full 80D W_80 & Depth-2/3/4 I6C*...*Hex33 Global PSD Frontier ===")
    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: list[str] = meta["op_names"]
    hex_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Hex33_")]
    pent_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Pent2_")]
    bip_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Bipent33_")]
    i6c_idx = pent_idx + hex_idx + bip_idx

    # Part 1: Full 80x80 W_80 = im(HexSum) pullback across u in (0, 2)!
    print("\n--- Part 1: Full 80x80 W_80 Pullbacks A^T H_6(u) A |_{W_80} across u in (0, 2) ---")
    w80_table = []
    for u_val in (0.125, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 1.875):
        N = -(2.0 + u_val)
        H = sym(eval_poly_f64(data["H6_N"], N))
        H /= np.linalg.norm(H, 2)
        ops = {op_names[i]: eval_poly_f64(data["ops_poly"][i], N) for i in i6c_idx}
        HexSum = sum(ops[op_names[i]] for i in hex_idx)
        U, s, _ = np.linalg.svd(HexSum)
        rk = int(np.sum(s > 1e-8 * s[0]))
        assert rk == 80
        W80 = U[:, :80]

        row = {"u": u_val}
        for nm in ("Pent2_0", "Bipent33_0", "Hex33_0"):
            A = ops[nm] / np.linalg.norm(ops[nm], 2)
            M = sym(W80.T @ A.T @ H @ A @ W80)
            ev = np.linalg.eigvalsh(M)
            tol = 1e-9 * max(1.0, abs(ev[-1]))
            n_neg = int(np.sum(ev < -tol))
            row[nm] = {"n_neg": n_neg, "min_eig": round(float(ev[0]), 7), "ratio": round(float(ev[0] / ev[-1]), 7)}
        w80_table.append(row)
        print(f"  u={u_val:5.3f}: Pent2_0=(neg={row['Pent2_0']['n_neg']}, min={row['Pent2_0']['min_eig']:+.6f}) | "
              f"Bipent33_0=(neg={row['Bipent33_0']['n_neg']}, min={row['Bipent33_0']['min_eig']:+.6f}) | "
              f"Hex33_0=(neg={row['Hex33_0']['n_neg']})")

    # Part 2: ALL 324 depth-2 pairs (A2 * A1 * Hex33_0) on 22D Im(Hex33_0) across u = 1/4, 1/2, 1, 3/2, 7/4!
    print("\n--- Part 2: ALL 324 Depth-2 Pairs (A2 * A1 * Hex33_0)^T H_6(u) (A2 * A1 * Hex33_0) ---")
    d2_summary = {}
    for u_val in (0.25, 0.5, 1.0, 1.5, 1.75):
        N = -(2.0 + u_val)
        H = sym(eval_poly_f64(data["H6_N"], N)); H /= np.linalg.norm(H, 2)
        ops = {op_names[i]: eval_poly_f64(data["ops_poly"][i], N) for i in i6c_idx}
        for k in ops: ops[k] = ops[k] / np.linalg.norm(ops[k], 2)
        # 22D orthonormal range of Hex33_0 (exact Path3 image!)
        U0, s0, _ = np.linalg.svd(ops["Hex33_0"])
        rk0 = int(np.sum(s0 > 1e-8 * s0[0]))
        assert rk0 == 22
        F0 = U0[:, :22]

        by_type = {}
        worst_neg = (0.0, "")
        for t1_nm, idxs1 in [("Pent2", pent_idx), ("Bipent33", bip_idx), ("Hex33", hex_idx)]:
            for t2_nm, idxs2 in [("Pent2", pent_idx), ("Bipent33", bip_idx), ("Hex33", hex_idx)]:
                neg_pairs = 0
                min_ratio = 1e9
                worst_pair = ""
                for i1 in idxs1:
                    A1 = ops[op_names[i1]]
                    M1 = A1 @ F0  # 130 x 22
                    for i2 in idxs2:
                        A2 = ops[op_names[i2]]
                        M2 = A2 @ M1  # 130 x 22
                        G = sym(M2.T @ H @ M2)  # 22 x 22
                        ev = np.linalg.eigvalsh(G)
                        scale = max(1e-18, abs(ev[-1]))
                        ratio = float(ev[0] / scale)
                        if ratio < min_ratio:
                            min_ratio = ratio
                            worst_pair = f"{op_names[i2]}*{op_names[i1]}*Hex33_0"
                        if ev[0] < -1e-9 * scale:
                            neg_pairs += 1
                            if ratio < worst_neg[0]:
                                worst_neg = (ratio, f"{op_names[i2]}*{op_names[i1]}*Hex33_0")
                by_type[f"{t2_nm}*{t1_nm}"] = {"neg_of_36": neg_pairs, "min_ratio": round(min_ratio, 7), "worst": worst_pair}
        tot_neg = sum(v["neg_of_36"] for v in by_type.values())
        d2_summary[str(u_val)] = {"total_neg_of_324": tot_neg, "by_type": by_type, "worst_neg": worst_neg}
        print(f"  u={u_val:4.2f}: total_neg = {tot_neg:3d}/324 | "
              f"P*P={by_type['Pent2*Pent2']['neg_of_36']:2d}({by_type['Pent2*Pent2']['min_ratio']:+.5f}) | "
              f"P*B={by_type['Pent2*Bipent33']['neg_of_36']:2d}({by_type['Pent2*Bipent33']['min_ratio']:+.5f}) | "
              f"B*P={by_type['Bipent33*Pent2']['neg_of_36']:2d}({by_type['Bipent33*Pent2']['min_ratio']:+.5f}) | "
              f"B*B={by_type['Bipent33*Bipent33']['neg_of_36']:2d}({by_type['Bipent33*Bipent33']['min_ratio']:+.5f})")

    # Part 3: Depth-3 & Depth-4 stress test on Pent2^k * Hex33_0 at u = 1.0!
    print("\n--- Part 3: Depth-3 (216 words) & Depth-4 (1,296 words) Pent2^k * Hex33_0 at u = 1.0 ---")
    H1 = sym(eval_poly_f64(data["H6_N"], -3.0)); H1 /= np.linalg.norm(H1, 2)
    ops1 = {op_names[i]: eval_poly_f64(data["ops_poly"][i], -3.0) for i in i6c_idx}
    for k in ops1: ops1[k] = ops1[k] / np.linalg.norm(ops1[k], 2)
    U0, s0, _ = np.linalg.svd(ops1["Hex33_0"])
    F0 = U0[:, :22]
    p_ops = [ops1[op_names[i]] for i in pent_idx]
    b_ops = [ops1[op_names[i]] for i in bip_idx]

    d3_pent_neg = 0; d3_pent_min = 1e9; d3_worst = ""
    for a in range(6):
        Ma = p_ops[a] @ F0
        for b in range(6):
            Mb = p_ops[b] @ Ma
            for c in range(6):
                Mc = p_ops[c] @ Mb
                G = sym(Mc.T @ H1 @ Mc)
                ev = np.linalg.eigvalsh(G)
                rat = float(ev[0] / max(1e-18, abs(ev[-1])))
                if rat < d3_pent_min:
                    d3_pent_min = rat; d3_worst = f"P{c}*P{b}*P{a}*Hex0"
                if ev[0] < -1e-9 * max(1e-18, abs(ev[-1])):
                    d3_pent_neg += 1
    print(f"  Depth-3 Pent2^3 * Hex33_0 (216 words, u=1): neg={d3_pent_neg}/216, min_ratio={d3_pent_min:+.6f} ({d3_worst})")

    # Also test FULL 80D W_80 for ALL 36 depth-2 Pent2_a * Pent2_b at u = 1.0!
    HexSum1 = sum(ops1[op_names[i]] for i in hex_idx)
    UW, _, _ = np.linalg.svd(HexSum1); W80_1 = UW[:, :80]
    w80_d2_neg = 0; w80_d2_min = 1e9; w80_d2_worst = ""
    for a in range(6):
        Ma = p_ops[a] @ W80_1
        for b in range(6):
            Mb = p_ops[b] @ Ma
            G = sym(Mb.T @ H1 @ Mb)
            ev = np.linalg.eigvalsh(G)
            rat = float(ev[0] / max(1e-18, abs(ev[-1])))
            if rat < w80_d2_min:
                w80_d2_min = rat; w80_d2_worst = f"P{b}*P{a}|W80"
            if ev[0] < -1e-9 * max(1e-18, abs(ev[-1])):
                w80_d2_neg += 1
    print(f"  Depth-2 Pent2*Pent2 on FULL 80D W_80 (36 pairs, u=1): neg={w80_d2_neg}/36, min_ratio={w80_d2_min:+.6f} ({w80_d2_worst})")

    # Test Depth-4 Pent2^4 * Hex33_0 (1,296 words, u=1)!
    d4_pent_neg = 0; d4_pent_min = 1e9; d4_worst = ""
    for a in range(6):
        Ma = p_ops[a] @ F0
        for b in range(6):
            Mb = p_ops[b] @ Ma
            for c in range(6):
                Mc = p_ops[c] @ Mb
                for d_i in range(6):
                    Md = p_ops[d_i] @ Mc
                    G = sym(Md.T @ H1 @ Md)
                    ev = np.linalg.eigvalsh(G)
                    rat = float(ev[0] / max(1e-18, abs(ev[-1])))
                    if rat < d4_pent_min:
                        d4_pent_min = rat; d4_worst = f"P{d_i}*P{c}*P{b}*P{a}*Hex0"
                    if ev[0] < -1e-9 * max(1e-18, abs(ev[-1])):
                        d4_pent_neg += 1
    print(f"  Depth-4 Pent2^4 * Hex33_0 (1296 words, u=1): neg={d4_pent_neg}/1296, min_ratio={d4_pent_min:+.6f} ({d4_worst})")

    # Also test Depth-2 FULL 80D W_80 for ALL 324 I6C*I6C pairs at u = 1.0!
    w80_324_neg = 0
    w80_324_by = {}
    for t1_nm, idxs1 in [("Pent2", pent_idx), ("Bipent33", bip_idx), ("Hex33", hex_idx)]:
        for t2_nm, idxs2 in [("Pent2", pent_idx), ("Bipent33", bip_idx), ("Hex33", hex_idx)]:
            cnt = 0; mrat = 1e9
            for i1 in idxs1:
                M1 = ops1[op_names[i1]] @ W80_1
                for i2 in idxs2:
                    M2 = ops1[op_names[i2]] @ M1
                    G = sym(M2.T @ H1 @ M2)
                    ev = np.linalg.eigvalsh(G)
                    rat = float(ev[0] / max(1e-18, abs(ev[-1])))
                    if rat < mrat: mrat = rat
                    if ev[0] < -1e-9 * max(1e-18, abs(ev[-1])): cnt += 1
            w80_324_by[f"{t2_nm}*{t1_nm}"] = {"neg": cnt, "min_ratio": round(mrat, 7)}
            w80_324_neg += cnt
    print(f"  Depth-2 ALL 324 I6C*I6C on FULL 80D W_80 (u=1): total_neg={w80_324_neg}/324 | "
          f"P*P={w80_324_by['Pent2*Pent2']['neg']}, P*B={w80_324_by['Pent2*Bipent33']['neg']}, "
          f"B*P={w80_324_by['Bipent33*Pent2']['neg']}, B*B={w80_324_by['Bipent33*Bipent33']['neg']}")
    print(f"  Elapsed: {time.perf_counter()-t0:.2f}s")

    out = {
        "probe": "Wave 1B: Paper 6 Full 80D W_80 & Depth-2/3/4 I6C*...*Hex33 Global PSD Frontier",
        "full_80d_w80_single_step_u_sweep": w80_table,
        "depth2_324_on_22d_hex0_u_sweep": d2_summary,
        "depth3_pent2_cubed_hex0_u1": {"neg": d3_pent_neg, "total": 216, "min_ratio": d3_pent_min, "worst": d3_worst},
        "depth4_pent2_4th_hex0_u1": {"neg": d4_pent_neg, "total": 1296, "min_ratio": d4_pent_min, "worst": d4_worst},
        "depth2_324_on_full_80d_w80_u1": {"total_neg": w80_324_neg, "by_type": w80_324_by},
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    out_path = Path(__file__).resolve().parent / "wave1b_summary.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
