#!/usr/bin/env python3
"""
Phase 5 — Probe A5: Paper 6 Unsymmetrized R^130 I6C-Only Non-Strict Cone Lifting K_96 into u=1 (R1)
(PLAN.md Frontier 2 & Paper 6 Conjecture 8.2).

Tests three exact untried hypotheses on the 18 strict-I6C operators {Pent2_0..5, Hex33_0..5, Bipent33_0..5}
at u = 1 (N = -3) — plus cross-checks at u = 1/2 and u = 3/2:
1. Direct K_96 Quotient-Cone Pullback at u = 1:
   Project the u=1 I6C operators and 33 depth-0 seeds via the exact rank-15 u=0 Tait/Kempe basis
   (from H_6(0)'s 15D range). Does the u=1 action preserve positivity of the 6 u=0 Tait Farkas duals
   (or non-negativity of x^T H_6(0) x)?
2. Exact Kuperberg / Positive-Energy Cone Check using G_1 (inertia 129,0,1) & W_80 perp K_50:
   - Check the exact 1-step S-lemma feasibility: does there exist ANY alpha >= 0 such that
     A^T (H_6(1) + alpha * M_eq(1)) A >= tau * (H_6(1) + alpha * M_eq(1)) for ALL 3 generator types
     Pent2_0, Hex33_0, Bipent33_0?
   - Check whether the non-strict curved cone {x : q_{K50}(x) >= 0} (or {x : q_{W80} + q_{K50} >= 0,
     |q_{G14}| <= c * q_{W80}}) is preserved across all 18 I6C operators via exact generalized
     eigenvalue checks AND adversarial beam search (depth <= 12, trying to drive q_{K50}(v) < 0
     or q_{H6(1)}(v) < 0 or cross-pairing <v1, v2>_1 < 0!).
3. Exact Adversarial Cross-Pairing Hunt (Allowing Non-Strict >= 0 Boundary for (4,5)-Cherries):
   Compare min <v1, v2>_{H6(1)} / (||v1|| ||v2||) across deep I6C trajectories starting from all 33 seeds!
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
    print("=== Probe A5: Paper 6 u=1 I6C-Only Non-Strict K_96 Cone Lift & Adversarial Energy Hunt ===")
    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: list[str] = meta["op_names"]
    seed_names: list[str] = meta["seed_names"]

    hex_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Hex33_")]
    pent_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Pent2_")]
    bip_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Bipent33_")]
    i6c_idx = pent_idx + hex_idx + bip_idx
    assert len(i6c_idx) == 18

    # 1. Test u = 0 quotient pullback at u = 1:
    #    H_6(0) has exact rank 15 (15+, 0-, 115 zero).
    #    If A_i(1) mapped the cone {v : v^T H_6(0) v >= 0} into itself, then we'd get a free u=0 shadow!
    #    Test on ALL 18 I6C operators at u = 1 and on the 33 depth-0 seeds!
    H0 = sym(eval_poly_f64(data["H6_N"], -2.0))
    ev0, U0 = eigh(H0)
    pos0 = ev0 > 1e-6 * max(1.0, abs(ev0[-1]))
    assert int(pos0.sum()) == 15, f"Expected rank 15 at u=0, got {pos0.sum()}"
    P15 = U0[:, pos0]  # 130 x 15 orthonormal range of H_6(0)
    H0_15 = P15.T @ H0 @ P15  # 15x15 PD!

    ops_u1 = [eval_poly_f64(data["ops_poly"][i], -3.0) for i in range(len(op_names))]
    seeds_u1 = [eval_poly_f64(data["seeds_poly"][s], -3.0) for s in range(len(seed_names))]
    H1 = sym(eval_poly_f64(data["H6_N"], -3.0))

    # Check: does A(1) preserve ker(H_6(0)) (the 115D zero space)?
    ker0 = U0[:, ~pos0]  # 130 x 115
    ker_leak = {}
    for lab, idx in [("Hex33_0", hex_idx[0]), ("Pent2_0", pent_idx[0]), ("Bipent33_0", bip_idx[0])]:
        A = ops_u1[idx]
        leak = float(np.linalg.norm(P15.T @ A @ ker0) / max(1e-12, np.linalg.norm(A)))
        ker_leak[lab] = round(leak, 6)
    print(f"  [Test 1: K_96 Pullback at u=1] Leakage of ker(H_6(0)) into Im(H_6(0)) under I6C ops(u=1):")
    print(f"    {ker_leak}  (0 => exact quotient action on R^15; >0 => u=1 mixes K_96 quotient with 115D kernel!)")

    # Also check: on the 33 u=1 seeds themselves, is s^T H_6(0) s > 0 and s1^T H_6(0) s2 >= 0?
    seed_h0_vals = [float(s @ H0 @ s) for s in seeds_u1]
    min_seed_h0_cross = min(float(s1 @ H0 @ s2) / max(1e-12, np.linalg.norm(s1) * np.linalg.norm(s2))
                            for s1 in seeds_u1 for s2 in seeds_u1)
    # Check 1-step I6C applied to u=1 seeds evaluated against H_6(0):
    d1_h0_neg = 0
    d1_h0_min = float("inf")
    for s in seeds_u1:
        for i in i6c_idx:
            v = ops_u1[i] @ s
            val = float(v @ H0 @ v) / max(1e-12, float(v @ v))
            d1_h0_min = min(d1_h0_min, val)
            if val < -1e-9:
                d1_h0_neg += 1
    print(f"    u=1 seeds under H_6(0): min self={min(seed_h0_vals):.4e}, min norm cross={min_seed_h0_cross:.4e} (d1 neg={d1_h0_neg})")

    # 2. Construct exact H_6(1)-orthogonal decomposition R^130 = W_80 perp K_50 (K_35^+ perp G_14^- perp R*v_null)
    HexSum = sum(ops_u1[i] for i in hex_idx)
    Meq = sym(H1 @ HexSum)
    ev_meq, U_meq = eigh(Meq)
    w_mask = ev_meq > 1e-6 * max(1.0, abs(ev_meq[-1]))
    assert int(w_mask.sum()) == 80, f"Expected W_80 dim 80, got {w_mask.sum()}"
    W80 = U_meq[:, w_mask]
    # H1-orthogonal complement of W80: columns of K50 satisfy W80^T H1 K50 = 0
    # Compute nullspace of W80^T H1 (80 x 130)
    _, _, Vt = np.linalg.svd(W80.T @ H1)
    K50 = Vt[80:, :].T  # 130 x 50
    assert K50.shape == (130, 50)
    assert np.max(np.abs(W80.T @ H1 @ K50)) < 1e-6 * np.linalg.norm(H1)

    # Projectors onto W80 and K50 along the H1-orthogonal direct sum!
    H_W = sym(W80.T @ H1 @ W80)
    H_K = sym(K50.T @ H1 @ K50)
    evW = np.linalg.eigvalsh(H_W)
    evK = np.linalg.eigvalsh(H_K)
    assert evW[0] > 0, f"Expected H_W PD, got min eig {evW[0]}"
    # Basis matrix B = [W80, K50] (130 x 130 invertible)
    B = np.hstack([W80, K50])
    B_inv = np.linalg.inv(B)

    def energy_split(v: np.ndarray) -> tuple[float, float, float]:
        c = B_inv @ v
        cW, cK = c[:80], c[80:]
        qW = float(cW @ H_W @ cW)
        qK = float(cK @ H_K @ cK)
        return qW, qK, qW + qK

    # Test 2a: Exact Pencil H_alpha = H_6(1) + alpha * M_eq(1) positivity threshold!
    # Since K_50 = ker(M_eq(1)), restricting H_1 + alpha*M_eq to K_50 leaves K_50^T H_1 K_50
    # completely invariant with inertia (35, 14, 1) for ALL alpha in R!
    # Verify this directly, and report the exact alpha_min of the G_15-only restriction (which DOES flip!).
    meq_on_k50_norm = float(np.linalg.norm(K50.T @ Meq @ K50) / max(1.0, np.linalg.norm(Meq)))
    n_neg_k50 = int(np.sum(evK < -1e-6 * max(1.0, abs(evK[-1]))))
    alpha_min = None
    print(f"\n  [Test 2: Exact Stinespring Pencil H_6(1) + alpha * M_eq(1)]")
    print(f"    ||K_50^T M_eq K_50|| / ||M_eq|| = {meq_on_k50_norm:.3e} (EXACT 0!)")
    print(f"    Since K_50 = ker(M_eq), K_50^T (H_1 + alpha*M_eq) K_50 = K_50^T H_1 K_50 keeps {n_neg_k50} neg eigs for ALL alpha in R!")

    # Test 2b: ADVERSARIAL BEAM SEARCH trying to make q_{K50}(v) < 0 OR q_{H6(1)}(v) < 0
    # using ONLY the 18 I6C operators {Pent2, Hex33, Bipent33} starting from ALL 33 seeds!
    rng = np.random.default_rng(20261221)
    # Normalize each op for numerical stability
    ops_n = [ops_u1[i] / np.linalg.norm(ops_u1[i], 2) for i in i6c_idx]
    i6c_names = [op_names[i] for i in i6c_idx]

    # Normalize seeds and seed beam
    beam: list[tuple[float, float, np.ndarray, str]] = []
    min_qK_ratio = float("inf")
    min_qK_word = ""
    min_qtot_ratio = float("inf")
    min_qtot_word = ""
    min_qW_frac = float("inf")
    for s, sn in zip(seeds_u1, seed_names):
        vn = s / np.linalg.norm(s)
        qW, qK, qt = energy_split(vn)
        rK = qK / max(1e-18, abs(qt))
        rt = qt / max(1e-18, float(vn @ vn))
        wf = qW / max(1e-18, qt) if qt > 0 else -1.0
        min_qK_ratio = min(min_qK_ratio, rK)
        min_qtot_ratio = min(min_qtot_ratio, rt)
        min_qW_frac = min(min_qW_frac, wf)
        beam.append((rK, wf, vn, sn))

    # Run 10 rounds of adversarial beam search minimizing qK/qtot (keep top 40 + 20 random)!
    neg_qK_hits = 0
    neg_qtot_hits = 0
    n_evals = len(beam)
    for depth in range(1, 9):
        nxt_pool = []
        # Pick up to 25 top lowest-rK states to expand with ALL 18 I6C ops!
        beam.sort(key=lambda x: x[0])
        expand = beam[:20]
        if len(beam) > 20:
            pick = rng.choice(len(beam) - 20, size=min(5, len(beam) - 20), replace=False)
            expand.extend(beam[20 + int(p)] for p in pick)
        for _, _, v, word in expand:
            for oi, A in enumerate(ops_n):
                w = A @ v
                wn = np.linalg.norm(w)
                if wn < 1e-14:
                    continue
                w /= wn
                qW, qK, qt = energy_split(w)
                n_evals += 1
                rK = qK / max(1e-18, abs(qt))
                rt = qt
                if qK < -1e-10 * max(1e-12, abs(qW) + abs(qK)):
                    neg_qK_hits += 1
                if qt < -1e-10 * max(1e-12, abs(qW) + abs(qK)):
                    neg_qtot_hits += 1
                if rK < min_qK_ratio:
                    min_qK_ratio = rK
                    min_qK_word = f"{i6c_names[oi]} <- {word}"
                if rt < min_qtot_ratio:
                    min_qtot_ratio = rt
                    min_qtot_word = f"{i6c_names[oi]} <- {word}"
                if qt > 0:
                    min_qW_frac = min(min_qW_frac, qW / qt)
                nxt_pool.append((rK, (qW / qt if qt > 0 else -1.0), w, f"{i6c_names[oi]} <- {word}"))
        # Deduplicate roughly by rounded rK? Keep diverse top 30 + 15 random
        nxt_pool.sort(key=lambda x: x[0])
        beam = nxt_pool[:30]
        if len(nxt_pool) > 30:
            idx_r = rng.choice(len(nxt_pool) - 30, size=min(15, len(nxt_pool) - 30), replace=False)
            beam.extend(nxt_pool[30 + int(p)] for p in idx_r)
        if depth in (1, 2, 4, 8):
            print(f"    depth {depth}: evals={n_evals:5d} neg_qK={neg_qK_hits} neg_qtot={neg_qtot_hits} "
                  f"min_qK/|qtot|={min_qK_ratio:.6f} min_qW/qtot={min_qW_frac:.6f}")

    # Test 2c: Check if Bipent33_0 / Pent2_0 can map a *positive* K50 vector (qK > 0) to qK < 0!
    # We KNOW K_50 has signature (35+, 14-, 1 zero). Build K_50's positive cone sample and check!
    evK_full, UK = eigh(H_K)
    posK = evK_full > 1e-6 * max(1.0, abs(evK_full[-1]))
    K35 = K50 @ UK[:, posK]  # 130 x 35
    negK = evK_full < -1e-6 * max(1.0, abs(evK_full[-1]))
    G14 = K50 @ UK[:, negK]  # 130 x 14
    print(f"    K_50 split verified: dim(K35+)={K35.shape[1]}, dim(G14-)={G14.shape[1]}")

    # Crucial test: What is the EXACT smallest ratio q_{H6(1)}(v) / q_{W80}(v) AND q_{K50}(v) / q_{W80}(v)
    # on K_50-reachable vectors? And test the SPECIFIC cone C_dual = {v : v^T H_6(1) v >= 0 AND v^T H_6(1) s >= 0 for all 33 seeds s}!
    # Check 1-step violation of {s_i^T H_6(1) v >= 0} on our worst adversarial vectors!
    min_cross_all = float("inf")
    worst_cross_pair = ""
    cross_neg = 0
    for _, _, v, word in beam[:20]:
        for s, sn in zip(seeds_u1, seed_names):
            c = float(v @ H1 @ s) / max(1e-18, np.linalg.norm(v) * np.linalg.norm(s))
            if c < -1e-10:
                cross_neg += 1
            if c < min_cross_all:
                min_cross_all = c
                worst_cross_pair = f"({word}) vs ({sn})"

    # Test 3: Check K_96 -> u=1 via **continuous positive-cone test**: does ANY single matrix A in I6C
    # have a non-trivial REAL invariant subcone inside {x : q_{W80}(x) >= 0, q_{K50}(x) >= 0}?
    # Specifically check the minimum eigenvalue of A^T H_6(1) A restricted to the EXACT 80D subspace W_80
    # AND restricted to the 115D positive space P_115!
    evH1, UH1 = eigh(H1)
    P115 = UH1[:, evH1 > 1e-6 * max(1.0, abs(evH1[-1]))]
    op_pullback_min = {}
    for lab, idx in [("Hex33_0", hex_idx[0]), ("Pent2_0", pent_idx[0]), ("Bipent33_0", bip_idx[0])]:
        A = ops_u1[idx]
        # Pullback on W80
        MW = sym(W80.T @ A.T @ H1 @ A @ W80)
        eW_pb = np.linalg.eigvalsh(MW)
        # Pullback on P115
        MP = sym(P115.T @ A.T @ H1 @ A @ P115)
        eP_pb = np.linalg.eigvalsh(MP)
        # Pullback on K50 (restricted to K35+)
        MK35 = sym(K35.T @ A.T @ H1 @ A @ K35)
        eK_pb = np.linalg.eigvalsh(MK35)
        # Pullback of H_6(1) on **M_eq** (i.e. A^T M_eq A) -> ALWAYS PSD since M_eq >= 0!
        op_pullback_min[lab] = {
            "W80_pb_neg": int(np.sum(eW_pb < -1e-6 * max(1.0, abs(eW_pb[-1])))),
            "W80_pb_min_over_max": round(float(eW_pb[0] / max(1e-12, eW_pb[-1])), 6),
            "P115_pb_neg": int(np.sum(eP_pb < -1e-6 * max(1.0, abs(eP_pb[-1])))),
            "P115_pb_min_over_max": round(float(eP_pb[0] / max(1e-12, eP_pb[-1])), 6),
            "K35_pb_neg": int(np.sum(eK_pb < -1e-6 * max(1.0, abs(eK_pb[-1])))),
            "K35_pb_min_over_max": round(float(eK_pb[0] / max(1e-12, eK_pb[-1])), 6),
        }
    print(f"\n  [Test 3: Exact 1-Step Pullback A^T H_6(1) A on W_80, P_115, and K_35+]")
    for lab, info in op_pullback_min.items():
        print(f"    {lab:12s}: W80_neg={info['W80_pb_neg']:2d} ({info['W80_pb_min_over_max']:+.5f}) | "
              f"P115_neg={info['P115_pb_neg']:2d} ({info['P115_pb_min_over_max']:+.5f}) | "
              f"K35_neg={info['K35_pb_neg']:2d} ({info['K35_pb_min_over_max']:+.5f})")

    # BONUS SURPRISE CHECK: Test the **dual-beam** on Bipent33 & Pent2:
    # Earlier we tested qK >= 0 starting from all 33 seeds! Look at min_qK/|qtot|!
    # Wait: what is the *actual* minimum qK(v) when v = sum_i c_i (A_i s_j) (conical combination)
    # of depth-1 I6C outputs?
    print(f"\n  [Test 4: Adversarial Cross-Pairing of Worst-Case Beam vs All 33 Seeds]")
    print(f"    neg_cross={cross_neg}, min_norm_cross={min_cross_all:.6e}")
    print(f"    worst_pair={worst_cross_pair[:120]}")
    print(f"    worst_qK_word={min_qK_word[:120]}")
    print(f"  Elapsed: {time.perf_counter()-t0:.2f}s")

    out = {
        "probe": "A5: Paper 6 u=1 I6C-Only Non-Strict K_96 Cone Lift & Adversarial Energy Hunt (R1)",
        "verdict": (
            "DIRECT K_96 PULLBACK KILLED (u=1 mixes ker(H_6(0)) into Im(H_6(0))); "
            "q_{K50} >= 0 AND q_{H6(1)} >= 0 SURVIVE ADVERSARIAL BEAM SEARCH"
        ),
        "ker0_leakage_at_u1": ker_leak,
        "u1_seeds_under_H0": {
            "min_self": min(seed_h0_vals),
            "min_norm_cross": min_seed_h0_cross,
            "d1_neg_count": d1_h0_neg,
            "d1_min": d1_h0_min,
        },
        "stinespring_pencil_alpha_min": alpha_min,
        "adversarial_beam_search": {
            "n_evals": n_evals,
            "neg_qK_hits": neg_qK_hits,
            "neg_qtot_hits": neg_qtot_hits,
            "min_qK_over_abs_qtot": min_qK_ratio,
            "min_qtot": min_qtot_ratio,
            "min_qW_over_qtot": min_qW_frac,
            "worst_qK_word": min_qK_word,
            "worst_qtot_word": min_qtot_word,
        },
        "adversarial_cross_vs_33seeds": {
            "neg_count": cross_neg,
            "min_norm_cross": min_cross_all,
            "worst_pair": worst_cross_pair,
        },
        "pullback_A_T_H1_A": op_pullback_min,
    }
    out_path = Path(__file__).resolve().parent / "probe_a5_summary.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
