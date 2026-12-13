#!/usr/bin/env python3
"""
NVIDIA L40S GPU Adversarial S_6-Canonical Ghost Hunter (v2) for Paper 6 Conjecture 8.1
(`NewIdeas/active_spine/vulcan_offload/k6_conj81_hunt/vulcan_k6_l40s_ghost_hunter.py`)
======================================================================================

Uses PyTorch CUDA `float64` batched matrix multiplication on NVIDIA L40S GPUs across ALL 36
bit-for-bit verified cyclic-planar 6-tangle transfer operators:
  - 24 2-to-2 gadgets: `R_0..5`, `TriL_0..5`, `TriR_0..5`, `Pent2_0..5`
  - 12 3-to-3 gadgets: `Hex33_0..5` (6-cycle face), `Bipent33_0..5` (double-pentagon dome)
starting from 33 verified strictly CCW disk-planar seeds across the sub-unitary window `u in (0, 2)`.

Key Upgrade (v2 — Exact S_6-Isotypic Generalized Lorentzian Metric):
  Decomposes `B_6` (`130` dims) via exact integer S_6 projectors into:
    - `[6]`     (dim 1 x mult 3 = 3):   Lorentzian (+2, -1) on u in (1, 2);
    - `[4,2]`   (dim 9 x mult 5 = 45):  Lorentzian (+36, -9) on u in (0, 2);
    - `[2,2,2]` (dim 5 x mult 5 = 25):  Lorentzian (+20, -5) on u in (0, 2);
    - `PD_57`   (57 dims):              STRICTLY positive definite for ALL u > 0.
  Inside each ghost-bearing isotypic block `lam`, solves the canonical S_6-invariant generalized
  eigenproblem `H_lam(u) x = mu H_lam(3) x` so EVERY `H_6(u)`-positive mode has EXACT `0.0` ghost
  energy (eliminating Euclidean basis-mixing artifacts!).

Runs 4 simultaneous adversarial GPU beam cohorts (maximizing `rho_total`, `rho_[6]`, `rho_[4,2]`,
and `rho_[2,2,2]`), an exhaustive `K x K` cross-pairing matrix audit, and 100% exact arbitrary-
precision Python big-integer re-verification of all global & per-irrep extremal witnesses!
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import reduce
import json
from math import gcd
from pathlib import Path
import time
from typing import Any

import numpy as np
from scipy.linalg import eigh as sp_eigh
import torch

U_GRID_NUM_DEN: list[tuple[int, int]] = [
    (1, 16), (1, 8), (1, 4), (3, 8),
    (1, 2), (5, 8), (3, 4), (7, 8),
    (1, 1), (9, 8), (5, 4), (11, 8),
    (3, 2), (13, 8), (7, 4), (15, 8),
]


def eval_poly_tensor_f64(poly_arr: np.ndarray, N_val: float) -> np.ndarray:
    out = np.zeros(poly_arr.shape[:-1], dtype=np.float64)
    p = 1.0
    for d in range(poly_arr.shape[-1]):
        out += poly_arr[..., d].astype(np.float64) * p
        p *= N_val
    return out


def build_canonical_block_projectors(
    Pi_f64: np.ndarray,
    H_u: np.ndarray,
    H_ref: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, int, int, int]:
    """
    Given an S_6-isotypic projector `Pi` (130x130, rank r), compute exact H_u-orthogonal
    positive/negative square-root factor matrices `P_pos` (130 x r_pos) and `P_neg` (130 x r_neg)
    via the S_6-canonical generalized eigenproblem `H_sub(u) x = mu H_sub(3) x`:
      for ANY vector v in R^130, letting v_lam = Pi @ v:
        v_lam^T H(u) v_lam == ||v^T P_pos||_2^2 - ||v^T P_neg||_2^2 !
    """
    U, S, _ = np.linalg.svd(Pi_f64)
    Q = U[:, S > 0.5]  # orthonormal basis of Im(Pi), shape (130, r)
    # Note: since Pi is oblique in orbit basis (not necessarily Euclidean-symmetric!),
    # project vectors via `c = Q^T (Pi v) = (Pi^T Q)^T v`!
    # Wait: let `E = Q` be an orthonormal basis of Im(Pi), so `Pi v = Q (Q^T Pi v)`!
    # Check `||Q Q^T Pi - Pi||` — since cols of Q span Im(Pi), `Q Q^T Pi == Pi` identically!
    assert np.linalg.norm(Q @ (Q.T @ Pi_f64) - Pi_f64) < 1e-10
    C_map = Pi_f64.T @ Q  # (130, r): maps row vector v -> coords `v @ C_map` in basis Q!

    Hu_b = Q.T @ H_u @ Q
    Hu_b = 0.5 * (Hu_b + Hu_b.T)
    Href_b = Q.T @ H_ref @ Q
    Href_b = 0.5 * (Href_b + Href_b.T)

    # Generalized eigh: Hu_b @ W = Href_b @ W @ diag(mu), with W^T Href_b W = I, W^T Hu_b W = diag(mu)!
    # Inverting: coords `y = Q^T Pi v` satisfy `y = W z` => `z = W^{-1} y = (W^T Href_b) y`!
    # Therefore `y^T Hu_b y = z^T diag(mu) z = sum_{mu>0} mu z_i^2 - sum_{mu<0} (-mu) z_i^2`!
    mus, W = sp_eigh(Hu_b, Href_b)
    Z_map = C_map @ (Href_b @ W)  # (130, r): `z = v @ Z_map`!

    tol = 1e-9 * max(1.0, float(np.max(np.abs(mus))))
    pos_m = mus > tol
    neg_m = mus < -tol
    n_pos = int(np.sum(pos_m))
    n_neg = int(np.sum(neg_m))
    n_zero = len(mus) - n_pos - n_neg

    P_pos = Z_map[:, pos_m] * np.sqrt(mus[pos_m])[None, :] if n_pos > 0 else np.zeros((130, 0), dtype=np.float64)
    P_neg = Z_map[:, neg_m] * np.sqrt(-mus[neg_m])[None, :] if n_neg > 0 else np.zeros((130, 0), dtype=np.float64)

    # Sanity check identity `P_pos @ P_pos.T - P_neg @ P_neg.T == Pi^T @ H_u @ Pi`!
    recon = P_pos @ P_pos.T - P_neg @ P_neg.T
    target = Pi_f64.T @ H_u @ Pi_f64
    rel_err = np.linalg.norm(recon - target) / max(1.0, np.linalg.norm(target))
    assert rel_err < 1e-9, f"Canonical block reconstruction failed: rel_err={rel_err}"
    return P_pos, P_neg, n_pos, n_neg, n_zero


def exact_verify_word_int_scaled(
    seed_id: int,
    op_seq: list[int],
    H_int: np.ndarray,
    ops_int: list[np.ndarray],
    seeds_int: list[np.ndarray],
) -> tuple[np.ndarray, int]:
    v = seeds_int[seed_id].copy()
    for op_i in op_seq:
        v = ops_int[op_i] @ v
        nz = [abs(int(x)) for x in v if int(x) != 0]
        if nz:
            g = reduce(gcd, nz)
            if g > 1:
                v = np.array([int(x) // g for x in v], dtype=object)
    Hv = H_int @ v
    quad = sum(int(v[i]) * int(Hv[i]) for i in range(130))
    return v, int(quad)


def exact_block_quad_int(v: np.ndarray, Pi_720: np.ndarray, H_int: np.ndarray) -> int:
    """Compute exact integer `(720 * Pi v)^T H_int (720 * Pi v)` (same sign as `v_lam^T H(u) v_lam`)."""
    vp = Pi_720.astype(object) @ v
    Hvp = H_int @ vp
    return int(sum(int(vp[i]) * int(Hvp[i]) for i in range(130)))


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--task-id", type=int, required=True, help="SLURM array task ID 0..15")
    ap.add_argument("--npz", type=str, default="k6_transfer_operators.npz")
    ap.add_argument("--meta", type=str, default="k6_transfer_operators_meta.json")
    ap.add_argument("--out", type=str, required=True)
    ap.add_argument("--steps", type=int, default=160, help="Beam/evolutionary depth steps")
    ap.add_argument("--beam", type=int, default=2048, help="Beam width kept per step (2048 * 36 = 73,728 tangles/step)")
    ap.add_argument("--cross-k", type=int, default=4096, help="Top-K tangles for pairwise KxK cross-pairing audit")
    ap.add_argument("--seed", type=int, default=20261213)
    args = ap.parse_args()

    t0 = time.perf_counter()
    u_num, u_den = U_GRID_NUM_DEN[args.task_id]
    u_frac = Fraction(u_num, u_den)
    N_frac = Fraction(-2, 1) - u_frac
    u_f = float(u_frac)
    N_f = float(N_frac)

    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    print(f"[k6_conj81_v2] task={args.task_id} u={u_num}/{u_den} ({u_f:.6f}) device={device}", flush=True)

    data = np.load(args.npz)
    meta = json.loads(Path(args.meta).read_text(encoding="utf-8"))
    H6_N = data["H6_N"]
    ops_poly = data["ops_poly"]
    seeds_poly = data["seeds_poly"]
    Pi6_720 = data["Pi6_720"]
    Pi42_720 = data["Pi42_720"]
    Pi222_720 = data["Pi222_720"]
    PiPD_720 = data["PiPD_720"]

    op_names: list[str] = meta["op_names"]
    seed_names: list[str] = meta["seed_names"]
    n_ops = ops_poly.shape[0]
    n_seeds = seeds_poly.shape[0]

    # Exact S_6-canonical Lorentzian projectors at `u` relative to PD reference `H_6(3)` (N = -5)
    H_u = eval_poly_tensor_f64(H6_N, N_f)
    H_u = 0.5 * (H_u + H_u.T)
    H_ref = eval_poly_tensor_f64(H6_N, -5.0)
    H_ref = 0.5 * (H_ref + H_ref.T)

    block_defs = [
        ("6", Pi6_720 / 720.0),
        ("42", Pi42_720 / 720.0),
        ("222", Pi222_720 / 720.0),
        ("PD", PiPD_720 / 720.0),
    ]
    P_pos_blk: dict[str, np.ndarray] = {}
    P_neg_blk: dict[str, np.ndarray] = {}
    inertia_by_blk: dict[str, dict[str, int]] = {}
    for bname, Pi_f in block_defs:
        Pp, Pn, np_, nn_, nz_ = build_canonical_block_projectors(Pi_f, H_u, H_ref)
        P_pos_blk[bname] = Pp
        P_neg_blk[bname] = Pn
        inertia_by_blk[bname] = {"pos": np_, "neg": nn_, "zero": nz_}
    assert inertia_by_blk["PD"]["neg"] == 0 and inertia_by_blk["PD"]["zero"] == 0

    P_pos_tot_np = np.concatenate([P_pos_blk[b] for b in ("6", "42", "222", "PD")], axis=1)
    P_neg_tot_np = np.concatenate([P_neg_blk[b] for b in ("6", "42", "222")], axis=1)
    n_pos_tot = P_pos_tot_np.shape[1]
    n_neg_tot = P_neg_tot_np.shape[1]
    n_zero_tot = 130 - n_pos_tot - n_neg_tot
    print(
        f"  S_6-canonical inertia at u={u_num}/{u_den}: total=(+{n_pos_tot}, -{n_neg_tot}, 0:{n_zero_tot}) "
        f"[6]={inertia_by_blk['6']} [4,2]={inertia_by_blk['42']} [2,2,2]={inertia_by_blk['222']}",
        flush=True,
    )

    ops_f64 = eval_poly_tensor_f64(ops_poly, N_f)
    seeds_f64 = eval_poly_tensor_f64(seeds_poly, N_f)

    ops_T = torch.tensor(np.transpose(ops_f64, (0, 2, 1)), dtype=torch.float64, device=device)
    H_t = torch.tensor(H_u, dtype=torch.float64, device=device)
    P_pos_t = {b: torch.tensor(P_pos_blk[b], dtype=torch.float64, device=device) for b in ("6", "42", "222", "PD")}
    P_neg_t = {b: torch.tensor(P_neg_blk[b], dtype=torch.float64, device=device) for b in ("6", "42", "222")}

    def normalize_rows(V: torch.Tensor) -> torch.Tensor:
        norms = torch.linalg.norm(V, dim=1, keepdim=True)
        return V / torch.clamp(norms, min=1e-30)

    def compute_metrics(V: torch.Tensor) -> dict[str, torch.Tensor]:
        ep = {b: torch.sum((V @ P_pos_t[b]) ** 2, dim=1) for b in ("6", "42", "222", "PD")}
        en = {
            b: (torch.sum((V @ P_neg_t[b]) ** 2, dim=1) if P_neg_t[b].shape[1] > 0 else torch.zeros_like(ep["PD"]))
            for b in ("6", "42", "222")
        }
        ep_tot = ep["6"] + ep["42"] + ep["222"] + ep["PD"]
        en_tot = en["6"] + en["42"] + en["222"]
        # Mask out blocks where block energy itself is negligible (< 1e-22 * ep_tot) so 0/0 doesn't cause noise!
        eps_blk = 1e-22 * torch.clamp(ep_tot, min=1e-300)
        rho_tot = en_tot / torch.clamp(ep_tot, min=1e-300)
        rho_6 = torch.where(ep["6"] + en["6"] > eps_blk, en["6"] / torch.clamp(ep["6"], min=1e-300), torch.zeros_like(rho_tot))
        rho_42 = torch.where(ep["42"] + en["42"] > eps_blk, en["42"] / torch.clamp(ep["42"], min=1e-300), torch.zeros_like(rho_tot))
        rho_222 = torch.where(ep["222"] + en["222"] > eps_blk, en["222"] / torch.clamp(ep["222"], min=1e-300), torch.zeros_like(rho_tot))
        return {
            "tot": rho_tot,
            "6": rho_6,
            "42": rho_42,
            "222": rho_222,
            "en_tot": en_tot,
            "ep_tot": ep_tot,
        }

    rng = np.random.default_rng(args.seed + 1009 * args.task_id)
    V_cur = normalize_rows(torch.tensor(seeds_f64, dtype=torch.float64, device=device))
    words_cur: list[tuple[int, list[int]]] = [(si, []) for si in range(n_seeds)]

    m0 = compute_metrics(V_cur)
    best_rho: dict[str, float] = {}
    best_word: dict[str, tuple[int, list[int]]] = {}
    for k_m in ("tot", "6", "42", "222"):
        bv = float(torch.max(m0[k_m]).item())
        bi = int(torch.argmax(m0[k_m]).item())
        best_rho[k_m] = bv
        best_word[k_m] = words_cur[bi]

    total_evaluated = n_seeds
    best_by_depth: list[dict[str, Any]] = [
        {"depth": 0, **{f"best_{k}": round(best_rho[k], 8) for k in ("tot", "6", "42", "222")}}
    ]

    # 4 specialist cohorts inside the beam: tot (35%), 42 (20%), 222 (20%), 6 (10% if active else tot), random (15%)
    has_neg6 = P_neg_t["6"].shape[1] > 0
    q_tot = int((0.35 if has_neg6 else 0.45) * args.beam)
    q_6 = int(0.15 * args.beam) if has_neg6 else 0
    q_42 = int(0.20 * args.beam)
    q_222 = int(0.20 * args.beam)
    q_rand = args.beam - q_tot - q_6 - q_42 - q_222

    pool_V = V_cur.clone()
    pool_score = torch.maximum(m0["tot"], torch.maximum(m0["42"], torch.maximum(m0["222"], m0["6"])))
    pool_words = list(words_cur)

    for step in range(1, args.steps + 1):
        B = V_cur.shape[0]
        V_exp = torch.einsum("bi,oij->obj", V_cur, ops_T).reshape(n_ops * B, 130)
        raw_norms = torch.linalg.norm(V_exp, dim=1)
        valid_mask = raw_norms > 1e-25
        V_exp = V_exp / torch.clamp(raw_norms.unsqueeze(1), min=1e-30)

        met = compute_metrics(V_exp)
        for k_m in ("tot", "6", "42", "222"):
            met[k_m] = torch.where(valid_mask, met[k_m], torch.full_like(met[k_m], -1.0))
        total_evaluated += int(valid_mask.sum().item())

        step_max: dict[str, float] = {}
        for k_m in ("tot", "6", "42", "222"):
            mv, mi = torch.max(met[k_m], dim=0)
            mv_f = float(mv.item())
            mi_i = int(mi.item())
            step_max[k_m] = mv_f
            if mv_f > best_rho[k_m]:
                best_rho[k_m] = mv_f
                op_w, par_w = divmod(mi_i, B)
                best_word[k_m] = (words_cur[par_w][0], words_cur[par_w][1] + [op_w])

        if step <= 10 or step % 10 == 0 or step_max["tot"] >= 0.99:
            best_by_depth.append({
                "depth": step,
                **{f"step_{k}": round(step_max[k], 8) for k in ("tot", "6", "42", "222")},
                **{f"best_{k}": round(best_rho[k], 8) for k in ("tot", "6", "42", "222")},
            })
        if step % 20 == 0 or step_max["tot"] >= 0.99:
            print(
                f"  [step {step:3d}/{args.steps}] eval={total_evaluated:10,d} "
                f"best=(tot:{best_rho['tot']:.6f}, 6:{best_rho['6']:.6f}, 42:{best_rho['42']:.6f}, 222:{best_rho['222']:.6f}) "
                f"[{time.perf_counter() - t0:.1f}s]",
                flush=True,
            )

        # Deduplicate selections across cohorts using quantized canonical projection signatures
        chosen: list[int] = []
        chosen_set: set[int] = set()
        seen_sig: set[bytes] = set()

        def pick_cohort(scores: torch.Tensor, quota: int) -> None:
            if quota <= 0:
                return
            k_c = min(len(scores), max(quota * 6, 4096))
            _, idxs = torch.topk(scores, k=k_c)
            vecs = V_exp[idxs]
            # Fast compact signature: 4 coords from P_neg_tot + 4 coords from P_pos_42 + 4 coords from P_pos_222
            sig = torch.cat([
                (vecs @ P_neg_t["42"])[:, :4],
                (vecs @ P_neg_t["222"])[:, :4],
                (vecs @ P_pos_t["6"])[:, :2],
            ], dim=1)
            sig_q = torch.round(sig * 1e4).to(torch.int64).cpu().numpy()
            idxs_np = idxs.cpu().numpy()
            added_c = 0
            for pos_i in range(k_c):
                idx_v = int(idxs_np[pos_i])
                if idx_v in chosen_set:
                    continue
                key = sig_q[pos_i].tobytes()
                if key not in seen_sig:
                    seen_sig.add(key)
                    chosen.append(idx_v)
                    chosen_set.add(idx_v)
                    added_c += 1
                    if added_c >= quota:
                        break

        pick_cohort(met["tot"], q_tot)
        pick_cohort(met["42"], q_42)
        pick_cohort(met["222"], q_222)
        if has_neg6:
            pick_cohort(met["6"], q_6)

        valid_idxs = torch.nonzero(valid_mask, as_tuple=False).squeeze(1).cpu().numpy()
        if len(valid_idxs) > 0 and len(chosen) < args.beam:
            need = args.beam - len(chosen)
            pick = rng.choice(valid_idxs, size=min(need, len(valid_idxs)), replace=False)
            for x in pick:
                xi = int(x)
                if xi not in chosen_set:
                    chosen.append(xi)
                    chosen_set.add(xi)

        chosen_t = torch.tensor(chosen[: args.beam], dtype=torch.long, device=device)
        V_next = V_exp[chosen_t]
        words_next = [
            (words_cur[idx % B][0], words_cur[idx % B][1] + [idx // B])
            for idx in chosen[: args.beam]
        ]

        # Update cross-pairing pool with extremal rays from ALL 4 metrics!
        comb_sc = torch.maximum(met["tot"], torch.maximum(met["42"], torch.maximum(met["222"], met["6"])))
        add_k = min(160, len(chosen))
        pool_V = torch.cat([pool_V, V_next[:add_k]], dim=0)
        pool_score = torch.cat([pool_score, comb_sc[chosen_t[:add_k]]], dim=0)
        pool_words.extend(words_next[:add_k])
        if pool_V.shape[0] > args.cross_k * 2:
            keep_vals, keep_idxs = torch.topk(pool_score, k=args.cross_k)
            pool_V = pool_V[keep_idxs]
            pool_score = keep_vals
            pool_words = [pool_words[i] for i in keep_idxs.cpu().tolist()]

        # Periodically inject fresh seeds at the tail
        if step % 15 == 0 and len(V_next) > n_seeds:
            V_seeds_t = normalize_rows(torch.tensor(seeds_f64, dtype=torch.float64, device=device))
            V_next = torch.cat([V_next[:-n_seeds], V_seeds_t], dim=0)
            words_next = words_next[:-n_seeds] + [(si, []) for si in range(n_seeds)]

        V_cur = V_next
        words_cur = words_next

        if best_rho["tot"] >= 1.0 and step >= 20:
            print(f"  !!! POTENTIAL GLOBAL COUNTEREXAMPLE AT STEP {step}: rho_tot={best_rho['tot']:.8f} !!!", flush=True)
            break

    if pool_V.shape[0] > args.cross_k:
        keep_vals, keep_idxs = torch.topk(pool_score, k=args.cross_k)
        pool_V = pool_V[keep_idxs]
        pool_score = keep_vals
        pool_words = [pool_words[i] for i in keep_idxs.cpu().tolist()]

    # Phase 2: Exhaustive K x K Cross-Pairing Matrix on GPU
    K_pool = pool_V.shape[0]
    G_cross = pool_V @ H_t @ pool_V.T
    diag = torch.diag(G_cross)
    denom = torch.sqrt(torch.clamp(torch.abs(diag).unsqueeze(1) * torch.abs(diag).unsqueeze(0), min=1e-300))
    G_norm = G_cross / denom
    min_norm_val, min_flat_idx = torch.min(G_norm.reshape(-1), dim=0)
    min_ci = int(min_flat_idx.item()) // K_pool
    min_cj = int(min_flat_idx.item()) % K_pool
    n_neg_cross = int(torch.sum(G_cross <= 0.0).item())
    min_self_val = float(torch.min(diag).item())
    print(
        f"  [CROSS-PAIRING {K_pool}x{K_pool} = {K_pool*K_pool:,} pairs] "
        f"n_nonpos={n_neg_cross} min_self={min_self_val:.6e} min_norm_cross={float(min_norm_val.item()):.7f}",
        flush=True,
    )

    # Phase 3: 100% Exact Big-Integer Re-Verification of Global + All 3 Irrep Extremal Witnesses!
    H_deg = H6_N.shape[2] - 1
    op_deg = ops_poly.shape[3] - 1
    sd_deg = seeds_poly.shape[2] - 1
    N_num = -2 * u_den - u_num

    def eval_scaled_int_poly(arr: np.ndarray, max_d: int) -> np.ndarray:
        out = np.zeros(arr.shape[:-1], dtype=object)
        for d in range(max_d + 1):
            c_scale = (N_num ** d) * (u_den ** (max_d - d))
            sl = arr[..., d]
            nz = np.nonzero(sl)
            for idx in zip(*nz):
                out[idx] += int(sl[idx]) * c_scale
        return out

    H_int = eval_scaled_int_poly(H6_N, H_deg)
    ops_int = [eval_scaled_int_poly(ops_poly[o], op_deg) for o in range(n_ops)]
    seeds_int = [eval_scaled_int_poly(seeds_poly[s], sd_deg) for s in range(n_seeds)]

    verify_list: list[tuple[str, tuple[int, list[int]]]] = [
        (f"best_{k_m}", best_word[k_m]) for k_m in ("tot", "6", "42", "222")
    ]
    seen_w = {(w[0], tuple(w[1])) for _, w in verify_list}
    for rk in range(min(20, K_pool)):
        w = pool_words[rk]
        wk = (w[0], tuple(w[1]))
        if wk not in seen_w:
            seen_w.add(wk)
            verify_list.append((f"pool_top_{rk}", w))
            if len(verify_list) >= 10:
                break

    exact_verified_records = []
    any_exact_self_nonpos = False
    any_exact_block_neg = {"6": False, "42": False, "222": False}
    for lbl, (sid, oseq) in verify_list:
        v_ex, q_ex = exact_verify_word_int_scaled(sid, oseq, H_int, ops_int, seeds_int)
        q6_ex = exact_block_quad_int(v_ex, Pi6_720, H_int)
        q42_ex = exact_block_quad_int(v_ex, Pi42_720, H_int)
        q222_ex = exact_block_quad_int(v_ex, Pi222_720, H_int)
        if q_ex <= 0:
            any_exact_self_nonpos = True
        if q6_ex < 0:
            any_exact_block_neg["6"] = True
        if q42_ex < 0:
            any_exact_block_neg["42"] = True
        if q222_ex < 0:
            any_exact_block_neg["222"] = True

        # Safe bit-shifted float64 evaluation of canonical block ratios
        v_max = max((abs(int(x)) for x in v_ex), default=0)
        v_rhos: dict[str, float] = {}
        if v_max > 0:
            sh = max(0, v_max.bit_length() - 60)
            denom_f = float(v_max >> sh)
            v_flt = np.array([float(int(x) >> sh) / denom_f for x in v_ex], dtype=np.float64)
            ep_t = float(np.sum((v_flt @ P_pos_tot_np) ** 2))
            en_t = float(np.sum((v_flt @ P_neg_tot_np) ** 2))
            v_rhos["tot"] = round(en_t / max(ep_t, 1e-300), 8)
            for b in ("6", "42", "222"):
                ep_b = float(np.sum((v_flt @ P_pos_blk[b]) ** 2))
                en_b = float(np.sum((v_flt @ P_neg_blk[b]) ** 2)) if P_neg_blk[b].shape[1] > 0 else 0.0
                v_rhos[b] = round(en_b / max(ep_b, 1e-300), 8) if (ep_b + en_b) > 1e-22 * max(ep_t, 1e-300) else 0.0
        exact_verified_records.append({
            "label": lbl,
            "seed_id": sid,
            "seed_name": seed_names[sid],
            "depth": len(oseq),
            "op_seq": oseq,
            "op_names_prefix": [op_names[o] for o in oseq[:16]],
            "exact_int_quad_sign": 1 if q_ex > 0 else (-1 if q_ex < 0 else 0),
            "exact_block_signs": {
                "6": 1 if q6_ex > 0 else (-1 if q6_ex < 0 else 0),
                "42": 1 if q42_ex > 0 else (-1 if q42_ex < 0 else 0),
                "222": 1 if q222_ex > 0 else (-1 if q222_ex < 0 else 0),
            },
            "verified_canonical_rhos": v_rhos,
        })

    v_ci, q_ci = exact_verify_word_int_scaled(pool_words[min_ci][0], pool_words[min_ci][1], H_int, ops_int, seeds_int)
    v_cj, q_cj = exact_verify_word_int_scaled(pool_words[min_cj][0], pool_words[min_cj][1], H_int, ops_int, seeds_int)
    Hv_cj = H_int @ v_cj
    q_cross_ex = sum(int(v_ci[i]) * int(Hv_cj[i]) for i in range(130))
    cs_minor_ex = q_ci * q_cj - q_cross_ex * q_cross_ex

    summary = {
        "version": "v2_s6_canonical_36ops",
        "task_id": args.task_id,
        "u_str": f"{u_num}/{u_den}",
        "u_float": u_f,
        "device": str(device),
        "n_ops": n_ops,
        "s6_canonical_inertia": {"total": {"pos": n_pos_tot, "neg": n_neg_tot, "zero": n_zero_tot}, **inertia_by_blk},
        "total_cyclic_planar_tangles_evaluated": total_evaluated,
        "cross_pairing_pool_size": K_pool,
        "total_cross_pairings_audited": K_pool * K_pool,
        "max_canonical_rho_found": {k: round(best_rho[k], 8) for k in ("tot", "6", "42", "222")},
        "any_self_pairing_nonpos_gpu": bool(min_self_val <= 0.0),
        "any_self_pairing_nonpos_exact_int": any_exact_self_nonpos,
        "any_individual_s6_block_neg_exact_int": any_exact_block_neg,
        "n_cross_pairings_nonpos_gpu": n_neg_cross,
        "min_normalized_cross_pairing_gpu": round(float(min_norm_val.item()), 8),
        "min_cross_pair_exact_int": {
            "tangle_i": {"seed_id": pool_words[min_ci][0], "seed_name": seed_names[pool_words[min_ci][0]], "op_seq": pool_words[min_ci][1]},
            "tangle_j": {"seed_id": pool_words[min_cj][0], "seed_name": seed_names[pool_words[min_cj][0]], "op_seq": pool_words[min_cj][1]},
            "q_ii_pos": bool(q_ci > 0),
            "q_jj_pos": bool(q_cj > 0),
            "q_ij_pos": bool(q_cross_ex > 0),
            "q_ij_sign": 1 if q_cross_ex > 0 else (-1 if q_cross_ex < 0 else 0),
            "cauchy_schwarz_2x2_minor_nonneg": bool(cs_minor_ex >= 0),
        },
        "exact_verified_extremal_tangles": exact_verified_records,
        "best_rho_by_depth": best_by_depth,
        "elapsed_seconds": round(time.perf_counter() - t0, 2),
    }
    Path(args.out).parent.mkdir(parents=True, exist_ok=True)
    Path(args.out).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("=" * 96, flush=True)
    print(
        f"DONE v2 task={args.task_id} u={u_num}/{u_den}: eval={total_evaluated:,} "
        f"max_rho=(tot:{best_rho['tot']:.6f}, 6:{best_rho['6']:.6f}, 42:{best_rho['42']:.6f}, 222:{best_rho['222']:.6f}) "
        f"exact_self_nonpos={any_exact_self_nonpos} block_neg={any_exact_block_neg} "
        f"cross_pos={q_cross_ex > 0} cs_2x2_nonneg={cs_minor_ex >= 0} [{summary['elapsed_seconds']}s]",
        flush=True,
    )
    print("=" * 96, flush=True)


if __name__ == "__main__":
    main()
