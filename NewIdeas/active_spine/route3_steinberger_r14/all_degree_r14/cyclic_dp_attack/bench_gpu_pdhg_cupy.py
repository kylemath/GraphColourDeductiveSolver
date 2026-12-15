#!/usr/bin/env python3
"""
Standalone GPU Restarted-PDHG (PDLP-style) Benchmark on Vulcan L40S (`cupy 14.1.0`)
vs. `highspy 1.14.0` IPX (`16` CPU threads) on a real dumped `r <= 14` Master LP (`.npz`).

Solves:
    min   c^T x
    s.t.  A_ub x <= b_ub
          A_eq x == b_eq
          col_lo <= x <= col_hi
using Ruiz diagonal equilibration + adaptive primal-dual hybrid gradient (Chambolle-Pock)
with ergodic/average restarts on NVIDIA L40S GPU via `cupyx.scipy.sparse.csr_matrix`.
"""
from __future__ import annotations

import argparse
import time
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix, vstack as sp_vstack


def solve_pdhg_gpu(
    c_np: np.ndarray,
    A_ub_csr: csr_matrix,
    b_ub_np: np.ndarray,
    A_eq_csr: csr_matrix,
    b_eq_np: np.ndarray,
    lo_np: np.ndarray,
    hi_np: np.ndarray,
    max_iters: int = 40000,
    tol: float = 1e-4,
    check_every: int = 500,
):
    import cupy as cp
    import cupyx.scipy.sparse as cpsparse

    t0 = time.time()
    m_ub = A_ub_csr.shape[0]
    m_eq = A_eq_csr.shape[0]
    m = m_ub + m_eq
    n = len(c_np)

    A_all = sp_vstack([A_ub_csr, A_eq_csr], format="csr")
    b_all = np.concatenate([b_ub_np, b_eq_np]).astype(np.float64)

    # Ruiz-style infinity/L2 row & col equilibration (4 rounds on CPU before GPU upload)
    d_r = np.ones(m, dtype=np.float64)
    d_c = np.ones(n, dtype=np.float64)
    A_sc = A_all.copy().astype(np.float64)
    for _ in range(5):
        r_norm = np.sqrt(np.maximum(1e-12, np.asarray(A_sc.power(2).sum(axis=1)).ravel()))
        r_inv = 1.0 / np.sqrt(r_norm)
        A_sc = A_sc.multiply(r_inv[:, None])
        d_r *= r_inv
        c_norm = np.sqrt(np.maximum(1e-12, np.asarray(A_sc.power(2).sum(axis=0)).ravel()))
        c_inv = 1.0 / np.sqrt(c_norm)
        A_sc = A_sc.multiply(c_inv[None, :])
        d_c *= c_inv

    A_g = cpsparse.csr_matrix(A_sc)
    AT_g = cpsparse.csr_matrix(A_sc.T.tocsr())
    b_g = cp.asarray(b_all * d_r)
    c_g = cp.asarray(c_np * d_c)
    lo_g = cp.asarray(np.where(lo_np <= -1e18, -1e18, lo_np / d_c))
    hi_g = cp.asarray(np.where(hi_np >= +1e18, +1e18, hi_np / d_c))
    d_r_g = cp.asarray(d_r)
    d_c_g = cp.asarray(d_c)
    b_orig_g = cp.asarray(b_all)
    has_lo_g = cp.asarray(lo_np > -1e17)
    has_hi_g = cp.asarray(hi_np < +1e17)
    lo_orig_safe_g = cp.asarray(np.where(lo_np > -1e17, lo_np, 0.0))
    hi_orig_safe_g = cp.asarray(np.where(hi_np < +1e17, hi_np, 0.0))

    # Estimate ||A_sc||_2 via 25 power iterations on GPU
    v = cp.ones(n, dtype=cp.float64)
    v /= cp.linalg.norm(v)
    norm_A = 1.0
    for _ in range(25):
        u = A_g @ v
        nu = float(cp.linalg.norm(u))
        if nu < 1e-15:
            break
        v = AT_g @ (u / nu)
        nv = float(cp.linalg.norm(v))
        norm_A = nv
        v /= max(1e-15, nv)

    eta = 0.90 / max(1e-8, norm_A)
    omega = 1.0  # primal/dual weight ratio

    x = cp.clip(cp.zeros(n, dtype=cp.float64), lo_g, hi_g)
    y = cp.zeros(m, dtype=cp.float64)
    x_avg = x.copy()
    y_avg = y.copy()
    avg_cnt = 0
    best_res = 1e18

    cp.cuda.Stream.null.synchronize()
    t_setup = time.time() - t0
    print(f"[GPU-PDHG] Setup+Ruiz+PowerIter in {t_setup:.2f}s | m={m:,} ({m_ub:,} ub + {m_eq:,} eq), n={n:,}, ||A_sc||_2={norm_A:.3f}", flush=True)

    for k in range(1, max_iters + 1):
        tau = eta / omega
        sigma = eta * omega
        x_prev = x
        x = cp.clip(x - tau * (c_g + (AT_g @ y)), lo_g, hi_g)
        x_bar = 2.0 * x - x_prev
        y = y + sigma * ((A_g @ x_bar) - b_g)
        # Dual cone: A_ub x <= b_ub corresponds to y[:m_ub] >= 0 in min_x max_{y_ub >= 0} c^T x + y^T (A x - b)
        y[:m_ub] = cp.maximum(0.0, y[:m_ub])

        avg_cnt += 1
        w_a = 2.0 / (avg_cnt + 1.0)
        x_avg = (1.0 - w_a) * x_avg + w_a * x
        y_avg = (1.0 - w_a) * y_avg + w_a * y

        if k % check_every == 0:
            # Evaluate unscaled primal + dual + KKT gap residuals on both x_avg and x
            best_cand_kkt = 1e18
            best_cand_x = x_avg
            log_tuple = (0.0, 0.0, 0.0, 0.0, 0.0)
            for cand_name, xc, yc in (("avg", x_avg, y_avg), ("cur", x, y)):
                ax = (A_g @ xc) / d_r_g
                v_ub = float(cp.max(cp.maximum(0.0, ax[:m_ub] - b_orig_g[:m_ub]))) if m_ub > 0 else 0.0
                v_eq = float(cp.max(cp.abs(ax[m_ub:] - b_orig_g[m_ub:]))) if m_eq > 0 else 0.0
                p_res = max(v_ub, v_eq)

                # Unscaled reduced costs r = c + A^T y_unsc
                r_unsc = (c_g + (AT_g @ yc)) / d_c_g
                r_pos = cp.maximum(0.0, r_unsc)
                r_neg = cp.maximum(0.0, -r_unsc)
                d_viol_lo = float(cp.max(cp.where(has_lo_g, 0.0, r_pos)))
                d_viol_hi = float(cp.max(cp.where(has_hi_g, 0.0, r_neg)))
                d_res = max(d_viol_lo, d_viol_hi)

                p_obj = float(cp.dot(c_g, xc))
                d_obj = float(
                    -cp.dot(b_g, yc)
                    + cp.dot(lo_orig_safe_g, cp.where(has_lo_g, r_pos, 0.0))
                    - cp.dot(hi_orig_safe_g, cp.where(has_hi_g, r_neg, 0.0))
                )
                rel_gap = abs(p_obj - d_obj) / (1.0 + abs(p_obj) + abs(d_obj))
                kkt_err = max(p_res, d_res, rel_gap)
                if kkt_err < best_cand_kkt:
                    best_cand_kkt = kkt_err
                    best_cand_x = xc
                    log_tuple = (p_obj, d_obj, p_res, d_res, rel_gap)

            p_obj, d_obj, p_res, d_res, rel_gap = log_tuple
            print(
                f"  [iter {k:5d} | {time.time()-t0:5.2f}s] p_obj={p_obj:+.6f} d_obj={d_obj:+.6f} "
                f"p_viol={p_res:.2e} d_viol={d_res:.2e} gap={rel_gap:.2e} omega={omega:.2e}",
                flush=True,
            )

            # Adaptive primal/dual balancing + periodic restart
            if p_res > 1e-12 and d_res > 1e-12:
                omega = float(np.clip(omega * np.sqrt(p_res / d_res), 1e-3, 1e3))
            if best_cand_kkt < best_res * 0.8 and avg_cnt >= 1000:
                best_res = best_cand_kkt
                x = x_avg.copy()
                y = y_avg.copy()
                avg_cnt = 0
            else:
                best_res = min(best_res, best_cand_kkt)
            if best_cand_kkt <= tol:
                cp.cuda.Stream.null.synchronize()
                return cp.asnumpy(best_cand_x * d_c_g), best_cand_kkt, time.time() - t0, k

    cp.cuda.Stream.null.synchronize()
    x_unsc = cp.asnumpy(x_avg * d_c_g)
    return x_unsc, best_res, time.time() - t0, max_iters


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lp", type=str, required=True)
    ap.add_argument("--max-iters", type=int, default=40000)
    ap.add_argument("--tol", type=float, default=1e-4)
    ap.add_argument("--threads", type=int, default=16)
    args = ap.parse_args()

    d = np.load(args.lp)
    c = d["c"]
    A_ub = csr_matrix((d["Aub_data"], d["Aub_indices"], d["Aub_indptr"]), shape=tuple(d["Aub_shape"]))
    b_ub = d["b_ub"]
    A_eq = csr_matrix((d["Aeq_data"], d["Aeq_indices"], d["Aeq_indptr"]), shape=tuple(d["Aeq_shape"]))
    b_eq = d["b_eq"]
    lo = d["col_lo"]
    hi = d["col_hi"]
    print(f"Loaded LP {args.lp}: A_ub={A_ub.shape} (nnz={A_ub.nnz:,}), A_eq={A_eq.shape} (nnz={A_eq.nnz:,})", flush=True)

    # 1. Benchmark GPU PDHG
    x_gpu, res_gpu, dt_gpu, it_gpu = solve_pdhg_gpu(c, A_ub, b_ub, A_eq, b_eq, lo, hi, max_iters=args.max_iters, tol=args.tol)
    print(f"\n[RESULT GPU-PDHG] time={dt_gpu:.2f}s iters={it_gpu} obj={float(c @ x_gpu):+.6f} max_p_viol={res_gpu:.2e}", flush=True)

    # 2. Benchmark CPU HiGHS IPX (16 threads)
    try:
        import sys
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        from solve_r14_compact_jt_lp import solve_lp_fast
        bnds = [(None if l <= -1e18 else float(l), None if h >= 1e18 else float(h)) for l, h in zip(lo, hi)]
        t_cpu = time.time()
        x_cpu, _, _, st = solve_lp_fast(c, A_ub.tocsc(), b_ub, A_eq.tocsc(), b_eq, bnds, method="ipm", time_limit=300.0, threads=args.threads, crossover=False, tol=5e-6)
        dt_cpu = time.time() - t_cpu
        if x_cpu is not None:
            v_ub_c = float(np.max(np.maximum(0.0, A_ub @ x_cpu - b_ub)))
            v_eq_c = float(np.max(np.abs(A_eq @ x_cpu - b_eq)))
            print(f"[RESULT CPU-IPX ] time={dt_cpu:.2f}s status={st} obj={float(c @ x_cpu):+.6f} max_p_viol={max(v_ub_c, v_eq_c):.2e} | SPEEDUP={dt_cpu/max(1e-6, dt_gpu):.2f}x", flush=True)
    except Exception as e:
        print(f"[CPU-IPX skip]: {e}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
