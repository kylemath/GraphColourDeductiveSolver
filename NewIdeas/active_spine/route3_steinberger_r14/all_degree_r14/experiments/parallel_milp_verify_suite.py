#!/usr/bin/env python3
"""
Parallel Zero-Trust Track 3 / Route 3 End-to-End Verification & Compression Orchestrator
(strictly isolated in `experiments/parallel_milp_verify_suite.py`, default 3 workers, `nice -n 10`).

Schedules verifiers Longest-Job-First across `--workers` (default 3) so wall-clock time equals
the critical path rather than the serial sum:
  1. Standalone Route 3 & Track 3 Verifiers (run concurrently):
     - `certify_seam_chebyshev_decoupling.py` (optional `--fast-only` skips the 120s LP benchmark)
     - `verify_lean_steinberger_spine.py` (`23` Lean 4 pure-kernel theorems)
     - `verify_r13_vs_r14_phase_transition.py` (`T_6`, `C_5`, `r <= 13` exact-Z Farkas barrier)
     - `verify_clamped_I_dist2sound_exact_int.py` (`147,663` `dist >= 2`-sound `I`-tiles)
     - `verify_clamped_I_147k_exact_int.py`
     - `verify_steinberger_567_r14_exact_int.py`
     - `verify_phase11_om0_exact_int.py`
     - `verify_steinberger_all_deg_r14_exact_int.py`
  2. When `phi_HB_coupled_exact_int.json` is present (or passed via `--hb-cert`):
     - Concurrently runs `verify_steinberger_r14_complete_proof_exact_int.py` on the full `11,667`-config
       bank AND `run_alldeg_milp_compression_and_sparsify.py` (`Direction 3`), followed immediately by
       `verify_steinberger_r14_complete_proof_exact_int.py` on `(phi_HB_coupled_sparse_exact_int.json,
       i_cert, steinberger_r14_alldeg_compressed_bank.txt)`!
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
from pathlib import Path
import subprocess
import sys
import time

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
R3 = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
OUT = R3 / "all_degree_r14"
EXP = OUT / "experiments"


def _run_cmd(name: str, cmd: list[str]) -> tuple[str, int, float, str, str]:
    ts = time.time()
    r = subprocess.run(["nice", "-n", "10"] + cmd, cwd=str(REPO), capture_output=True, text=True)
    return name, r.returncode, time.time() - ts, r.stdout, r.stderr


def main() -> None:
    ap = argparse.ArgumentParser(description="Parallel Track 3 / Route 3 zero-trust verification suite")
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--fast-only", action="store_true", help="Skip 120s decoupled LP benchmark in certify_seam_chebyshev_decoupling.py")
    ap.add_argument("--hb-cert", type=Path, default=OUT / "phi_HB_coupled_exact_int.json")
    ap.add_argument("--i-cert", type=str, default=str(OUT / "clamped_I_coupled_exact_int.npz"))
    ap.add_argument("--out-dir", type=Path, default=OUT)
    args = ap.parse_args()

    workers = max(1, min(4, args.workers))
    t0 = time.time()

    # Ordered Longest-Job-First so 3 workers achieve near-optimal critical-path wall time!
    jobs: list[tuple[str, list[str]]] = []
    if not args.fast_only:
        jobs.append(("Dir1_SeamChebyshevDecoupling", [sys.executable, str(OUT / "certify_seam_chebyshev_decoupling.py")]))
    jobs.extend([
        ("Dir4_LeanSteinbergerSpine", [sys.executable, str(OUT / "verify_lean_steinberger_spine.py")]),
        ("Dir5_R13vsR14PhaseTransition", [sys.executable, str(OUT / "verify_r13_vs_r14_phase_transition.py")]),
        ("Dir2_ClampedIDist2Sound", [sys.executable, str(OUT / "verify_clamped_I_dist2sound_exact_int.py")]),
        ("Route3_ClampedI147k", [sys.executable, str(OUT / "verify_clamped_I_147k_exact_int.py")]),
        ("Route3_567PureDExactInt", [sys.executable, str(R3 / "verify_steinberger_567_r14_exact_int.py")]),
        ("Route3_Phase11Om0", [sys.executable, str(OUT / "verify_phase11_om0_exact_int.py")]),
        ("Route3_AllDegBarriers", [sys.executable, str(OUT / "verify_steinberger_all_deg_r14_exact_int.py")]),
    ])

    has_hb = args.hb_cert.exists()
    if has_hb:
        full_sum = args.out_dir / "steinberger_r14_complete_proof_summary.json"
        jobs.insert(0, (
            "Master_CompleteProof_FullBank",
            [
                sys.executable, str(OUT / "verify_steinberger_r14_complete_proof_exact_int.py"),
                str(args.hb_cert), str(args.i_cert), str(OUT / "unified_pured_r14_bank_alldeg.txt"),
                "--summary-out", str(full_sum),
            ],
        ))
        jobs.insert(0, (
            "Dir3_AllDegMILPCompressAndSparsify",
            [
                sys.executable, str(OUT / "run_alldeg_milp_compression_and_sparsify.py"),
                str(args.hb_cert), "--i-cert", str(args.i_cert),
                "--out-dir", str(args.out_dir), "--workers", str(max(1, min(3, workers))),
            ],
        ))

    print(f"=== PARALLEL TRACK 3 / ROUTE 3 VERIFICATION SUITE ({len(jobs)} jobs, {workers} workers, hb_cert_present={has_hb}) ===", flush=True)
    results = []
    sum_cpu_wall = 0.0
    failed = 0

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(_run_cmd, name, cmd) for name, cmd in jobs]
        for f in concurrent.futures.as_completed(futs):
            name, rc, dt, out, err = f.result()
            sum_cpu_wall += dt
            tail = (out.strip().splitlines() or [""])[-1]
            print(f"  [EXIT {rc}] {name:34s} ({dt:6.2f}s) | {tail}", flush=True)
            results.append({"name": name, "exit_code": rc, "wall_seconds": round(dt, 2), "tail": tail})
            if rc != 0:
                failed += 1
                print(f"--- FAILURE OUTPUT ({name}) ---\nSTDOUT:\n{out[-2000:]}\nSTDERR:\n{err[-2000:]}", flush=True)

    # If Direction 3 just produced the compressed bank & sparsified HB rules, immediately verify that pair too!
    if has_hb and failed == 0:
        comp_bank = args.out_dir / "steinberger_r14_alldeg_compressed_bank.txt"
        sparse_hb = args.out_dir / "phi_HB_coupled_sparse_exact_int.json"
        sparse_sum = args.out_dir / "steinberger_r14_complete_proof_sparse_compressed_summary.json"
        name, rc, dt, out, err = _run_cmd(
            "Master_CompleteProof_CompressedSparse",
            [
                sys.executable, str(OUT / "verify_steinberger_r14_complete_proof_exact_int.py"),
                str(sparse_hb), str(args.i_cert), str(comp_bank),
                "--summary-out", str(sparse_sum),
            ],
        )
        sum_cpu_wall += dt
        tail = (out.strip().splitlines() or [""])[-1]
        print(f"  [EXIT {rc}] {name:34s} ({dt:6.2f}s) | {tail}", flush=True)
        results.append({"name": name, "exit_code": rc, "wall_seconds": round(dt, 2), "tail": tail})
        if rc != 0:
            failed += 1
            print(f"--- FAILURE OUTPUT ({name}) ---\nSTDOUT:\n{out[-2000:]}\nSTDERR:\n{err[-2000:]}", flush=True)

    tot_wall = time.time() - t0
    report = {
        "status": "PASS_ALL_EXIT_0" if failed == 0 else "FAILED",
        "workers": workers,
        "hb_cert_present": has_hb,
        "jobs_total": len(results),
        "jobs_failed": failed,
        "suite_wall_seconds": round(tot_wall, 2),
        "serial_sum_seconds": round(sum_cpu_wall, 2),
        "parallel_speedup": round(sum_cpu_wall / max(tot_wall, 1e-6), 2),
        "results": results,
    }
    (EXP / "parallel_milp_verify_suite_report.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(
        f"\n*** SUITE RESULT: {len(results)-failed}/{len(results)} EXIT 0 | "
        f"wall={tot_wall:.2f}s vs serial_sum={sum_cpu_wall:.2f}s ({sum_cpu_wall/max(tot_wall,1e-6):.2f}x speedup) ***"
    )
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
