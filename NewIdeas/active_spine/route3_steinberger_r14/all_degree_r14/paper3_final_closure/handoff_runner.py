#!/usr/bin/env python3
"""
Downstream Handoff & End-to-End Certification Runner for Paper 3
(Steinberger All-Degree d = 5..inf, r <= 14, 0-C Pure-D Unavoidability).

Safely gates closure on:
  - Default `v8` mode: BOTH `paper3_v4_exact_int.json` (completion sentinel written after
    `paper3_v4_global_solution.npz` is completely written) AND valid `paper3_v4_global_solution.npz`.
  - Explicit `--sol-path <path>`: validates `<path>` (e.g., `diag_alt_solvers/candidate_global_solution.npz`)
    and passes it directly to `certify_paper3_exact_int.main(sol_path)` without touching
    `paper3_v4_global_solution.npz` or `paper3_v8_state.pkl`.

Upon closure, executes in exact dependency order:
  1. `all_degree_r14/verify_lean_steinberger_spine.py` (builds `.build/SteinbergerAllDegSpine.olean` via `nice -n 10 lean -j 1`)
  2. `certify_paper3_exact_int.main(sol_path)` (`node_cap = 0`, `SCALE_FIN = 720,720`, `SCALE_I = 720,720,000`)
  3. `verify_paper3_concrete_lean.py` (`Paper3ConcreteCert.lean` via `nice -n 10 lean -j 1`, `0 sorry`, `0 native_decide`)
  4. `manuscripts/paper3_steinberger_r14/gen_stats_and_figures.py` + `pdflatex` + `bibtex` + `pdflatex` + `pdflatex`

Supports `--check-status` and `--dry-run` modes that inspect closure readiness without failing when pending.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import pickle
import re
import shutil
import subprocess
import sys
import time
import numpy as np

P3 = Path(__file__).resolve().parent
ALLDEG = P3.parent
REPO_ROOT = ALLDEG.parents[3]
MS_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "manuscripts" / "paper3_steinberger_r14"

V8_SENTINEL = P3 / "paper3_v4_exact_int.json"
V8_SOL_NPZ = P3 / "paper3_v4_global_solution.npz"
V8_STATE_PKL = P3 / "paper3_v8_state.pkl"
SPINE_VERIFIER = ALLDEG / "verify_lean_steinberger_spine.py"
SPINE_OLEAN = ALLDEG / "lean_steinberger_r14" / ".build" / "SteinbergerAllDegSpine.olean"
CONCRETE_VERIFIER = P3 / "verify_paper3_concrete_lean.py"
CERT_SUMMARY_JSON = P3 / "paper3_certified_summary.json"
CERT_I_NPZ = P3 / "paper3_clamped_I_certified_exact_int.npz"
CONCRETE_LEAN = P3 / "Paper3ConcreteCert.lean"
CONCRETE_OLEAN = P3 / ".lean_build" / "Paper3ConcreteCert.olean"
GEN_STATS_PY = MS_DIR / "gen_stats_and_figures.py"
STATS_MACROS_TEX = MS_DIR / "stats_macros.tex"
MANUSCRIPT_TEX = MS_DIR / "paper3_steinberger_r14.tex"
MANUSCRIPT_PDF = MS_DIR / "paper3_steinberger_r14.pdf"

SCALE_FIN = 720_720
REQUIRED_SOL_KEYS = (
    "w_loc",
    "active_ks",
    "f8_int",
    "f9_int",
    "fb_int",
    "alpha",
    "ep_names",
    "raw_max_5g_int",
)


def find_tex_tool(name: str) -> str:
    texbin = Path("/Library/TeX/texbin") / name
    if texbin.exists():
        return str(texbin)
    found = shutil.which(name)
    if found:
        return found
    raise FileNotFoundError(f"Could not locate LaTeX tool `{name}` in /Library/TeX/texbin or PATH")


def validate_solution_npz(sol_path: Path) -> tuple[bool, str, dict]:
    if not sol_path.exists():
        return False, f"Missing solution archive: {sol_path}", {}
    try:
        with np.load(sol_path, allow_pickle=False) as z:
            keys = set(z.files)
            missing = [k for k in REQUIRED_SOL_KEYS if k not in keys]
            if missing:
                return False, f"Missing required keys in {sol_path.name}: {missing}", {}

            w_loc = z["w_loc"]
            active_ks = z["active_ks"]
            f8 = z["f8_int"]
            f9 = z["f9_int"]
            fb = z["fb_int"]
            alpha = z["alpha"].astype(np.float64)
            ep_names = z["ep_names"]
            m5g = int(np.asarray(z["raw_max_5g_int"]).item())

            if w_loc.ndim != 1 or active_ks.ndim != 1 or len(w_loc) != len(active_ks) or len(w_loc) == 0:
                return False, f"Invalid w_loc/active_ks shapes: {w_loc.shape}, {active_ks.shape}", {}
            if f8.shape != (1100,) or f9.shape != (480,) or fb.shape != (324,):
                return False, f"Invalid crown shapes: f8={f8.shape}, f9={f9.shape}, fb={fb.shape}", {}
            if alpha.ndim != 1 or ep_names.ndim != 1 or len(alpha) != len(ep_names) or len(alpha) == 0:
                return False, f"Invalid alpha/ep_names shapes: {alpha.shape}, {ep_names.shape}", {}
            if not np.all(np.isfinite(alpha)) or float(alpha.min()) < -1e-12 or abs(float(alpha.sum()) - 1.0) > 1e-4:
                return False, f"Invalid DW alpha weights: min={float(alpha.min()):.3e}, sum={float(alpha.sum()):.6f}", {}
            if 15 * m5g >= 9 * SCALE_FIN:
                return False, f"d>=15 tail cap breached: 15*{m5g} >= 9*{SCALE_FIN}", {}

            meta = {
                "path": str(sol_path),
                "K": int(len(w_loc)),
                "M": int(len(alpha)),
                "nz_eps": int(np.sum(alpha > 1e-9)),
                "raw_max_5g_int": m5g,
                "raw_max_5g_float": round(m5g / SCALE_FIN, 6),
                "has_ep_paths": "ep_paths" in keys,
            }
            return True, "VALID_SOLUTION_NPZ", meta
    except Exception as exc:
        return False, f"Failed reading {sol_path}: {exc}", {}


def inspect_v8_state_readonly() -> dict:
    info: dict = {"exists": V8_STATE_PKL.exists()}
    if not V8_STATE_PKL.exists():
        return info
    st_stat = V8_STATE_PKL.stat()
    info["size_bytes"] = int(st_stat.st_size)
    info["mtime_utc"] = datetime.fromtimestamp(st_stat.st_mtime, tz=timezone.utc).isoformat()
    try:
        with open(V8_STATE_PKL, "rb") as f:
            st = pickle.load(f)
        info["readable"] = True
        info["n_shells"] = int(len(st.get("shell_rows", [])))
        info["n_active_shells"] = int(len(st.get("active_sh_set", ())))
        info["M_eps"] = int(len(st.get("ep_names", ())))
        info["act_by_d"] = {int(k): int(len(v)) for k, v in sorted(st.get("act_by_d", {}).items())}
    except Exception as exc:
        info["readable"] = False
        info["read_error"] = str(exc)
    return info


def count_pending_macros() -> tuple[int, list[str]]:
    if not STATS_MACROS_TEX.exists():
        return -1, []
    txt = STATS_MACROS_TEX.read_text(encoding="utf-8")
    pending = re.findall(r"\\newcommand\{\\(\w+)\}\{\[pending\]\}", txt)
    return len(pending), pending


def gather_status(sol_path_arg: Path | None) -> dict:
    v8_sentinel_ok = V8_SENTINEL.exists()
    v8_sol_ok, v8_sol_msg, v8_sol_meta = validate_solution_npz(V8_SOL_NPZ)
    v8_ready = v8_sentinel_ok and v8_sol_ok

    custom_status = None
    if sol_path_arg is not None:
        c_ok, c_msg, c_meta = validate_solution_npz(sol_path_arg)
        custom_status = {"path": str(sol_path_arg), "ready": c_ok, "message": c_msg, "meta": c_meta}

    n_pending, pending_names = count_pending_macros()
    return {
        "mode": "explicit_sol_path" if sol_path_arg is not None else "v8_sentinel_gated",
        "closure_ready": custom_status["ready"] if custom_status is not None else v8_ready,
        "v8_closure": {
            "sentinel_exists": v8_sentinel_ok,
            "sentinel_path": str(V8_SENTINEL),
            "solution_valid": v8_sol_ok,
            "solution_message": v8_sol_msg,
            "solution_meta": v8_sol_meta,
        },
        "custom_solution": custom_status,
        "v8_live_state": inspect_v8_state_readonly(),
        "downstream": {
            "spine_olean_exists": SPINE_OLEAN.exists(),
            "certified_summary_exists": CERT_SUMMARY_JSON.exists(),
            "certified_I_npz_exists": CERT_I_NPZ.exists(),
            "concrete_lean_exists": CONCRETE_LEAN.exists(),
            "concrete_olean_exists": CONCRETE_OLEAN.exists(),
            "stats_macros_pending_count": n_pending,
            "stats_macros_pending_names": pending_names,
            "manuscript_pdf_exists": MANUSCRIPT_PDF.exists(),
        },
    }


def run_step(cmd: list[str], cwd: Path, label: str) -> None:
    print(f"\n>>> [{label}] {' '.join(cmd)}", flush=True)
    res = subprocess.run(cmd, cwd=str(cwd), check=False)
    if res.returncode != 0:
        raise RuntimeError(f"Step `{label}` failed with exit code {res.returncode}")


def compile_manuscript() -> None:
    pdflatex = find_tex_tool("pdflatex")
    bibtex = find_tex_tool("bibtex")
    stem = MANUSCRIPT_TEX.stem
    run_step([pdflatex, "-interaction=nonstopmode", "-halt-on-error", MANUSCRIPT_TEX.name], MS_DIR, "MS pdflatex pass 1")
    run_step([bibtex, stem], MS_DIR, "MS bibtex")
    run_step([pdflatex, "-interaction=nonstopmode", "-halt-on-error", MANUSCRIPT_TEX.name], MS_DIR, "MS pdflatex pass 2")
    run_step([pdflatex, "-interaction=nonstopmode", "-halt-on-error", MANUSCRIPT_TEX.name], MS_DIR, "MS pdflatex pass 3")

    log_path = MS_DIR / f"{stem}.log"
    if log_path.exists():
        log_txt = log_path.read_text(encoding="utf-8", errors="replace")
        bad_patterns = [
            "LaTeX Warning: Reference ",
            "LaTeX Warning: Citation ",
            "LaTeX Warning: There were undefined references",
            "Undefined control sequence",
        ]
        hits = [p for p in bad_patterns if p in log_txt]
        assert not hits, f"LaTeX log reported unresolved issues: {hits}"
    assert MANUSCRIPT_PDF.exists(), f"Expected compiled PDF missing: {MANUSCRIPT_PDF}"


def run_pipeline(sol_path: Path) -> None:
    t0 = time.time()
    print("=" * 88, flush=True)
    print(f"PAPER 3 DOWNSTREAM HANDOFF RUNNER — TARGET: {sol_path}", flush=True)
    print("=" * 88, flush=True)

    # Step 1: Lean 4 spine (builds SteinbergerAllDegSpine.olean via `nice -n 10 lean -j 1`)
    run_step([sys.executable, str(SPINE_VERIFIER)], REPO_ROOT, "1/4 Lean 4 Spine (23/23)")
    assert SPINE_OLEAN.exists(), f"Missing built spine olean: {SPINE_OLEAN}"

    # Step 2: Exact-Z certification (`node_cap = 0`, `SCALE_FIN = 720,720`, `SCALE_I = 720,720,000`)
    print(f"\n>>> [2/4 Exact-Z Global Certification] certify_paper3_exact_int.main({sol_path})", flush=True)
    if str(P3) not in sys.path:
        sys.path.insert(0, str(P3))
    import certify_paper3_exact_int  # type: ignore
    certify_paper3_exact_int.main(sol_path=sol_path)
    assert CERT_SUMMARY_JSON.exists(), f"Missing {CERT_SUMMARY_JSON}"
    assert CERT_I_NPZ.exists(), f"Missing {CERT_I_NPZ}"

    # Step 3: Concrete Lean 4 certificate instantiation & axiom audit (`nice -n 10 lean -j 1`)
    run_step([sys.executable, str(CONCRETE_VERIFIER)], REPO_ROOT, "3/4 Concrete Lean 4 Check")
    assert CONCRETE_OLEAN.exists(), f"Missing built concrete olean: {CONCRETE_OLEAN}"

    # Step 4: Populate stats_macros.tex, regenerate figures, and compile Paper 3 PDF
    run_step([sys.executable, str(GEN_STATS_PY)], REPO_ROOT, "4a/4 Manuscript Stats & Figures")
    n_pending, pending_names = count_pending_macros()
    assert n_pending == 0, f"Expected 0 [pending] macros after closure, found {n_pending}: {pending_names}"
    compile_manuscript()

    print(
        f"\nPASS_PAPER3_HANDOFF_PIPELINE: ALL 4 STEPS COMPLETED CLEANLY "
        f"(0 pending macros, PDF={MANUSCRIPT_PDF.name}) [{time.time()-t0:.1f}s]",
        flush=True,
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Paper 3 closure gating and downstream certification runner.")
    parser.add_argument(
        "--sol-path",
        type=Path,
        default=None,
        help="Optional explicit candidate global solution .npz (bypasses v8 sentinel without touching paper3_v4_global_solution.npz).",
    )
    parser.add_argument(
        "--check-status",
        action="store_true",
        help="Inspect closure & downstream readiness (read-only) and exit 0 even if closure is pending.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Validate inputs and print the 4-step execution plan without modifying any files (exits 0 even if pending).",
    )
    args = parser.parse_args()

    sol_arg = args.sol_path.resolve() if args.sol_path is not None else None
    status = gather_status(sol_arg)

    if args.check_status:
        print(json.dumps(status, indent=2))
        return 0

    target_sol = sol_arg if sol_arg is not None else V8_SOL_NPZ
    if args.dry_run:
        print(json.dumps(status, indent=2))
        print("\nPlanned 4-step downstream execution order:")
        print(f"  1. {sys.executable} {SPINE_VERIFIER}")
        print(f"  2. certify_paper3_exact_int.main(Path({str(target_sol)!r}))")
        print(f"  3. {sys.executable} {CONCRETE_VERIFIER}")
        print(f"  4. {sys.executable} {GEN_STATS_PY} && pdflatex/bibtex/pdflatex/pdflatex in {MS_DIR}")
        if not status["closure_ready"]:
            print("\n[DRY-RUN] Closure not yet reached; no files modified.")
        else:
            print("\n[DRY-RUN] Closure artifacts validated; ready to execute.")
        return 0

    if not status["closure_ready"]:
        print("CLOSURE_PENDING: Required closure artifacts are not ready yet.", file=sys.stderr)
        print(json.dumps(status, indent=2), file=sys.stderr)
        return 2

    run_pipeline(target_sol)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
