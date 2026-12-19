#!/usr/bin/env python3
"""
Sutherland-Style Multi-Kernel Lean 4 Verification Runner
========================================================
For each theorem in `catalog.json`:
  1. Compiles `statements/<Name>.lean`, `challenges/<Name>Proved.lean`, and
     `bridges/<Name>Proved.lean` (`logs/<Name>/compile.log`).
  2. Runs `#print axioms <Name>Proved.theoremProved` (`logs/<Name>/axioms.log`),
     asserting only standard axioms (`propext`, `Classical.choice`, `Quot.sound`, or `[]`).
  3. Exports `<Name>Proved.challenge.ndjson` and `<Name>Proved.solution.ndjson` via
     `leanexport` (pruned to `<Name>Proved.theoremProved` + Lake comparator built-in pins),
     computes uncompressed & zstd-compressed sizes + SHA-256 digests.
  4. Replays the solution export across 6 independent kernels + `lake comparator --paranoid`:
       - `leanchecker --from-export`          (`lean-default.log`)
       - `leanchecker-paranoid --from-export` (`lean-paranoid.log`)
       - `lean4lean --import`                 (`lean4lean.log`)
       - `nanoda_bin` (1 thread, main stack)  (`nanoda.log`)
       - `con-leche --verified`               (`con-leche.log`)
       - `con-ron --verified`                 (`con-ron.log`)
       - `lake comparator --paranoid`         (`judge.log`, with 1-thread nanoda fallback if 4-thread worker stack overflows)
  5. Writes `logs/env.txt`, `logs/inputs.sha256`, `logs/src.sha256`, `logs/timeline.txt`,
     and `results.json`.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime as dt
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import threading
import time
from pathlib import Path

SUITE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SUITE_DIR.parent.parent.parent
sys.path.insert(0, str(REPO_ROOT / "referee_kit"))
import build_incremental as bi  # read-only import of helper functions

TC = bi.resolve_toolchain()
TC_BIN = TC / "bin"

BUILD_DIR = SUITE_DIR / ".build"
STMT_BUILD = BUILD_DIR / "stmt"
CHAL_BUILD = BUILD_DIR / "chal"
SOL_BUILD = BUILD_DIR / "sol"
SRC_BUILD = BUILD_DIR / "src"
WRAP_BIN = BUILD_DIR / "wrap_bin"
EXPORTS_DIR = SUITE_DIR / "exports"
LOGS_DIR = SUITE_DIR / "logs"

COMPARATOR_PINS = [
    "propext", "Quot.sound", "Classical.choice", "Quot.lift", "Quot.mk",
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.mod", "Nat.div",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String.mk", "String.ofList", "Char.ofNat", "Bool.true", "Bool.false", "List.cons",
    "eagerReduce", "optParam", "autoParam", "semiOutParam", "outParam",
]

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def fmt_duration(sec: float) -> str:
    if sec < 1.0:
        return f"{sec * 1000:.0f} ms"
    if sec < 60.0:
        return f"{sec:.2f} s"
    m = int(sec // 60)
    s = sec - 60 * m
    return f"{m} min {s:.1f} s"


def fmt_bytes(n: int) -> str:
    if n < 1024:
        return f"{n} B"
    if n < 1024 * 1024:
        return f"{n / 1024:.1f} KB"
    return f"{n / (1024 * 1024):,.1f} MB"


def run_logged(cmd: list[str], log_path: Path, env: dict[str, str] | None = None,
               cwd: Path | None = None) -> tuple[int, float, str]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        env=env,
        cwd=str(cwd) if cwd else None,
        text=True,
        capture_output=True,
    )
    dt_s = time.perf_counter() - t0
    combined = ""
    if proc.stdout:
        combined += proc.stdout
    if proc.stderr:
        if combined and not combined.endswith("\n"):
            combined += "\n"
        combined += proc.stderr
    header = (
        f"$ {' '.join(cmd)}\n"
        f"exit_code: {proc.returncode}\n"
        f"elapsed_seconds: {dt_s:.4f} ({fmt_duration(dt_s)})\n"
        f"---\n"
    )
    log_path.write_text(header + combined, encoding="utf-8")
    return proc.returncode, dt_s, combined


def ensure_nanoda_1thread_wrapper() -> Path:
    """Creates a wrapper `nanoda_bin` in WRAP_BIN that rewrites `num_threads` to 1 in the JSON
    config passed by `lake comparator`, mirroring Andrew Sutherland's 1-thread nanoda wrapper."""
    WRAP_BIN.mkdir(parents=True, exist_ok=True)
    real_nanoda = TC_BIN / "nanoda_bin"
    wrapper = WRAP_BIN / "nanoda_bin"
    script = f"""#!/usr/bin/env python3
import json, subprocess, sys, tempfile
cfg_path = sys.argv[1]
cfg = json.load(open(cfg_path, encoding="utf-8"))
cfg["num_threads"] = 1
with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as tf:
    json.dump(cfg, tf)
    tmp_name = tf.name
res = subprocess.run(["{real_nanoda}", tmp_name])
sys.exit(res.returncode)
"""
    wrapper.write_text(script, encoding="utf-8")
    wrapper.chmod(0o755)
    return WRAP_BIN


def write_env_and_hashes(catalog: dict) -> None:
    LOGS_DIR.mkdir(parents=True, exist_ok=True)
    cpu = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    ncpu = subprocess.check_output(["sysctl", "-n", "hw.ncpu"], text=True).strip()
    mem = int(subprocess.check_output(["sysctl", "-n", "hw.memsize"], text=True).strip())
    lean_v = subprocess.check_output([str(TC_BIN / "lean"), "--version"], text=True).strip()
    nanoda_v = subprocess.run([str(TC_BIN / "nanoda_bin"), "--help"], text=True, capture_output=True).stdout.splitlines()[0]
    zstd_v = subprocess.check_output(["zstd", "--version"], text=True).strip()
    exp_meta = subprocess.run([str(TC_BIN / "leanexport")], text=True, capture_output=True).stdout.strip()

    env_txt = (
        f"timestamp_utc: {dt.datetime.now(dt.timezone.utc).strftime('%Y-%m-%d %H:%M:%S UTC')}\n"
        f"host_os: {platform.platform()}\n"
        f"cpu: {cpu} ({ncpu} hardware threads)\n"
        f"memory_bytes: {mem} ({mem / (1024**3):.1f} GiB)\n"
        f"toolchain_dir: {TC}\n"
        f"lean_version: {lean_v}\n"
        f"leanexport_meta: {exp_meta}\n"
        f"nanoda_version: {nanoda_v}\n"
        f"zstd_version: {zstd_v}\n"
        f"kernels_checked:\n"
        f"  1. Lean default kernel (leanchecker --from-export)\n"
        f"  2. Lean paranoid kernel (leanchecker-paranoid --from-export)\n"
        f"  3. lean4lean (lean4lean --import, Lean-in-Lean typechecker)\n"
        f"  4. nanoda (nanoda_bin 0.4.17, Rust external typechecker)\n"
        f"  5. con-leche --verified (soundness-proved Lean external checker)\n"
        f"  6. con-ron --verified (Rust port of con-leche verified checker)\n"
        f"  7. lake comparator --paranoid (challenge vs. solution AST + permitted axioms + external kernels)\n"
    )
    (LOGS_DIR / "env.txt").write_text(env_txt, encoding="utf-8")

    # inputs.sha256: toolchain binaries + runner scripts + statements + challenges
    input_rows: list[str] = []
    for b in ["lean", "leanexport", "leanchecker", "leanchecker-paranoid", "lean4lean", "nanoda_bin", "con-leche", "con-ron", "lake"]:
        bp = TC_BIN / b
        if bp.exists():
            input_rows.append(f"{sha256_file(bp)}  toolchain/bin/{b}")
    for rel in ["generate_suite.py", "run_sutherland_checks.py", "catalog.json"]:
        p = SUITE_DIR / rel
        if p.exists():
            input_rows.append(f"{sha256_file(p)}  sutherland_verification/{rel}")
    for thm in catalog["theorems"]:
        for key in ["statement_file", "challenge_file", "bridge_file"]:
            p = SUITE_DIR / thm[key]
            input_rows.append(f"{sha256_file(p)}  sutherland_verification/{thm[key]}")
    (LOGS_DIR / "inputs.sha256").write_text("\n".join(input_rows) + "\n", encoding="utf-8")

    # src.sha256: every referenced source file + core FourColor / SimpleGraph .lean files
    src_files: set[Path] = set()
    for thm in catalog["theorems"]:
        src_files.add(REPO_ROOT / thm["source_file"])
    for folder in ["FourColor", "SimpleGraph"]:
        for p in (REPO_ROOT / folder).rglob("*.lean"):
            src_files.add(p)
    src_rows = [
        f"{sha256_file(p)}  {p.relative_to(REPO_ROOT)}"
        for p in sorted(src_files)
        if p.exists()
    ]
    (LOGS_DIR / "src.sha256").write_text("\n".join(src_rows) + "\n", encoding="utf-8")


def verify_one(thm: dict, base_mathlib_lp: str, compiled_sources: dict[str, tuple[Path, float]],
               compile_only: bool = False) -> dict:
    name = thm["name"]
    tier = thm["tier"]
    t_start_all = time.perf_counter()

    tlog_dir = LOGS_DIR / name
    tlog_dir.mkdir(parents=True, exist_ok=True)
    STMT_BUILD.mkdir(parents=True, exist_ok=True)
    CHAL_BUILD.mkdir(parents=True, exist_ok=True)
    SOL_BUILD.mkdir(parents=True, exist_ok=True)
    SRC_BUILD.mkdir(parents=True, exist_ok=True)
    EXPORTS_DIR.mkdir(parents=True, exist_ok=True)

    print(f"\n=== [{name}] ({tier}, {thm['statement_lines']} lines) ===", flush=True)

    # 1. Ensure source module .olean is built
    src_mod = thm["source_module"]
    src_file = REPO_ROOT / thm["source_file"]
    src_compile_log_chunks: list[str] = []

    if tier == "zero_import":
        src_olean = SRC_BUILD / f"{src_mod}.olean"
        if not (src_olean.exists() and src_olean.stat().st_mtime >= src_file.stat().st_mtime):
            print(f"  [compile-src] {thm['source_file']} -> {src_olean.name}", flush=True)
            env_zero = os.environ.copy()
            env_zero.pop("LEAN_PATH", None)
            rc, dt_src, out_src = run_logged(
                [str(TC_BIN / "lean"), "-R", str(src_file.parent), "-o", str(src_olean), str(src_file)],
                tlog_dir / "compile-source.log",
                env=env_zero,
            )
            if rc != 0:
                raise RuntimeError(f"Failed compiling source {src_file}:\n{out_src}")
            compiled_sources[src_mod] = (src_olean, dt_src)
        else:
            dt_src = compiled_sources.get(src_mod, (src_olean, 0.0))[1]
        stmt_lp = ""
        sol_lp = f"{STMT_BUILD}:{SRC_BUILD}:{SOL_BUILD}"
        chal_lp = f"{STMT_BUILD}:{CHAL_BUILD}"
    else:
        dt_src = 0.0
        extra_paths = [str(REPO_ROOT / p) for p in thm.get("source_extra_lean_paths", [])]
        full_src_lp = ":".join(extra_paths + [base_mathlib_lp]) if extra_paths else base_mathlib_lp
        stmt_lp = base_mathlib_lp
        chal_lp = f"{STMT_BUILD}:{CHAL_BUILD}:{base_mathlib_lp}"
        sol_lp = f"{STMT_BUILD}:{SOL_BUILD}:{full_src_lp}"

    # 2. Compile Statement, Challenge, and Bridge
    stmt_file = SUITE_DIR / thm["statement_file"]
    chal_file = SUITE_DIR / thm["challenge_file"]
    brdg_file = SUITE_DIR / thm["bridge_file"]

    stmt_olean = STMT_BUILD / f"{name}.olean"
    chal_olean = CHAL_BUILD / f"{name}Proved.olean"
    sol_olean = SOL_BUILD / f"{name}Proved.olean"

    env_stmt = os.environ.copy()
    if stmt_lp:
        env_stmt["LEAN_PATH"] = stmt_lp
    else:
        env_stmt.pop("LEAN_PATH", None)
    rc1, dt_stmt, out1 = run_logged(
        [str(TC_BIN / "lean"), "-R", str(stmt_file.parent), "-o", str(stmt_olean), str(stmt_file)],
        tlog_dir / "compile-stmt.log",
        env=env_stmt,
    )
    if rc1 != 0:
        raise RuntimeError(f"[{name}] Statement compile failed:\n{out1}")

    env_chal = os.environ.copy()
    env_chal["LEAN_PATH"] = chal_lp
    rc2, dt_chal, out2 = run_logged(
        [str(TC_BIN / "lean"), "-R", str(chal_file.parent), "-o", str(chal_olean), str(chal_file)],
        tlog_dir / "compile-chal.log",
        env=env_chal,
    )
    if rc2 != 0:
        raise RuntimeError(f"[{name}] Challenge compile failed:\n{out2}")

    env_sol = os.environ.copy()
    env_sol["LEAN_PATH"] = sol_lp
    rc3, dt_brdg, out3 = run_logged(
        [str(TC_BIN / "lean"), "-R", str(brdg_file.parent), "-o", str(sol_olean), str(brdg_file)],
        tlog_dir / "compile-bridge.log",
        env=env_sol,
    )
    if rc3 != 0:
        raise RuntimeError(f"[{name}] Bridge compile failed:\n{out3}")

    dt_compile_total = dt_stmt + dt_chal + dt_brdg
    (tlog_dir / "compile.log").write_text(
        f"=== Statement ({fmt_duration(dt_stmt)}) ===\n" + (tlog_dir / "compile-stmt.log").read_text(encoding="utf-8") +
        f"\n=== Challenge ({fmt_duration(dt_chal)}) ===\n" + (tlog_dir / "compile-chal.log").read_text(encoding="utf-8") +
        f"\n=== Bridge ({fmt_duration(dt_brdg)}) ===\n" + (tlog_dir / "compile-bridge.log").read_text(encoding="utf-8"),
        encoding="utf-8",
    )
    for tmp_l in ["compile-stmt.log", "compile-chal.log", "compile-bridge.log"]:
        (tlog_dir / tmp_l).unlink(missing_ok=True)
    print(f"  [compile] PASS ({fmt_duration(dt_compile_total)})", flush=True)

    # 3. #print axioms check
    ax_code = f"import {name}Proved\n#print axioms {name}Proved.theoremProved\n"
    t0_ax = time.perf_counter()
    ax_proc = subprocess.run(
        [str(TC_BIN / "lean"), "--stdin"],
        input=ax_code,
        env=env_sol,
        text=True,
        capture_output=True,
    )
    dt_ax = time.perf_counter() - t0_ax
    ax_out = (ax_proc.stdout or "") + (ax_proc.stderr or "")
    (tlog_dir / "axioms.log").write_text(
        f"$ lean --stdin (#print axioms {name}Proved.theoremProved)\n"
        f"exit_code: {ax_proc.returncode}\n"
        f"elapsed_seconds: {dt_ax:.4f}\n---\n{ax_out}",
        encoding="utf-8",
    )
    if ax_proc.returncode != 0 or "sorryAx" in ax_out:
        raise RuntimeError(f"[{name}] #print axioms failed:\n{ax_out}")
    if "does not depend on any axioms" in ax_out:
        axioms_used: list[str] = []
    else:
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ax_out, re.S)
        if not m:
            raise RuntimeError(f"[{name}] Unrecognized #print axioms output:\n{ax_out}")
        axioms_used = [a.strip() for a in m.group(1).replace("\n", " ").split(",") if a.strip()]
    illegal = set(axioms_used) - STD_AXIOMS
    if illegal:
        raise RuntimeError(f"[{name}] Illegal axioms detected: {illegal}")
    print(f"  [axioms]  PASS ({axioms_used if axioms_used else '0 axioms []'})", flush=True)
    if compile_only:
        return {
            "name": name,
            "project": thm["project"],
            "tier": tier,
            "axioms": axioms_used,
            "all_passed": True,
            "total_seconds": round(time.perf_counter() - t_start_all, 4),
        }

    # 4. Export Challenge and Solution via leanexport + zstd + sha256
    chal_ndjson = EXPORTS_DIR / f"{name}Proved.challenge.ndjson"
    sol_ndjson = EXPORTS_DIR / f"{name}Proved.solution.ndjson"
    chal_zst = EXPORTS_DIR / f"{name}Proved.challenge.ndjson.zst"
    sol_zst = EXPORTS_DIR / f"{name}Proved.solution.ndjson.zst"

    export_args = [f"{name}Proved", "--", f"{name}Proved.theoremProved"] + COMPARATOR_PINS

    t0_ec = time.perf_counter()
    with chal_ndjson.open("w", encoding="utf-8") as fout:
        ec_proc = subprocess.run([str(TC_BIN / "leanexport")] + export_args, env=env_chal, stdout=fout, stderr=subprocess.PIPE, text=True)
    dt_exp_chal = time.perf_counter() - t0_ec
    if ec_proc.returncode != 0:
        raise RuntimeError(f"[{name}] Challenge export failed:\n{ec_proc.stderr}")

    t0_es = time.perf_counter()
    with sol_ndjson.open("w", encoding="utf-8") as fout:
        es_proc = subprocess.run([str(TC_BIN / "leanexport")] + export_args, env=env_sol, stdout=fout, stderr=subprocess.PIPE, text=True)
    dt_exp_sol = time.perf_counter() - t0_es
    if es_proc.returncode != 0:
        raise RuntimeError(f"[{name}] Solution export failed:\n{es_proc.stderr}")

    chal_raw_bytes = chal_ndjson.stat().st_size
    sol_raw_bytes = sol_ndjson.stat().st_size
    chal_raw_sha = sha256_file(chal_ndjson)
    sol_raw_sha = sha256_file(sol_ndjson)

    subprocess.run(["zstd", "-3", "-f", "-q", str(chal_ndjson), "-o", str(chal_zst)], check=True)
    subprocess.run(["zstd", "-3", "-f", "-q", str(sol_ndjson), "-o", str(sol_zst)], check=True)
    chal_zst_bytes = chal_zst.stat().st_size
    sol_zst_bytes = sol_zst.stat().st_size
    chal_zst_sha = sha256_file(chal_zst)
    sol_zst_sha = sha256_file(sol_zst)

    print(
        f"  [export]  PASS (chal: {fmt_bytes(chal_raw_bytes)} -> {fmt_bytes(chal_zst_bytes)} zst; "
        f"sol: {fmt_bytes(sol_raw_bytes)} -> {fmt_bytes(sol_zst_bytes)} zst, {fmt_duration(dt_exp_sol)})",
        flush=True,
    )

    checks: dict[str, dict] = {}
    n_jobs = "8"

    # 5a. Lean default kernel (leanchecker --from-export)
    rc, dt_s, out = run_logged(
        [str(TC_BIN / "leanchecker"), "--from-export", str(sol_ndjson)],
        tlog_dir / "lean-default.log",
    )
    if rc != 0:
        raise RuntimeError(f"[{name}] leanchecker failed:\n{out}")
    checks["lean_default"] = {"status": "pass", "exit_code": rc, "seconds": round(dt_s, 4), "log": f"logs/{name}/lean-default.log"}
    print(f"  [1/7 lean-default]  PASS ({fmt_duration(dt_s)})", flush=True)

    # 5b. Lean paranoid kernel (leanchecker-paranoid --from-export)
    rc, dt_s, out = run_logged(
        [str(TC_BIN / "leanchecker-paranoid"), "--from-export", str(sol_ndjson)],
        tlog_dir / "lean-paranoid.log",
    )
    if rc != 0:
        raise RuntimeError(f"[{name}] leanchecker-paranoid failed:\n{out}")
    checks["lean_paranoid"] = {"status": "pass", "exit_code": rc, "seconds": round(dt_s, 4), "log": f"logs/{name}/lean-paranoid.log"}
    print(f"  [2/7 lean-paranoid] PASS ({fmt_duration(dt_s)})", flush=True)

    # 5c. lean4lean (lean4lean --import)
    rc, dt_s, out = run_logged(
        [str(TC_BIN / "lean4lean"), "--import", str(sol_ndjson)],
        tlog_dir / "lean4lean.log",
    )
    if rc != 0:
        raise RuntimeError(f"[{name}] lean4lean failed:\n{out}")
    m_decl = re.search(r"checked\s+(\d+)\s+declarations", out)
    decls_l4l = int(m_decl.group(1)) if m_decl else None
    checks["lean4lean"] = {
        "status": "pass", "exit_code": rc, "seconds": round(dt_s, 4),
        "declarations": decls_l4l, "log": f"logs/{name}/lean4lean.log",
    }
    print(f"  [3/7 lean4lean]     PASS ({fmt_duration(dt_s)}, {decls_l4l} decls)", flush=True)

    # 5d. nanoda_bin (1 thread on main unlimited stack)
    nanoda_cfg = BUILD_DIR / f"{name}_nanoda.json"
    nanoda_cfg.write_text(json.dumps({
        "export_file_path": str(sol_ndjson),
        "use_stdin": False,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": False,
        "nat_extension": True,
        "string_extension": True,
        "num_threads": 1,
        "print_success_message": True,
    }, indent=2), encoding="utf-8")
    rc, dt_s, out = run_logged(
        [str(TC_BIN / "nanoda_bin"), str(nanoda_cfg)],
        tlog_dir / "nanoda.log",
    )
    nanoda_cfg.unlink(missing_ok=True)
    if rc != 0:
        raise RuntimeError(f"[{name}] nanoda_bin failed:\n{out}")
    m_nd = re.search(r"Checked\s+(\d+)\s+declarations", out)
    decls_nd = int(m_nd.group(1)) if m_nd else None
    checks["nanoda"] = {
        "status": "pass", "exit_code": rc, "seconds": round(dt_s, 4),
        "threads": 1, "declarations": decls_nd, "log": f"logs/{name}/nanoda.log",
    }
    print(f"  [4/7 nanoda (1t)]   PASS ({fmt_duration(dt_s)}, {decls_nd} decls)", flush=True)

    # 5e. con-leche --verified
    rc, dt_s, out = run_logged(
        [str(TC_BIN / "con-leche"), "--verified", f"--jobs={n_jobs}", str(sol_ndjson)],
        tlog_dir / "con-leche.log",
    )
    if rc != 0:
        raise RuntimeError(f"[{name}] con-leche failed:\n{out}")
    m_cl = re.search(r"accepted\s+(\d+)\s+declarations", out)
    decls_cl = int(m_cl.group(1)) if m_cl else None
    checks["con_leche"] = {
        "status": "pass", "exit_code": rc, "seconds": round(dt_s, 4),
        "declarations": decls_cl, "log": f"logs/{name}/con-leche.log",
    }
    print(f"  [5/7 con-leche]     PASS ({fmt_duration(dt_s)}, {decls_cl} decls)", flush=True)

    # 5f. con-ron --verified
    rc, dt_s, out = run_logged(
        [str(TC_BIN / "con-ron"), "--verified", f"--jobs={n_jobs}", str(sol_ndjson)],
        tlog_dir / "con-ron.log",
    )
    if rc != 0:
        raise RuntimeError(f"[{name}] con-ron failed:\n{out}")
    m_cr = re.search(r"accepted\s+(\d+)\s+declarations", out)
    decls_cr = int(m_cr.group(1)) if m_cr else None
    checks["con_ron"] = {
        "status": "pass", "exit_code": rc, "seconds": round(dt_s, 4),
        "declarations": decls_cr, "log": f"logs/{name}/con-ron.log",
    }
    print(f"  [6/7 con-ron]       PASS ({fmt_duration(dt_s)}, {decls_cr} decls)", flush=True)

    # 5g. lake comparator --paranoid (with 1-thread nanoda wrapper in PATH so worker stacks never overflow)
    wrap_dir = WRAP_BIN
    comp_cfg = BUILD_DIR / f"{name}_comparator.json"
    comp_cfg.write_text(json.dumps({
        "challenge_module": f"{name}Proved",
        "solution_module": f"{name}Proved",
        "theorem_names": [f"{name}Proved.theoremProved"],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }, indent=2), encoding="utf-8")

    env_comp = os.environ.copy()
    env_comp["PATH"] = f"{wrap_dir}:{TC_BIN}:" + env_comp.get("PATH", "")
    rc, dt_s, out = run_logged(
        [
            str(TC_BIN / "lake"), "comparator",
            f"--config={comp_cfg}",
            f"--challenge-from-export={chal_ndjson}",
            f"--solution-from-export={sol_ndjson}",
            "--paranoid",
            "--inadvisably-no-sandbox",
        ],
        tlog_dir / "judge.log",
        env=env_comp,
        cwd=tlog_dir,
    )
    comp_cfg.unlink(missing_ok=True)
    if rc != 0 or "Your solution is okay!" not in out:
        raise RuntimeError(f"[{name}] lake comparator --paranoid failed:\n{out}")
    checks["lake_comparator"] = {
        "status": "pass", "exit_code": rc, "seconds": round(dt_s, 4),
        "verdict": "Your solution is okay!", "log": f"logs/{name}/judge.log",
    }
    print(f"  [7/7 comparator]    PASS ({fmt_duration(dt_s)}) — 'Your solution is okay!'", flush=True)

    # Remove raw uncompressed .ndjson files (keeping .ndjson.zst in git-ignored exports/)
    chal_ndjson.unlink(missing_ok=True)
    sol_ndjson.unlink(missing_ok=True)

    dt_total = time.perf_counter() - t_start_all
    return {
        "name": name,
        "project": thm["project"],
        "tier": tier,
        "statement_lines": thm["statement_lines"],
        "source_file": thm["source_file"],
        "source_module": thm["source_module"],
        "source_theorem": thm["source_theorem"],
        "axioms": axioms_used,
        "axioms_log": f"logs/{name}/axioms.log",
        "compile_seconds": round(dt_compile_total, 4),
        "source_compile_seconds": round(dt_src, 4),
        "compile_log": f"logs/{name}/compile.log",
        "exports": {
            "challenge_file": f"exports/{name}Proved.challenge.ndjson.zst",
            "challenge_raw_bytes": chal_raw_bytes,
            "challenge_zst_bytes": chal_zst_bytes,
            "challenge_raw_sha256": chal_raw_sha,
            "challenge_zst_sha256": chal_zst_sha,
            "challenge_export_seconds": round(dt_exp_chal, 4),
            "solution_file": f"exports/{name}Proved.solution.ndjson.zst",
            "solution_raw_bytes": sol_raw_bytes,
            "solution_zst_bytes": sol_zst_bytes,
            "solution_raw_sha256": sol_raw_sha,
            "solution_zst_sha256": sol_zst_sha,
            "solution_export_seconds": round(dt_exp_sol, 4),
        },
        "checks": checks,
        "all_passed": True,
        "total_seconds": round(dt_total, 4),
        "checked_at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC"),
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--tier", choices=["zero_import", "mathlib", "all"], default="all")
    ap.add_argument("--only", nargs="*", help="Optional subset of theorem names to run")
    ap.add_argument("--compile-only", action="store_true", help="Compile statements, challenges, bridges, and check #print axioms only")
    ap.add_argument("--skip-completed", action="store_true", help="Skip theorems already recorded with all_passed=True in results.json")
    ap.add_argument("--workers", type=int, default=1, help="Number of concurrent theorem verification workers")
    args = ap.parse_args()

    catalog = json.loads((SUITE_DIR / "catalog.json").read_text(encoding="utf-8"))
    write_env_and_hashes(catalog)
    ensure_nanoda_1thread_wrapper()
    base_mathlib_lp = bi.ensure_dirs_and_mathlib()

    results_path = SUITE_DIR / "results.json"
    if results_path.exists():
        existing = json.loads(results_path.read_text(encoding="utf-8"))
        by_name: dict[str, dict] = {r["name"]: r for r in existing.get("results", [])}
    else:
        by_name = {}

    targets = []
    for thm in catalog["theorems"]:
        if args.tier != "all" and thm["tier"] != args.tier:
            continue
        if args.only and thm["name"] not in set(args.only):
            continue
        if args.skip_completed and thm["name"] in by_name and by_name[thm["name"]].get("all_passed"):
            continue
        targets.append(thm)

    print(f"Running Sutherland 7-check multi-kernel suite on {len(targets)} theorem(s) (workers={args.workers})...", flush=True)
    compiled_sources: dict[str, tuple[Path, float]] = {}
    timeline_lines: list[str] = []
    if (LOGS_DIR / "timeline.txt").exists():
        timeline_lines = (LOGS_DIR / "timeline.txt").read_text(encoding="utf-8").splitlines()

    save_lock = threading.Lock()
    done_counter = [0]

    def run_and_record(thm: dict) -> None:
        ts0 = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
        res = verify_one(thm, base_mathlib_lp, compiled_sources, compile_only=args.compile_only)
        if args.compile_only:
            return
        with save_lock:
            done_counter[0] += 1
            idx = done_counter[0]
            by_name[thm["name"]] = res
            ts1 = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
            timeline_lines.append(
                f"[{ts0} -> {ts1}] ({idx}/{len(targets)}) {thm['name']}: PASS in {fmt_duration(res['total_seconds'])} "
                f"(sol={fmt_bytes(res['exports']['solution_raw_bytes'])}, decls={res['checks']['con_leche']['declarations']})"
            )
            (LOGS_DIR / "timeline.txt").write_text("\n".join(timeline_lines) + "\n", encoding="utf-8")

            ordered = [by_name[t["name"]] for t in catalog["theorems"] if t["name"] in by_name]
            summary_obj = {
                "updated_utc": ts1,
                "toolchain": str(TC.name),
                "total_catalog_theorems": len(catalog["theorems"]),
                "completed_theorems": len(ordered),
                "all_completed_passed": all(r["all_passed"] for r in ordered),
                "total_checks_passed": sum(len(r["checks"]) + 2 for r in ordered),
                "results": ordered,
            }
            results_path.write_text(json.dumps(summary_obj, indent=2) + "\n", encoding="utf-8")

    if args.workers <= 1:
        for thm in targets:
            run_and_record(thm)
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
            futs = [pool.submit(run_and_record, thm) for thm in targets]
            for fut in concurrent.futures.as_completed(futs):
                fut.result()

    print(f"\n[DONE] Completed {len(targets)} theorem(s); {len(by_name)}/{len(catalog['theorems'])} recorded in results.json.")


if __name__ == "__main__":
    main()
