#!/usr/bin/env python3
"""
Vulcan SLURM Worker for Multi-Kernel Lean 4 Verification (v4.35.0-rc3)
======================================================================
Runs a single (theorem, kernel_check) pair on a Vulcan compute node against
cone-pruned `lean4export` NDJSON exports decompressed into fast node-local
`$SLURM_TMPDIR` storage, producing logs identical in format to
`run_sutherland_checks.py` plus a `.meta.json` summary.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import platform
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def fmt_duration(sec: float) -> str:
    if sec < 1.0:
        return f"{sec * 1000:.0f} ms"
    if sec < 60.0:
        return f"{sec:.2f} s"
    m = int(sec // 60)
    s = sec - 60 * m
    return f"{m} min {s:.1f} s"


def cpu_model() -> str:
    try:
        for line in Path("/proc/cpuinfo").read_text(encoding="utf-8", errors="replace").splitlines():
            if line.lower().startswith("model name"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or "x86_64"


def run_logged(
    cmd: list[str],
    log_path: Path,
    env: dict[str, str] | None = None,
    cwd: Path | None = None,
) -> tuple[int, float, str]:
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
        f"host: {socket.gethostname()} ({cpu_model()})\n"
        f"timestamp_utc: {dt.datetime.now(dt.timezone.utc).strftime('%Y-%m-%d %H:%M:%S UTC')}\n"
        f"exit_code: {proc.returncode}\n"
        f"elapsed_seconds: {dt_s:.4f} ({fmt_duration(dt_s)})\n"
        f"---\n"
    )
    log_path.parent.mkdir(parents=True, exist_ok=True)
    log_path.write_text(header + combined, encoding="utf-8")
    return proc.returncode, dt_s, combined


def make_comparator_wrappers(wrap_dir: Path, tc_bin: Path, mt_jobs: int = 4) -> Path:
    wrap_dir.mkdir(parents=True, exist_ok=True)

    # 1. nanoda_bin wrapper: force num_threads = 1 on main unlimited stack (Sutherland pattern)
    real_nanoda = tc_bin / "nanoda_bin"
    nanoda_wrap = wrap_dir / "nanoda_bin"
    nanoda_wrap.write_text(f"""#!/usr/bin/env python3
import json, subprocess, sys, tempfile
cfg_path = sys.argv[1]
cfg = json.load(open(cfg_path, encoding="utf-8"))
cfg["num_threads"] = 1
with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as tf:
    json.dump(cfg, tf)
    tmp_name = tf.name
res = subprocess.run(["{real_nanoda}", tmp_name])
sys.exit(res.returncode)
""", encoding="utf-8")
    nanoda_wrap.chmod(0o755)

    # 2. con-leche & con-ron wrappers: cap worker count to mt_jobs so 64-core nodes never OOM
    for tool in ("con-leche", "con-ron"):
        real_tool = tc_bin / tool
        twrap = wrap_dir / tool
        twrap.write_text(f"""#!/usr/bin/env python3
import subprocess, sys
args = [a for a in sys.argv[1:] if not a.startswith("--jobs")]
res = subprocess.run(["{real_tool}", "--jobs={mt_jobs}"] + args)
sys.exit(res.returncode)
""", encoding="utf-8")
        twrap.chmod(0o755)

    return wrap_dir


def decompress_zst(src_zst: Path, dst_raw: Path) -> None:
    if dst_raw.exists() and dst_raw.stat().st_size > 0:
        return
    t0 = time.perf_counter()
    subprocess.run(["zstd", "-d", "-f", "-q", str(src_zst), "-o", str(dst_raw)], check=True)
    print(f"[decompress] {src_zst.name} -> {dst_raw} ({dst_raw.stat().st_size / (1024**2):.1f} MB in {time.perf_counter() - t0:.2f} s)", flush=True)


def run_check(base_dir: Path, tc_bin: Path, theorem: str, check: str, jobs: int) -> int:
    exports_dir = base_dir / "exports"
    logs_dir = base_dir / "logs" / theorem
    logs_dir.mkdir(parents=True, exist_ok=True)

    slurm_tmp = os.environ.get("SLURM_TMPDIR")
    if slurm_tmp and Path(slurm_tmp).is_dir():
        work_dir = Path(slurm_tmp) / f"suth_{theorem}_{check}_{os.getpid()}"
    else:
        work_dir = Path(tempfile.mkdtemp(prefix=f"suth_{theorem}_{check}_"))
    work_dir.mkdir(parents=True, exist_ok=True)

    try:
        sol_zst = exports_dir / f"{theorem}Proved.solution.ndjson.zst"
        chal_zst = exports_dir / f"{theorem}Proved.challenge.ndjson.zst"
        sol_raw = work_dir / f"{theorem}Proved.solution.ndjson"
        chal_raw = work_dir / f"{theorem}Proved.challenge.ndjson"

        decompress_zst(sol_zst, sol_raw)
        if check in ("lake_comparator", "lake_comparator_paranoid"):
            decompress_zst(chal_zst, chal_raw)

        meta: dict = {
            "theorem": theorem,
            "check": check,
            "host": socket.gethostname(),
            "cpu": cpu_model(),
            "slurm_job_id": os.environ.get("SLURM_JOB_ID"),
            "slurm_array_task_id": os.environ.get("SLURM_ARRAY_TASK_ID"),
            "timestamp_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC"),
        }

        print(f"[start] theorem={theorem} check={check} jobs={jobs} host={socket.gethostname()}", flush=True)

        if check == "lean_default":
            log_file = logs_dir / "lean-default.log"
            rc, dt_s, out = run_logged([str(tc_bin / "leanchecker"), "--from-export", str(sol_raw)], log_file)
            meta.update({"exit_code": rc, "seconds": round(dt_s, 4), "log": f"logs/{theorem}/lean-default.log"})

        elif check == "lean_paranoid":
            log_file = logs_dir / "lean-paranoid.log"
            rc, dt_s, out = run_logged([str(tc_bin / "leanchecker-paranoid"), "--from-export", str(sol_raw)], log_file)
            meta.update({"exit_code": rc, "seconds": round(dt_s, 4), "log": f"logs/{theorem}/lean-paranoid.log"})

        elif check == "lean4lean":
            log_file = logs_dir / "lean4lean.log"
            rc, dt_s, out = run_logged([str(tc_bin / "lean4lean"), "--import", str(sol_raw)], log_file)
            m = re.search(r"checked\s+(\d+)\s+declarations", out)
            meta.update({
                "exit_code": rc,
                "seconds": round(dt_s, 4),
                "declarations": int(m.group(1)) if m else None,
                "log": f"logs/{theorem}/lean4lean.log",
            })

        elif check == "nanoda":
            log_file = logs_dir / "nanoda.log"
            cfg = work_dir / f"{theorem}_nanoda.json"
            cfg.write_text(json.dumps({
                "export_file_path": str(sol_raw),
                "use_stdin": False,
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "unpermitted_axiom_hard_error": False,
                "nat_extension": True,
                "string_extension": True,
                "num_threads": 1,
                "print_success_message": True,
            }, indent=2), encoding="utf-8")
            rc, dt_s, out = run_logged([str(tc_bin / "nanoda_bin"), str(cfg)], log_file)
            m = re.search(r"Checked\s+(\d+)\s+declarations", out)
            meta.update({
                "exit_code": rc,
                "seconds": round(dt_s, 4),
                "threads": 1,
                "declarations": int(m.group(1)) if m else None,
                "log": f"logs/{theorem}/nanoda.log",
            })

        elif check == "con_leche":
            log_file = logs_dir / "con-leche.log"
            rc, dt_s, out = run_logged(
                [str(tc_bin / "con-leche"), "--verified", f"--jobs={jobs}", str(sol_raw)],
                log_file,
            )
            if rc != 0 and jobs > 1:
                print(f"[retry] con-leche --jobs={jobs} exited {rc}; retrying on main stack (--jobs=1)", flush=True)
                shutil.copy2(log_file, logs_dir / f"con-leche-jobs{jobs}-failed.log")
                rc, dt_s, out = run_logged(
                    [str(tc_bin / "con-leche"), "--verified", "--jobs=1", str(sol_raw)],
                    log_file,
                )
            m = re.search(r"accepted\s+(\d+)\s+declarations", out)
            meta.update({
                "exit_code": rc,
                "seconds": round(dt_s, 4),
                "declarations": int(m.group(1)) if m else None,
                "log": f"logs/{theorem}/con-leche.log",
            })

        elif check == "con_ron":
            log_file = logs_dir / "con-ron.log"
            rc, dt_s, out = run_logged(
                [str(tc_bin / "con-ron"), "--verified", f"--jobs={jobs}", "--progress=2000", str(sol_raw)],
                log_file,
            )
            if rc != 0 and jobs > 1:
                print(f"[retry] con-ron --verified --jobs={jobs} exited {rc}; retrying on main unlimited stack (--jobs=1)", flush=True)
                shutil.copy2(log_file, logs_dir / f"con-ron-jobs{jobs}-failed.log")
                rc, dt_s, out = run_logged(
                    [str(tc_bin / "con-ron"), "--verified", "--jobs=1", "--progress=2000", str(sol_raw)],
                    log_file,
                )
            m = re.search(r"accepted\s+(\d+)\s+declarations", out)
            meta.update({
                "exit_code": rc,
                "seconds": round(dt_s, 4),
                "declarations": int(m.group(1)) if m else None,
                "log": f"logs/{theorem}/con-ron.log",
            })

        elif check in ("lake_comparator", "lake_comparator_paranoid"):
            is_paranoid = check == "lake_comparator_paranoid"
            log_name = "judge.log" if is_paranoid else "judge-default.log"
            log_file = logs_dir / log_name
            cfg = work_dir / f"{theorem}_comparator.json"
            cfg.write_text(json.dumps({
                "challenge_module": f"{theorem}Proved",
                "solution_module": f"{theorem}Proved",
                "theorem_names": [f"{theorem}Proved.theoremProved"],
                "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
            }, indent=2), encoding="utf-8")
            env_comp = os.environ.copy()
            wrap_dir = make_comparator_wrappers(work_dir / "wrap_bin", tc_bin, mt_jobs=max(1, jobs))
            env_comp["PATH"] = f"{wrap_dir}:{tc_bin}:" + env_comp.get("PATH", "")
            cmd = [
                str(tc_bin / "lake"), "comparator",
                f"--config={cfg}",
                f"--challenge-from-export={chal_raw}",
                f"--solution-from-export={sol_raw}",
                "--inadvisably-no-sandbox",
            ]
            if is_paranoid:
                cmd.insert(-1, "--paranoid")
            rc, dt_s, out = run_logged(cmd, log_file, env=env_comp, cwd=work_dir)
            ok = rc == 0 and ("Your solution is okay!" in out)
            if not ok and rc == 0:
                rc = 1
            meta.update({
                "exit_code": rc,
                "seconds": round(dt_s, 4),
                "verdict": "Your solution is okay!" if ok else "FAILED",
                "log": f"logs/{theorem}/{log_name}",
            })
        else:
            raise ValueError(f"Unknown check: {check}")

        meta["status"] = "pass" if meta["exit_code"] == 0 else "fail"
        (logs_dir / f"{check}.meta.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
        print(f"[done] theorem={theorem} check={check} status={meta['status']} rc={meta['exit_code']} time={fmt_duration(meta['seconds'])}", flush=True)
        return int(meta["exit_code"])
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--base-dir", default="/scratch/kylemath/sutherland_verify")
    p.add_argument("--tc-bin", default="/scratch/kylemath/sutherland_verify/lean-4.35.0-rc3-linux/bin")
    p.add_argument("--tasks-json", default="")
    p.add_argument("--task-id", type=int, default=-1)
    p.add_argument("--theorem", default="")
    p.add_argument("--check", default="")
    p.add_argument("--jobs", type=int, default=8)
    args = p.parse_args()

    if args.tasks_json and args.task_id >= 0:
        tasks = json.loads(Path(args.tasks_json).read_text(encoding="utf-8"))
        t = tasks[args.task_id]
        theorem = t["theorem"]
        check = t["check"]
        jobs = int(t.get("jobs", args.jobs))
    else:
        theorem = args.theorem
        check = args.check
        jobs = args.jobs

    rc = run_check(Path(args.base_dir), Path(args.tc_bin), theorem, check, jobs)
    sys.exit(rc)


if __name__ == "__main__":
    main()
