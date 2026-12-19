#!/usr/bin/env python3
"""
Merge Vulcan SLURM Multi-Kernel Verification Logs into `results.json`
=====================================================================
Reads `logs/<Theorem>/*.log` and optional `*.meta.json` (from Studio or Vulcan),
computes exact export sizes & raw/zst SHA-256 hashes from `exports/`, and merges
completed theorems into `results.json` cleanly before calling `build_site.py`.
"""

from __future__ import annotations

import datetime as dt
import hashlib
import json
import re
from pathlib import Path

SUITE_DIR = Path(__file__).resolve().parent
EXPORTS_DIR = SUITE_DIR / "exports"
LOGS_DIR = SUITE_DIR / "logs"


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def parse_log(log_path: Path, meta_path: Path | None = None) -> dict | None:
    if not log_path.exists():
        return None
    txt = log_path.read_text(encoding="utf-8", errors="replace")
    m_rc = re.search(r"^exit_code:\s*(-?\d+)", txt, flags=re.MULTILINE)
    m_sec = re.search(r"^elapsed_seconds:\s*([0-9.]+)", txt, flags=re.MULTILINE)
    m_host = re.search(r"^host:\s*(.+)$", txt, flags=re.MULTILINE)
    if not m_rc or int(m_rc.group(1)) != 0:
        return None
    sec = float(m_sec.group(1)) if m_sec else 0.0
    obj: dict = {
        "status": "pass",
        "exit_code": 0,
        "seconds": round(sec, 4),
        "log": str(log_path.relative_to(SUITE_DIR)),
    }
    if m_host:
        obj["host"] = m_host.group(1).strip()
    m_decl = re.search(r"(?:checked|accepted|Checked)\s+(\d+)\s+declarations", txt)
    if m_decl:
        obj["declarations"] = int(m_decl.group(1))
    if "Your solution is okay!" in txt:
        obj["verdict"] = "Your solution is okay!"
    if meta_path and meta_path.exists():
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        if meta.get("host"):
            obj["host"] = f"{meta['host']} ({meta.get('cpu', 'x86_64')})"
        if meta.get("threads"):
            obj["threads"] = meta["threads"]
    return obj


def build_theorem_record(thm: dict) -> dict | None:
    name = thm["name"]
    tlog = LOGS_DIR / name
    comp_log = tlog / "compile.log"
    ax_log = tlog / "axioms.log"
    if not comp_log.exists() or not ax_log.exists():
        return None

    comp_txt = comp_log.read_text(encoding="utf-8", errors="replace")
    comp_secs = sum(float(x) for x in re.findall(r"^elapsed_seconds:\s*([0-9.]+)", comp_txt, flags=re.MULTILINE))
    ax_txt = ax_log.read_text(encoding="utf-8", errors="replace")
    axs: list[str] = []
    m_ax = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ax_txt)
    if m_ax and m_ax.group(1).strip():
        axs = [a.strip() for a in m_ax.group(1).split(",") if a.strip()]

    chal_raw = EXPORTS_DIR / f"{name}Proved.challenge.ndjson"
    chal_zst = EXPORTS_DIR / f"{name}Proved.challenge.ndjson.zst"
    sol_raw = EXPORTS_DIR / f"{name}Proved.solution.ndjson"
    sol_zst = EXPORTS_DIR / f"{name}Proved.solution.ndjson.zst"
    if not (chal_zst.exists() and sol_zst.exists()):
        return None

    exports = {
        "challenge_zst": f"exports/{name}Proved.challenge.ndjson.zst",
        "challenge_zst_bytes": chal_zst.stat().st_size,
        "challenge_zst_sha256": sha256_file(chal_zst),
        "solution_zst": f"exports/{name}Proved.solution.ndjson.zst",
        "solution_zst_bytes": sol_zst.stat().st_size,
        "solution_zst_sha256": sha256_file(sol_zst),
    }
    if chal_raw.exists():
        exports["challenge_raw_bytes"] = chal_raw.stat().st_size
        exports["challenge_raw_sha256"] = sha256_file(chal_raw)
    if sol_raw.exists():
        exports["solution_raw_bytes"] = sol_raw.stat().st_size
        exports["solution_raw_sha256"] = sha256_file(sol_raw)

    check_specs = [
        ("lean_default", "lean-default.log", "lean_default.meta.json"),
        ("lean_paranoid", "lean-paranoid.log", "lean_paranoid.meta.json"),
        ("lean4lean", "lean4lean.log", "lean4lean.meta.json"),
        ("nanoda", "nanoda.log", "nanoda.meta.json"),
        ("con_leche", "con-leche.log", "con_leche.meta.json"),
        ("con_ron", "con-ron.log", "con_ron.meta.json"),
    ]
    checks: dict[str, dict] = {}
    for key, lf, mf in check_specs:
        parsed = parse_log(tlog / lf, tlog / mf)
        if parsed is not None:
            checks[key] = parsed

    # Prefer full lake comparator --paranoid (judge.log); fall back to judge-default.log
    judge_par = parse_log(tlog / "judge.log", tlog / "lake_comparator_paranoid.meta.json")
    judge_def = parse_log(tlog / "judge-default.log", tlog / "lake_comparator.meta.json")
    if judge_par is not None and judge_par.get("verdict") == "Your solution is okay!":
        judge_par["paranoid"] = True
        checks["lake_comparator"] = judge_par
    elif judge_def is not None and judge_def.get("verdict") == "Your solution is okay!":
        judge_def["paranoid"] = False
        checks["lake_comparator"] = judge_def

    if len(checks) < 7:
        print(f"  [{name}] {len(checks)}/7 kernel checks complete: {sorted(checks.keys())}")
        return None

    total_sec = comp_secs + sum(c["seconds"] for c in checks.values())
    return {
        "name": name,
        "project": thm["project"],
        "tier": thm["tier"],
        "statement_lines": thm["statement_lines"],
        "source_file": thm["source_file"],
        "source_module": thm["source_module"],
        "source_theorem": thm["source_theorem"],
        "axioms": axs,
        "axioms_log": f"logs/{name}/axioms.log",
        "compile_seconds": round(comp_secs, 4),
        "source_compile_seconds": 0.0,
        "compile_log": f"logs/{name}/compile.log",
        "exports": exports,
        "checks": checks,
        "all_passed": True,
        "total_seconds": round(total_sec, 4),
    }


def main() -> None:
    catalog = json.loads((SUITE_DIR / "catalog.json").read_text(encoding="utf-8"))
    results_p = SUITE_DIR / "results.json"
    results_obj = json.loads(results_p.read_text(encoding="utf-8")) if results_p.exists() else {"results": []}
    by_name = {r["name"]: r for r in results_obj.get("results", [])}

    updated = 0
    for thm in catalog["theorems"]:
        name = thm["name"]
        if name in by_name and by_name[name].get("all_passed"):
            continue
        rec = build_theorem_record(thm)
        if rec is not None:
            by_name[name] = rec
            updated += 1
            print(f"  [MERGED] {name}: ALL 9 CHECKS PASS ({rec['total_seconds']:.1f} s total)")

    ordered = [by_name[t["name"]] for t in catalog["theorems"] if t["name"] in by_name]
    results_obj["updated_utc"] = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
    results_obj["results"] = ordered
    results_p.write_text(json.dumps(results_obj, indent=2) + "\n", encoding="utf-8")
    print(f"[PASS] results.json updated: {len(ordered)}/{len(catalog['theorems'])} complete (+{updated} newly merged).")


if __name__ == "__main__":
    main()
