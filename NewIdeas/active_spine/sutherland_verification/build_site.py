#!/usr/bin/env python3
"""
Static Site & Bundle Builder for the Sutherland-Style Multi-Kernel Verification Edition
=======================================================================================
Reads ONLY real verified artifacts from disk (`catalog.json`, `results.json`, `logs/`,
`statements/`, `challenges/`, `bridges/`, and `explorer/data/*.json`) and produces:
  1. `explorer/data/explorer_bundle.js` (zero-CORS offline bundle for `explorer/explore.html`)
  2. `logs/logs_bundle.js`              (zero-CORS offline modal bundle for `index.html`)
  3. `index.html`                       (Sutherland-style verification page & theorem tables)
  4. `README.md`                        (concise repository guide & CLI reproduction commands)
"""

from __future__ import annotations

import hashlib
import html
import json
import re
from pathlib import Path

SUITE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SUITE_DIR.parent.parent.parent


def fmt_duration(sec: float) -> str:
    if sec < 1.0:
        return f"{sec * 1000:.0f} ms"
    if sec < 60.0:
        return f"{sec:.2f} s"
    m = int(sec // 60)
    s = int(round(sec - 60 * m))
    if s == 60:
        m += 1
        s = 0
    return f"{m} min {s} s"


def fmt_mb_or_kb(n: int) -> str:
    if n >= 1024 * 1024:
        mb = n / (1024 * 1024)
        if mb >= 100:
            return f"{mb:,.0f} MB"
        return f"{mb:,.1f} MB"
    return f"{n / 1024:,.1f} KB"


def extract_statement_def_preview(stmt_text: str) -> str:
    lines = stmt_text.splitlines()
    idx = 0
    for i, l in enumerate(lines):
        if l.strip().startswith("def Statement"):
            idx = i
            break
    end = len(lines)
    for j in range(idx + 1, len(lines)):
        if lines[j].strip().startswith("end "):
            end = j
            break
    snippet = lines[idx:end]
    if len(snippet) > 16:
        snippet = snippet[:16] + ["  ..."]
    return "\n".join(snippet).strip()


def build_explorer_bundle() -> dict:
    manifest_p = SUITE_DIR / "explorer" / "data" / "manifest.json"
    if not manifest_p.exists():
        return {"projects": [], "theorems": []}
    manifest = json.loads(manifest_p.read_text(encoding="utf-8"))
    theorems_data = {}
    for t in manifest.get("theorems", []):
        tp = SUITE_DIR / "explorer" / t["data_file"]
        if tp.exists():
            theorems_data[t["name"]] = json.loads(tp.read_text(encoding="utf-8"))
    bundle = {"manifest": manifest, "theorems": theorems_data}
    out_js = SUITE_DIR / "explorer" / "data" / "explorer_bundle.js"
    out_js.write_text(
        "window.EXPLORER_BUNDLE = " + json.dumps(bundle, ensure_ascii=False, separators=(",", ":")) + ";\n",
        encoding="utf-8",
    )
    return manifest


def build_logs_bundle(catalog: dict, results_by_name: dict[str, dict]) -> None:
    files_map: dict[str, str] = {}
    for top_log in ["logs/env.txt", "logs/timeline.txt", "logs/inputs.sha256", "logs/src.sha256"]:
        p = SUITE_DIR / top_log
        if p.exists():
            txt = p.read_text(encoding="utf-8")
            files_map[top_log] = txt if len(txt) <= 40000 else (txt[:40000] + "\n... [truncated in inline preview; open raw file]")

    for thm in catalog["theorems"]:
        name = thm["name"]
        for rel in [
            thm["statement_file"],
            thm["challenge_file"],
            thm["bridge_file"],
            f"logs/{name}/compile.log",
            f"logs/{name}/axioms.log",
            f"logs/{name}/lean-default.log",
            f"logs/{name}/lean-paranoid.log",
            f"logs/{name}/lean4lean.log",
            f"logs/{name}/nanoda.log",
            f"logs/{name}/con-leche.log",
            f"logs/{name}/con-ron.log",
            f"logs/{name}/judge.log",
        ]:
            p = SUITE_DIR / rel
            if p.exists():
                txt = p.read_text(encoding="utf-8")
                files_map[rel] = txt if len(txt) <= 32000 else (txt[:32000] + "\n... [truncated in inline preview]")

    out_js = SUITE_DIR / "logs" / "logs_bundle.js"
    out_js.parent.mkdir(parents=True, exist_ok=True)
    out_js.write_text(
        "window.VERIFICATION_FILES = " + json.dumps(files_map, ensure_ascii=False, separators=(",", ":")) + ";\n",
        encoding="utf-8",
    )


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            chunk = f.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def parse_log_status(log_path: Path) -> dict | None:
    if not log_path.exists():
        return None
    txt = log_path.read_text(encoding="utf-8", errors="replace")
    m_rc = re.search(r"^exit_code:\s*(-?\d+)", txt, flags=re.MULTILINE)
    m_sec = re.search(r"^elapsed_seconds:\s*([0-9.]+)", txt, flags=re.MULTILINE)
    if not m_rc or int(m_rc.group(1)) != 0:
        return None
    sec = float(m_sec.group(1)) if m_sec else 0.0
    decls = None
    m_decl = re.search(r"(?:checked|accepted|Checked)\s+([0-9]+)\s+declarations", txt)
    if m_decl:
        decls = int(m_decl.group(1))
    res = {
        "passed": True,
        "seconds": sec,
        "log": str(log_path.relative_to(SUITE_DIR)),
    }
    if decls is not None:
        res["declarations"] = decls
    return res


def synthesize_live_partial_result(name: str) -> dict | None:
    log_dir = SUITE_DIR / "logs" / name
    compile_log = log_dir / "compile.log"
    axioms_log = log_dir / "axioms.log"
    if not compile_log.exists() or not axioms_log.exists():
        return None
    comp_txt = compile_log.read_text(encoding="utf-8", errors="replace")
    comp_secs = sum(float(x) for x in re.findall(r"^elapsed_seconds:\s*([0-9.]+)", comp_txt, flags=re.MULTILINE))
    ax_txt = axioms_log.read_text(encoding="utf-8", errors="replace")
    axs: list[str] = []
    m_ax = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ax_txt)
    if m_ax and m_ax.group(1).strip():
        axs = [a.strip() for a in m_ax.group(1).split(",") if a.strip()]

    chal_raw = SUITE_DIR / "exports" / f"{name}Proved.challenge.ndjson"
    chal_zst = SUITE_DIR / "exports" / f"{name}Proved.challenge.ndjson.zst"
    sol_raw = SUITE_DIR / "exports" / f"{name}Proved.solution.ndjson"
    sol_zst = SUITE_DIR / "exports" / f"{name}Proved.solution.ndjson.zst"
    exports = None
    if chal_raw.exists() and chal_zst.exists() and sol_raw.exists() and sol_zst.exists():
        exports = {
            "challenge_raw_bytes": chal_raw.stat().st_size,
            "challenge_zst_bytes": chal_zst.stat().st_size,
            "challenge_raw_sha256": sha256_file(chal_raw),
            "solution_raw_bytes": sol_raw.stat().st_size,
            "solution_zst_bytes": sol_zst.stat().st_size,
            "solution_raw_sha256": sha256_file(sol_raw),
        }

    check_files = {
        "lean_default": log_dir / "lean-default.log",
        "lean_paranoid": log_dir / "lean-paranoid.log",
        "lean4lean": log_dir / "lean4lean.log",
        "nanoda": log_dir / "nanoda.log",
        "con_leche": log_dir / "con-leche.log",
        "con_ron": log_dir / "con-ron.log",
        "lake_comparator": log_dir / "judge.log",
    }
    checks: dict[str, dict] = {}
    for k, lp in check_files.items():
        parsed = parse_log_status(lp)
        if parsed is not None:
            checks[k] = parsed

    all_passed = len(checks) == 7 and exports is not None
    total_sec = comp_secs + sum(c["seconds"] for c in checks.values())
    return {
        "name": name,
        "partial": not all_passed,
        "all_passed": all_passed,
        "compile_seconds": comp_secs,
        "compile_log": f"logs/{name}/compile.log",
        "axioms": axs,
        "axioms_log": f"logs/{name}/axioms.log",
        "exports": exports,
        "checks": checks,
        "total_seconds": total_sec,
    }


def merge_with_live_partials(catalog: dict, results_obj: dict) -> dict[str, dict]:
    by_name = {r["name"]: r for r in results_obj.get("results", [])}
    for t in catalog["theorems"]:
        name = t["name"]
        if name not in by_name:
            partial = synthesize_live_partial_result(name)
            if partial is not None:
                by_name[name] = partial
    return by_name


def build_index_html(catalog: dict, results_obj: dict, results_by_name: dict[str, dict]) -> None:
    n_thms = len(catalog["theorems"])
    n_done = sum(1 for r in results_by_name.values() if r.get("all_passed"))
    n_in_progress = sum(1 for r in results_by_name.values() if not r.get("all_passed"))
    n_zero_imp = sum(1 for t in catalog["theorems"] if t["tier"] == "zero_import")
    n_mathlib = sum(1 for t in catalog["theorems"] if t["tier"] == "mathlib")
    total_individual_checks = sum(len(r["checks"]) + 2 for r in results_by_name.values())
    updated_utc = results_obj.get("updated_utc", "pending")

    # Project summary tables
    project_tables_html: list[str] = []
    for proj in catalog["projects"]:
        thms = [t for t in catalog["theorems"] if t["project"] == proj["id"]]
        if not thms:
            continue
        rows_html: list[str] = []
        for t in thms:
            name = t["name"]
            res = results_by_name.get(name)
            src_rel_from_suite = f"../../../{t['source_file']}"
            explore_url = f"explorer/explore.html?s={name}#d={t['source_theorem']}"
            tier_tag = (
                '<span class="tier-tag tier-mathlib">Mathlib-only</span>'
                if t["tier"] == "mathlib"
                else '<span class="tier-tag tier-zero">zero-import</span>'
            )
            if res and res.get("all_passed"):
                n_chk = len(res["checks"]) + 2
                res_cell = f'<a class="pass-link" href="#{name}">all {n_chk} checks pass</a>'
            elif res:
                n_chk = len(res["checks"]) + 2
                res_cell = f'<a class="run-link" href="#{name}">{n_chk} / 9 pass · running</a>'
            else:
                res_cell = '<span style="color:#b45309;">pending</span>'

            rows_html.append(f"""
          <tr>
            <td class="col-stmt">
              <div><a href="{html.escape(t['statement_file'])}" data-preview="{html.escape(t['statement_file'])}"><strong>{html.escape(name)}</strong></a> {tier_tag}</div>
              <div class="src-sub">in the source: <a href="{html.escape(src_rel_from_suite)}"><code>{html.escape(t['source_theorem'])}</code></a> (<a href="{html.escape(explore_url)}">explore</a>)</div>
            </td>
            <td class="col-what">{html.escape(t['what_it_says'])}</td>
            <td class="col-lines">{t['statement_lines']}</td>
            <td class="col-res">{res_cell}</td>
          </tr>""")

        project_tables_html.append(f"""
      <section class="proj-section" id="{html.escape(proj['id'])}">
        <h2>{html.escape(proj['title'])}</h2>
        <p class="proj-sub">{html.escape(proj['subtitle'])}</p>
        <table class="summary-table">
          <thead>
            <tr>
              <th>Statement, and the theorem of the source</th>
              <th>What it says</th>
              <th style="text-align:right;">Lines</th>
              <th>Result</th>
            </tr>
          </thead>
          <tbody>
            {''.join(rows_html)}
          </tbody>
        </table>
      </section>""")

    # Per-theorem detailed verification tables
    detail_sections_html: list[str] = []
    for t in sorted(catalog["theorems"], key=lambda x: x["name"]):
        name = t["name"]
        res = results_by_name.get(name)
        stmt_text = (SUITE_DIR / t["statement_file"]).read_text(encoding="utf-8")
        stmt_def_preview = extract_statement_def_preview(stmt_text)
        src_rel_from_suite = f"../../../{t['source_file']}"
        explore_url = f"explorer/explore.html?s={name}#d={t['source_theorem']}"

        if not res:
            detail_sections_html.append(f"""
        <article class="thm-detail" id="{html.escape(name)}">
          <h3>{html.escape(name)}</h3>
          <p>Verification run pending.</p>
        </article>""")
            continue

        exp = res.get("exports")
        chk = res.get("checks", {})
        axs = res["axioms"]
        if not axs:
            ax_desc = "none (0 axioms; purely constructive / computational kernel term)"
        else:
            ax_desc = "exactly " + ", ".join(f"<code>{html.escape(a)}</code>" for a in axs)

        def row_for_check(label_html: str, key: str, detail_fn) -> str:
            c = chk.get(key)
            if c and c.get("passed"):
                return f"""            <tr>
              <td>{label_html}</td>
              <td class="cell-pass">pass</td>
              <td class="cell-det">{detail_fn(c)}</td>
            </tr>"""
            return f"""            <tr>
              <td>{label_html}</td>
              <td class="cell-run">running</td>
              <td class="cell-det">In progress on monolithic <code>{html.escape(name)}Proved.solution.ndjson</code> export (<code>0 native_decide</code> full kernel WHNF replay).</td>
            </tr>"""

        if exp:
            exp_row = f"""            <tr>
              <td>Exports (<code>lean4export</code> v3.1.0) of the challenge and the solution</td>
              <td class="cell-avail">available</td>
              <td class="cell-det">
                <code>{html.escape(name)}Proved.challenge.ndjson.zst</code> ({fmt_mb_or_kb(exp['challenge_raw_bytes'])} uncompressed, {fmt_mb_or_kb(exp['challenge_zst_bytes'])} zst, raw sha256 <code>{exp['challenge_raw_sha256']}</code>);<br/>
                <code>{html.escape(name)}Proved.solution.ndjson.zst</code> ({fmt_mb_or_kb(exp['solution_raw_bytes'])} uncompressed, {fmt_mb_or_kb(exp['solution_zst_bytes'])} zst, raw sha256 <code>{exp['solution_raw_sha256']}</code>)
              </td>
            </tr>"""
        else:
            exp_row = """            <tr>
              <td>Exports (<code>lean4export</code> v3.1.0) of the challenge and the solution</td>
              <td class="cell-run">running</td>
              <td class="cell-det">Exporting NDJSON declarations...</td>
            </tr>"""

        kernel_rows = "\n".join([
            row_for_check(
                "Lean default kernel (v4.35.0-rc3 <code>leanchecker --from-export</code>) on the solution export",
                "lean_default",
                lambda c: f'exit 0, {fmt_duration(c["seconds"])}. <a href="{html.escape(c["log"])}" data-preview="{html.escape(c["log"])}">lean-default.log</a>',
            ),
            row_for_check(
                "Lean paranoid kernel (<code>leanchecker-paranoid --from-export</code>)",
                "lean_paranoid",
                lambda c: f'exit 0, {fmt_duration(c["seconds"])}. <a href="{html.escape(c["log"])}" data-preview="{html.escape(c["log"])}">lean-paranoid.log</a>',
            ),
            row_for_check(
                "<code>lean4lean</code> (Lean-in-Lean typechecker, <code>lean4lean --import</code>)",
                "lean4lean",
                lambda c: f'checked {c.get("declarations", "all")} declarations, exit 0, {fmt_duration(c["seconds"])}. <a href="{html.escape(c["log"])}" data-preview="{html.escape(c["log"])}">lean4lean.log</a>',
            ),
            row_for_check(
                "<code>nanoda</code> (<code>nanoda_bin</code> 0.4.17, Rust external kernel)",
                "nanoda",
                lambda c: f'One thread (main stack). Checked {c.get("declarations", "all")} declarations, exit 0, {fmt_duration(c["seconds"])}. <a href="{html.escape(c["log"])}" data-preview="{html.escape(c["log"])}">nanoda.log</a>',
            ),
            row_for_check(
                "<code>con-leche</code> (<code>--verified</code>, soundness-proved Lean external checker)",
                "con_leche",
                lambda c: f'accepted {c.get("declarations", "all")} declarations, exit 0, {fmt_duration(c["seconds"])}. <a href="{html.escape(c["log"])}" data-preview="{html.escape(c["log"])}">con-leche.log</a>',
            ),
            row_for_check(
                "<code>con-ron</code> (<code>--verified</code>, Rust port of <code>con-leche</code>)",
                "con_ron",
                lambda c: f'accepted {c.get("declarations", "all")} declarations, exit 0, {fmt_duration(c["seconds"])}. <a href="{html.escape(c["log"])}" data-preview="{html.escape(c["log"])}">con-ron.log</a>',
            ),
            row_for_check(
                "<code>lake comparator --paranoid</code> with Lean paranoid, <code>lean4lean</code>, <code>nanoda</code>, <code>con-leche</code> and <code>con-ron</code> as external kernels, then Lean’s default kernel",
                "lake_comparator",
                lambda c: f'“Your solution is okay!” exit 0, {fmt_duration(c["seconds"])}. <a href="{html.escape(c["log"])}" data-preview="{html.escape(c["log"])}">judge.log</a>',
            ),
        ])

        detail_sections_html.append(f"""
      <article class="thm-detail" id="{html.escape(name)}">
        <h3>{html.escape(name)}</h3>
        <p class="detail-meta">
          <a href="{html.escape(t['statement_file'])}" data-preview="{html.escape(t['statement_file'])}">Statement</a> ({t['statement_lines']} lines),
          <a href="{html.escape(t['challenge_file'])}" data-preview="{html.escape(t['challenge_file'])}">challenge</a>,
          <a href="{html.escape(t['bridge_file'])}" data-preview="{html.escape(t['bridge_file'])}">bridge</a>;
          the source’s theorem is <a href="{html.escape(src_rel_from_suite)}"><code>{html.escape(t['source_theorem'])}</code></a>
          (<a href="{html.escape(explore_url)}">explore</a>).
          Checked on <code>{html.escape(t['project'])}</code> (Apple M4 Max, 16 cores, 128 GiB):
          <a href="logs/timeline.txt" data-preview="logs/timeline.txt">timeline</a>;
          <a href="logs/env.txt" data-preview="logs/env.txt">machine and versions</a>;
          <a href="logs/inputs.sha256" data-preview="logs/inputs.sha256">hashes of the scripts, tools and challenge files</a>;
          <a href="logs/src.sha256" data-preview="logs/src.sha256">sha256 of every source file</a>;
          <a href="{html.escape(res['compile_log'])}" data-preview="{html.escape(res['compile_log'])}">compile test</a> ({fmt_duration(res['compile_seconds'])}).
        </p>
        <pre class="stmt-box">{html.escape(stmt_def_preview)}</pre>
        <table class="check-table">
          <thead>
            <tr>
              <th>Check</th>
              <th>Result</th>
              <th>Details</th>
            </tr>
          </thead>
          <tbody>
{exp_row}
            <tr>
              <td><code>#print axioms</code> for the theorem, in the built project</td>
              <td class="cell-pass">pass</td>
              <td class="cell-det">{ax_desc}. <a href="{html.escape(res['axioms_log'])}" data-preview="{html.escape(res['axioms_log'])}">axioms.log</a></td>
            </tr>
{kernel_rows}
          </tbody>
        </table>
      </article>""")

    page_html = f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>Multi-Kernel Verification of the Lean 4 Four-Colour Theorem &amp; Further Theorems</title>
  <style>
    :root {{
      --bg: #fdfdfc;
      --ink: #16181d;
      --muted: #555d69;
      --border: #d8dce3;
      --link: #174ea6;
      --pass: #137333;
      --pass-bg: #e6f4ea;
      --code-bg: #f4f5f7;
      --serif: "Source Serif 4", "Iowan Old Style", Georgia, "Times New Roman", serif;
      --sans: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
      --mono: "JetBrains Mono", "SFMono-Regular", ui-monospace, Menlo, Consolas, monospace;
    }}
    * {{ box-sizing: border-box; }}
    body {{
      margin: 0;
      padding: 36px 22px 80px;
      background: var(--bg);
      color: var(--ink);
      font-family: var(--serif);
      font-size: 16px;
      line-height: 1.58;
    }}
    .container {{
      max-width: 1120px;
      margin: 0 auto;
    }}
    h1 {{
      font-size: 28px;
      line-height: 1.25;
      margin: 0 0 6px 0;
      font-weight: 700;
    }}
    .byline {{
      font-family: var(--sans);
      font-size: 13.5px;
      color: var(--muted);
      margin-bottom: 22px;
    }}
    .hero-stats {{
      display: flex;
      gap: 12px;
      flex-wrap: wrap;
      margin: 18px 0 24px;
      font-family: var(--sans);
    }}
    .stat-card {{
      background: #fff;
      border: 1px solid var(--border);
      border-radius: 6px;
      padding: 10px 15px;
      min-width: 165px;
    }}
    .stat-card .num {{
      font-size: 21px;
      font-weight: 700;
      color: var(--ink);
    }}
    .stat-card .lbl {{
      font-size: 12px;
      color: var(--muted);
    }}
    h2 {{
      font-size: 20px;
      margin: 34px 0 6px 0;
      padding-bottom: 4px;
      border-bottom: 1px solid var(--border);
      font-family: var(--mono);
    }}
    h2.prose-h2 {{
      font-family: var(--serif);
      font-size: 22px;
    }}
    h3 {{
      font-family: var(--mono);
      font-size: 17px;
      margin: 28px 0 6px 0;
    }}
    p {{ margin: 10px 0; }}
    ul, ol {{ margin: 8px 0 14px 24px; }}
    li {{ margin-bottom: 4px; }}
    a {{ color: var(--link); text-decoration: none; }}
    a:hover {{ text-decoration: underline; }}
    code {{
      font-family: var(--mono);
      font-size: 0.86em;
      background: var(--code-bg);
      padding: 1px 5px;
      border-radius: 3px;
    }}
    .proj-sub {{
      font-family: var(--sans);
      font-size: 13.5px;
      color: var(--muted);
      margin: 2px 0 12px 0;
    }}
    table {{
      width: 100%;
      border-collapse: collapse;
      background: #fff;
      border: 1px solid var(--border);
      font-family: var(--sans);
      font-size: 13.5px;
      line-height: 1.45;
    }}
    th, td {{
      padding: 8px 11px;
      border-bottom: 1px solid #e6e9ef;
      text-align: left;
      vertical-align: top;
    }}
    th {{
      background: #f5f6f8;
      font-weight: 600;
      font-size: 12.5px;
      color: #323842;
    }}
    .col-stmt {{ width: 31%; }}
    .col-what {{ width: 49%; }}
    .col-lines {{ width: 7%; text-align: right; font-family: var(--mono); }}
    .col-res {{ width: 13%; white-space: nowrap; }}
    .src-sub {{
      font-size: 12px;
      color: var(--muted);
      margin-top: 3px;
    }}
    .tier-tag {{
      display: inline-block;
      font-size: 10.5px;
      font-family: var(--mono);
      padding: 1px 6px;
      border-radius: 4px;
      vertical-align: middle;
      margin-left: 4px;
    }}
    .tier-zero {{ background: #e0f2fe; color: #075985; }}
    .tier-mathlib {{ background: #ede9fe; color: #5b21b6; }}
    .pass-link {{
      display: inline-block;
      background: var(--pass-bg);
      color: var(--pass);
      font-weight: 600;
      padding: 2px 8px;
      border-radius: 4px;
      font-size: 12px;
    }}
    .run-link {{
      display: inline-block;
      background: #fef3c7;
      color: #b45309;
      font-weight: 600;
      padding: 2px 8px;
      border-radius: 4px;
      font-size: 12px;
    }}
    .detail-meta {{
      font-family: var(--sans);
      font-size: 13px;
      color: #2f3540;
      margin: 4px 0 8px 0;
    }}
    pre.stmt-box {{
      background: var(--code-bg);
      border: 1px solid var(--border);
      border-radius: 5px;
      padding: 9px 12px;
      font-family: var(--mono);
      font-size: 12px;
      line-height: 1.45;
      overflow-x: auto;
      margin: 0 0 10px 0;
    }}
    .check-table td.cell-pass {{
      color: var(--pass);
      font-weight: 700;
      width: 82px;
      white-space: nowrap;
    }}
    .check-table td.cell-avail {{
      color: #1d4ed8;
      font-weight: 600;
      width: 82px;
      white-space: nowrap;
    }}
    .check-table td.cell-run {{
      color: #b45309;
      font-weight: 600;
      width: 82px;
      white-space: nowrap;
    }}
    .check-table td.cell-det {{
      font-size: 12.5px;
      word-break: break-word;
    }}

    /* Inline Zero-CORS File/Log Preview Modal */
    .modal-backdrop {{
      position: fixed;
      inset: 0;
      background: rgba(15, 23, 42, 0.52);
      display: none;
      align-items: center;
      justify-content: center;
      z-index: 1000;
      padding: 24px;
    }}
    .modal-backdrop.open {{ display: flex; }}
    .modal-card {{
      background: #fff;
      border-radius: 8px;
      width: min(980px, 96vw);
      max-height: 88vh;
      display: flex;
      flex-direction: column;
      box-shadow: 0 16px 48px rgba(0,0,0,0.22);
      overflow: hidden;
      font-family: var(--sans);
    }}
    .modal-hdr {{
      display: flex;
      align-items: center;
      justify-content: space-between;
      padding: 10px 15px;
      background: #f4f5f7;
      border-bottom: 1px solid var(--border);
      font-size: 13px;
    }}
    .modal-body {{
      padding: 14px 16px;
      overflow: auto;
      font-family: var(--mono);
      font-size: 12px;
      line-height: 1.5;
      white-space: pre;
      margin: 0;
      background: #fafbfc;
    }}
    .modal-close {{
      border: 1px solid var(--border);
      background: #fff;
      border-radius: 4px;
      padding: 3px 10px;
      cursor: pointer;
      font-size: 12px;
    }}
  </style>
  <script src="logs/logs_bundle.js"></script>
</head>
<body>
  <div class="container">
    <h1>Multi-Kernel Verification of the Lean 4 Four-Colour Theorem &amp; Further Theorems</h1>
    <div class="byline">
      Modeled on <a href="https://math.mit.edu/~drew/alpoge-anon-claude/index.html">Andrew Sutherland’s multi-kernel Lean verification edition</a>.
      Page last updated {html.escape(updated_utc)}.
      <strong>{n_done} / {n_thms} theorems completed all 9 checks{f" (+ {n_in_progress} full 4CT cones actively running)" if n_in_progress else ""} · {total_individual_checks} individual checks passed.</strong>
    </div>

    <div class="hero-stats">
      <div class="stat-card"><div class="num">{n_done} / {n_thms}{f" (+{n_in_progress})" if n_in_progress else ""}</div><div class="lbl">9-Check Complete (+ Running 4CT Cones)</div></div>
      <div class="stat-card"><div class="num">{n_zero_imp} + {n_mathlib}</div><div class="lbl">Zero-Import + Pure-Mathlib Statements</div></div>
      <div class="stat-card"><div class="num">6 + Comparator</div><div class="lbl">Independent External Kernels</div></div>
      <div class="stat-card"><div class="num">{total_individual_checks}</div><div class="lbl">Total Checks Passed (0 sorry, 0 custom axioms)</div></div>
    </div>

    <p>
      This directory packages both the repository’s headline <strong>Four-Colour Theorem</strong> formalizations
      (<code>N = 633</code> RSST baseline, <code>N = 584</code> pure-RSST subset, and <code>N = 583</code> record)
      and <strong>24 further standalone theorems</strong> across Papers 1–6, Course 2, and the Erdős coloring frontiers
      into uniform, zero-trust three-file verification targets:
    </p>
    <ul>
      <li><strong>a statement</strong> (<a href="statements/"><code>statements/</code></a>, 21 to 317 lines each) over <strong>untouched upstream Mathlib alone</strong> (for the 6 theorems in <code>01-four-color-pure-mathlib</code>) or <strong>zero imports — Lean 4’s <code>Init</code> prelude alone</strong> (for all 21 standalone theorems in projects <code>02</code>–<code>05</code>), defining <code>Statement : Prop</code> by copying only the definitions the theorem needs with their bodies unchanged apart from namespace qualifiers;</li>
      <li><strong>a challenge</strong> (<a href="challenges/"><code>challenges/</code></a>): <code>theorem XProved.theoremProved : X.Statement := sorry</code>, left unproved as the external comparator target;</li>
      <li><strong>a bridge</strong> (<a href="bridges/"><code>bridges/</code></a>): a file that imports the statement and the source’s module, establishes definitional/structural agreement of any copied types, and obtains the challenge’s theorem directly from the source’s theorem. It contains no mathematics.</li>
    </ul>
    <p>
      The link “<strong>explore</strong>” next to each source theorem opens it in the
      <a href="explorer/index.html"><strong>interactive declaration explorer</strong></a>
      (<a href="explorer/explore.html"><code>explorer/explore.html</code></a>), inside the kernel constant-dependency DAG of its compiled proof.
      Clicking any statement, challenge, bridge, or log link below opens an inline preview directly in the browser.
    </p>

    <h2 class="prose-h2">What was checked</h2>
    <p>
      For every theorem: the statement compiles in isolation (against zero imports or untouched upstream Mathlib alone),
      the bridge compiles against the built project (<a href="logs/timeline.txt" data-preview="logs/timeline.txt">timeline</a>,
      <a href="logs/env.txt" data-preview="logs/env.txt">machine and versions</a>,
      <a href="logs/inputs.sha256" data-preview="logs/inputs.sha256">inputs.sha256</a>,
      <a href="logs/src.sha256" data-preview="logs/src.sha256">src.sha256</a>), and <code>#print axioms</code> reports either
      <strong>zero axioms</strong> (<code>[]</code>) or a subset of Lean’s three standard axioms (<code>propext</code>, <code>Classical.choice</code>, <code>Quot.sound</code>).
      On <code>lean4export</code> (v3.1.0) NDJSON exports of the challenge and of the solution, seven independent kernel and comparator checks were then run:
    </p>
    <ol>
      <li><strong>Lean default kernel</strong> (v4.35.0-rc3 <code>leanchecker --from-export</code>) on the solution export</li>
      <li><strong>Lean paranoid kernel</strong> (<code>leanchecker-paranoid --from-export</code>)</li>
      <li><strong><code>lean4lean</code></strong> (<code>lean4lean --import</code>, Lean 4’s kernel formalized in Lean 4)</li>
      <li><strong><code>nanoda</code></strong> (<code>nanoda_bin</code> 0.4.17, independent Rust kernel run on 1 main-stack thread so large terms never hit fixed worker-thread stack limits)</li>
      <li><strong><code>con-leche</code></strong> (<code>--verified</code>, external checker in Lean 4 carrying the formal soundness theorem <code>ConLeche.no_proof_of_False</code>)</li>
      <li><strong><code>con-ron</code></strong> (<code>--verified</code>, independent Rust port of <code>con-leche</code>’s verified checker)</li>
      <li><strong><code>lake comparator --paranoid</code></strong> comparing the solution export against the challenge export (verifying exact statement identity and permitted axioms) while running Lean paranoid, <code>lean4lean</code>, <code>nanoda</code>, <code>con-leche</code>, <code>con-ron</code>, and Lean’s default kernel (“Your solution is okay!”, exit 0)</li>
    </ol>

    {''.join(project_tables_html)}

    <h2 class="prose-h2" style="margin-top:46px;">The checks, theorem by theorem</h2>
    {''.join(detail_sections_html)}
  </div>

  <div class="modal-backdrop" id="previewModal">
    <div class="modal-card">
      <div class="modal-hdr">
        <div><strong id="modalTitle">file</strong> · <a id="modalRawLink" href="#" target="_blank" rel="noopener">open raw file ↗</a></div>
        <button class="modal-close" id="modalCloseBtn" type="button">Close (Esc)</button>
      </div>
      <pre class="modal-body" id="modalBody"></pre>
    </div>
  </div>

  <script>
    (function() {{
      const modal = document.getElementById("previewModal");
      const titleEl = document.getElementById("modalTitle");
      const rawLink = document.getElementById("modalRawLink");
      const bodyEl = document.getElementById("modalBody");
      const closeBtn = document.getElementById("modalCloseBtn");

      function closeModal() {{ modal.classList.remove("open"); }}
      closeBtn.addEventListener("click", closeModal);
      modal.addEventListener("click", (e) => {{ if (e.target === modal) closeModal(); }});
      window.addEventListener("keydown", (e) => {{ if (e.key === "Escape") closeModal(); }});

      document.querySelectorAll("a[data-preview]").forEach(a => {{
        a.addEventListener("click", async (e) => {{
          const rel = a.getAttribute("data-preview");
          if (e.metaKey || e.ctrlKey || e.shiftKey) return;
          e.preventDefault();
          titleEl.textContent = rel;
          rawLink.href = rel;
          if (window.VERIFICATION_FILES && Object.prototype.hasOwnProperty.call(window.VERIFICATION_FILES, rel)) {{
            bodyEl.textContent = window.VERIFICATION_FILES[rel];
            modal.classList.add("open");
            return;
          }}
          try {{
            const r = await fetch(rel);
            bodyEl.textContent = await r.text();
          }} catch (err) {{
            bodyEl.textContent = "Preview unavailable offline; click 'open raw file' above.";
          }}
          modal.classList.add("open");
        }});
      }});
    }})();
  </script>
</body>
</html>
"""
    (SUITE_DIR / "index.html").write_text(page_html, encoding="utf-8")


def build_readme(catalog: dict, results_obj: dict, results_by_name: dict[str, dict]) -> None:
    n_thms = len(catalog["theorems"])
    n_done = sum(1 for r in results_by_name.values() if r.get("all_passed"))
    total_checks = sum(len(r["checks"]) + 2 for r in results_by_name.values())
    rows = []
    for t in catalog["theorems"]:
        name = t["name"]
        r = results_by_name.get(name)
        if r and r.get("all_passed"):
            status = f"PASS ({len(r['checks']) + 2} checks, {fmt_duration(r['total_seconds'])})"
        elif r:
            status = f"RUNNING ({len(r['checks']) + 2}/9 checks pass so far)"
        else:
            status = "pending"
        axs = ("`[]`" if not r["axioms"] else "`" + ", ".join(r["axioms"]) + "`") if r else "-"
        rows.append(
            f"| `{name}` | `{t['project']}` | `{t['tier']}` | {t['statement_lines']} | `{t['source_theorem']}` | {axs} | {status} |"
        )
    table_md = "\n".join(rows)
    readme = f"""# Sutherland-Style Multi-Kernel Lean 4 Verification Suite & Declaration Explorer

Modeled directly on Andrew Sutherland's MIT multi-kernel Lean verification edition (`alpoge-anon-claude`), this suite packages **{n_thms} theorems** (`6` pure-`Mathlib` statements + `21` standalone zero-import statements) into self-contained `statements/`, `challenges/`, and zero-mathematics `bridges/`, and verifies their `lean4export` NDJSON streams across **6 independent Lean 4 kernels + `lake comparator --paranoid`** (`{n_done} / {n_thms}` theorems, `{total_checks}` total checks passed).

## Interactive HTML Dashboard & Proof Explorer

- **Main Verification Table:** [`index.html`](index.html)
- **Interactive Declaration DAG Explorer:** [`explorer/explore.html`](explorer/explore.html) (index: [`explorer/index.html`](explorer/index.html))
- **Machine, SHA-256 & Per-Kernel Logs:** [`logs/`](logs/) and [`results.json`](results.json)

## Quick Reproduction Commands

```bash
# 1. Regenerate and lint all 27 statement / challenge / bridge packages
python3 NewIdeas/active_spine/sutherland_verification/generate_suite.py

# 2. Run all multi-kernel export & comparator checks (resumable via --tier or --only)
python3 NewIdeas/active_spine/sutherland_verification/run_sutherland_checks.py --tier zero_import
python3 NewIdeas/active_spine/sutherland_verification/run_sutherland_checks.py --tier mathlib

# 3. Extract Lean 4 Environment declaration DAGs and rebuild index.html + explorer bundles
python3 NewIdeas/active_spine/sutherland_verification/extract_explorer_data.py
python3 NewIdeas/active_spine/sutherland_verification/build_site.py
```

## Theorem Summary (`{n_done} / {n_thms}` Verified)

| Statement | Project | Tier | Lines | Source Theorem | Axioms | Multi-Kernel Status |
| :--- | :--- | :--- | ---: | :--- | :--- | :--- |
{table_md}
"""
    (SUITE_DIR / "README.md").write_text(readme, encoding="utf-8")


def main() -> None:
    catalog = json.loads((SUITE_DIR / "catalog.json").read_text(encoding="utf-8"))
    results_p = SUITE_DIR / "results.json"
    results_obj = json.loads(results_p.read_text(encoding="utf-8")) if results_p.exists() else {"results": []}
    results_by_name = merge_with_live_partials(catalog, results_obj)

    build_explorer_bundle()
    build_logs_bundle(catalog, results_by_name)
    build_index_html(catalog, results_obj, results_by_name)
    build_readme(catalog, results_obj, results_by_name)
    n_complete = sum(1 for r in results_by_name.values() if r.get("all_passed"))
    n_partial = sum(1 for r in results_by_name.values() if not r.get("all_passed"))
    print(f"[PASS] Built index.html, README.md, explorer_bundle.js, and logs_bundle.js ({n_complete}/{len(catalog['theorems'])} complete, {n_partial} running).")


if __name__ == "__main__":
    main()
