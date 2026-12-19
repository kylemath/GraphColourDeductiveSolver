#!/usr/bin/env python3
"""
Lean 4 Kernel Environment Declaration DAG Extractor for the Interactive Proof Explorer
======================================================================================
For each theorem in `catalog.json`, inspects the compiled `<Name>Proved` environment
directly via Lean 4's `Environment` & `Meta.ppExpr` APIs:
  1. Walks the transitive dependency cone of `<Name>Proved.theoremProved`.
  2. Contracts compiler-internal auxiliary declarations (`match_*`, `_proof_*`, `rec`,
     `casesOn`, `brecOn`, `_sunfold`, etc.) while preserving transitive call edges between
     human-authored declarations.
  3. Treats upstream `Init.*` / `Std.*` / `Lean.*` / `Batteries.*` / upstream `Mathlib.*`
     declarations as external library leaves (recording external leaf counts + sample names
     per declaration without exploding into Mathlib internals), while keeping all local
     repository modules (`SimpleGraph/PlaneMap/*`, `FourColor/*`, `NewIdeas/*`, statements,
     and bridges) inside the interactive DAG.
  4. Attaches exact `.lean` file paths, line spans, docstrings, and Lean source snippets
     to every node, writing `explorer/data/<Name>.json` and `explorer/data/manifest.json`.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

SUITE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SUITE_DIR.parent.parent.parent
sys.path.insert(0, str(REPO_ROOT / "referee_kit"))
import build_incremental as bi

TC = bi.resolve_toolchain()
TC_BIN = TC / "bin"

BUILD_DIR = SUITE_DIR / ".build"
STMT_BUILD = BUILD_DIR / "stmt"
SOL_BUILD = BUILD_DIR / "sol"
SRC_BUILD = BUILD_DIR / "src"
EXPLORER_DATA = SUITE_DIR / "explorer" / "data"


def build_module_to_file_map(catalog: dict) -> dict[str, Path]:
    """Maps Lean module names to their exact `.lean` source file in REPO_ROOT."""
    mod_map: dict[str, Path] = {}

    # 1. SimpleGraph/ (mounted under Mathlib.Combinatorics.SimpleGraph.*)
    sg_dir = REPO_ROOT / "SimpleGraph"
    for p in sg_dir.rglob("*.lean"):
        rel = p.relative_to(sg_dir).with_suffix("")
        parts = list(rel.parts)
        mod_name = "Mathlib.Combinatorics.SimpleGraph." + ".".join(parts)
        mod_map[mod_name] = p

    # 2. FourColor/ (flat module names in FourColor/, Reducibility/, ZeroKempe/, etc.)
    fc_dir = REPO_ROOT / "FourColor"
    for p in fc_dir.rglob("*.lean"):
        if ".build" in p.parts:
            continue
        mod_map[p.stem] = p
        rel_fc = ".".join(p.relative_to(REPO_ROOT).with_suffix("").parts)
        mod_map[rel_fc] = p

    # 3. Active spine modules (route1_586, lean585, lean584, lean583, lean_steinberger_r14)
    for folder in [
        "NewIdeas/active_spine/route1_586_kernel",
        "NewIdeas/active_spine/route2_sub586_extremal/lean585",
        "NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean584",
        "NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean583",
        "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/lean_steinberger_r14",
    ]:
        d = REPO_ROOT / folder
        if d.is_dir():
            for p in d.rglob("*.lean"):
                if ".build" not in p.parts:
                    mod_map[p.stem] = p

    for thm in catalog["theorems"]:
        mod_map[thm["source_module"]] = REPO_ROOT / thm["source_file"]
        mod_map[thm["name"]] = SUITE_DIR / thm["statement_file"]
        mod_map[f"{thm['name']}Proved"] = SUITE_DIR / thm["bridge_file"]

    return mod_map


_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(theorem|lemma|def|abbrev|inductive|structure|class|instance)\s+([A-Za-z0-9_'.]+)"
)


def parse_file_declarations(path: Path) -> dict[str, dict]:
    """Indexes human-authored declarations in a `.lean` file with line spans and snippets."""
    if not path.exists():
        return {}
    lines = path.read_text(encoding="utf-8").splitlines()
    n = len(lines)
    cur_ns: list[str] = []
    entries: list[tuple[list[str], int, str]] = []

    in_blk = 0
    for idx, raw in enumerate(lines):
        s = raw.strip()
        if in_blk > 0:
            in_blk += raw.count("/-") - raw.count("-/")
            if in_blk < 0:
                in_blk = 0
            continue
        if s.startswith("/-"):
            delta = raw.count("/-") - raw.count("-/")
            if delta > 0:
                in_blk = delta
            continue
        if s.startswith("--"):
            continue

        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.']+)", raw)
        if m_ns:
            for part in m_ns.group(1).split("."):
                cur_ns.append(part)
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.']+)", raw)
        if m_end:
            parts = m_end.group(1).split(".")
            for _ in parts:
                if cur_ns:
                    cur_ns.pop()
            continue

        m_d = _DECL_RE.match(raw)
        if m_d:
            kw, short_name = m_d.group(1), m_d.group(2)
            clean_short = short_name.split(".{")[0]
            cands = [clean_short]
            if cur_ns:
                cands.append(".".join(cur_ns) + "." + clean_short)
                for k in range(1, len(cur_ns)):
                    cands.append(".".join(cur_ns[k:]) + "." + clean_short)
            entries.append((cands, idx, kw))

    out: dict[str, dict] = {}
    for i, (cands, start_idx, kw) in enumerate(entries):
        next_start = entries[i + 1][1] if i + 1 < len(entries) else n
        # Walk backwards above start_idx to capture any immediately preceding doc-comment /-- ... -/
        doc_lines: list[str] = []
        j = start_idx - 1
        while j >= 0 and lines[j].strip() == "":
            j -= 1
        if j >= 0 and lines[j].strip().endswith("-/"):
            k = j
            while k >= 0:
                if "/--" in lines[k] or "/-" in lines[k]:
                    break
                k -= 1
            if k >= 0 and "/--" in lines[k]:
                raw_doc = "\n".join(lines[k : j + 1]).strip()
                raw_doc = re.sub(r"^/--\s*", "", raw_doc)
                raw_doc = re.sub(r"\s*-/$", "", raw_doc)
                doc_lines = [l.strip() for l in raw_doc.splitlines()]

        # Trim trailing blank lines or comment headers belonging to next section
        end_idx = next_start - 1
        while end_idx > start_idx and (
            lines[end_idx].strip() == ""
            or lines[end_idx].strip().startswith("end ")
            or lines[end_idx].strip().startswith("namespace ")
            or lines[end_idx].strip().startswith("-/")
            or lines[end_idx].strip().startswith("/-")
            or lines[end_idx].strip().startswith("-- ===")
        ):
            end_idx -= 1

        max_span = min(end_idx, start_idx + 75)
        snippet = "\n".join(lines[start_idx : max_span + 1])
        if end_idx > max_span:
            snippet += f"\n-- ... ({end_idx - max_span} additional lines in {path.name})"

        info = {
            "line_start": start_idx + 1,
            "line_end": end_idx + 1,
            "doc": " ".join(doc_lines).strip(),
            "source": snippet,
            "kw": kw,
        }
        for c in cands:
            out[c] = info
    return out


LEAN_EXTRACTOR = r"""
import Lean
open Lean Meta

def isExternalMod (modName : Name) : Bool :=
  let s := modName.toString
  if s.startsWith "Mathlib.Combinatorics.SimpleGraph.PlaneMap" then false
  else if s == "Mathlib.Combinatorics.SimpleGraph.Coloring.Kempe" then false
  else if s.startsWith "Mathlib.Combinatorics.SimpleGraph.Coloring.Kempe." then false
  else if s.startsWith "Init" || s.startsWith "Std" || s.startsWith "Lean" ||
          s.startsWith "Batteries" || s.startsWith "Aesop" || s.startsWith "Qq" ||
          s.startsWith "Plausible" || s.startsWith "ProofWidgets" || s.startsWith "Mathlib" then true
  else false

def isAuxName (n : Name) : Bool :=
  if n.isInternalOrNum then true
  else
    let s := n.toString
    let last := match n with | .str _ str => str | _ => ""
    last == "rec" || last == "recOn" || last == "casesOn" || last == "brecOn" ||
    last == "ibelow" || last == "below" || last == "ndrec" || last == "ndrecOn" ||
    last == "noConfusion" || last == "noConfusionType" || last == "inj" || last == "injEq" ||
    last == "sizeOf_spec" || last == "elim" || last == "ctorIdx" ||
    last.startsWith "match_" || last.startsWith "_proof_" || last.startsWith "_simp_" ||
    last.startsWith "_cstage" || last.startsWith "_sunfold" || last.startsWith "_unary" ||
    last.startsWith "_ mutual" || last.startsWith "eq_" ||
    (s.splitOn "._@.Init").length > 1 || (s.splitOn "._hyg").length > 1

def constKind (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _    => "theorem"
  | .defnInfo _   => "def"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _  => "axiom"
  | .quotInfo _   => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"

def modOfConst (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `anonymous

def ppTypeStr (env : Environment) (e : Expr) : IO String := do
  let ctx : Core.Context := { fileName := "<explorer>", fileMap := default, maxHeartbeats := 2000000 }
  let st : Core.State := { env := env }
  let ((fmt, _), _) ← (Meta.ppExpr e).run {} {} |>.toIO ctx st
  let s := fmt.pretty 92
  if s.length > 900 then
    return (s.take 900).toString ++ " ..."
  else
    return s

def runExtract (searchPaths : String) (modStr : String) (rootStr : String) (maxKeep : Nat) : IO Unit := do
  initSearchPath (← findSysroot) (searchPaths.splitOn ":" |>.filter (· != "") |>.map System.FilePath.mk)
  let targetMod := modStr.toName
  let rootDecl := rootStr.toName
  let env ← importModules #[{ module := targetMod }] {}

  -- BFS over repo constants (including aux constants so we can contract through them!)
  let mut visited : Std.HashSet Name := {}
  let mut queue : Array Name := #[rootDecl]
  visited := visited.insert rootDecl
  let mut qIdx : Nat := 0
  let mut rawRepoDeps : Std.HashMap Name (Array Name) := {}
  let mut rawExtCount : Std.HashMap Name Nat := {}
  let mut rawExtSamples : Std.HashMap Name (Array String) := {}

  while qIdx < queue.size do
    let cur := queue[qIdx]!
    qIdx := qIdx + 1
    match env.find? cur with
    | none => pure ()
    | some ci =>
      let used := ci.getUsedConstantsAsSet
      let mut rDeps : Array Name := #[]
      let mut eCnt : Nat := 0
      let mut eSmp : Array String := #[]
      for u in used do
        let uMod := modOfConst env u
        if isExternalMod uMod then
          if !isAuxName u then
            eCnt := eCnt + 1
            if eSmp.size < 8 then
              eSmp := eSmp.push u.toString
        else
          rDeps := rDeps.push u
          if !visited.contains u && queue.size < 40000 then
            visited := visited.insert u
            queue := queue.push u
      rawRepoDeps := rawRepoDeps.insert cur rDeps
      rawExtCount := rawExtCount.insert cur eCnt
      rawExtSamples := rawExtSamples.insert cur eSmp

  -- Select human-authored non-constructor declarations (up to maxKeep in BFS distance order from rootDecl)
  let mut keptSet : Std.HashSet Name := {}
  let mut keptList : Array Name := #[]
  for n in queue do
    if keptList.size < maxKeep then
      match env.find? n with
      | some ci =>
        let k := constKind ci
        if (!isAuxName n && k != "constructor" && k != "recursor") || n == rootDecl then
          keptSet := keptSet.insert n
          keptList := keptList.push n
      | none => pure ()

  -- For each kept declaration, contract paths through non-kept (auxiliary/constructor) nodes
  let mut nodeJsons : Array Json := #[]
  for n in keptList do
    match env.find? n with
    | none => pure ()
    | some ci =>
      let mut directKept : Std.HashSet Name := {}
      let mut auxVis : Std.HashSet Name := {}
      let mut auxQ : Array Name := rawRepoDeps.getD n #[]
      let mut ai : Nat := 0
      let mut extCnt : Nat := rawExtCount.getD n 0
      let mut extSmp : Array String := rawExtSamples.getD n #[]
      while ai < auxQ.size do
        let u := auxQ[ai]!
        ai := ai + 1
        if u != n then
          if keptSet.contains u then
            directKept := directKept.insert u
          else if !auxVis.contains u && auxVis.size < 2000 then
            auxVis := auxVis.insert u
            extCnt := extCnt + (rawExtCount.getD u 0)
            for s in (rawExtSamples.getD u #[]) do
              if extSmp.size < 8 && !(extSmp.contains s) then
                extSmp := extSmp.push s
            for w in (rawRepoDeps.getD u #[]) do
              auxQ := auxQ.push w
      let tyStr ← ppTypeStr env ci.type
      let modN := (modOfConst env n).toString
      let depsArr : Array Json := directKept.toArray.map (fun d => Json.str d.toString)
      let smpArr : Array Json := extSmp.map Json.str
      let obj := Json.mkObj [
        ("name", Json.str n.toString),
        ("kind", Json.str (constKind ci)),
        ("module", Json.str modN),
        ("type", Json.str tyStr),
        ("deps", Json.arr depsArr),
        ("ext_count", Json.num extCnt),
        ("ext_samples", Json.arr smpArr)
      ]
      nodeJsons := nodeJsons.push obj

  let out := Json.mkObj [
    ("root", Json.str rootDecl.toString),
    ("total_repo_constants_visited", Json.num queue.size),
    ("kept_declarations", Json.num nodeJsons.size),
    ("nodes", Json.arr nodeJsons)
  ]
  IO.println ("EXPLORER_JSON_BEGIN\n" ++ Json.compress out ++ "\nEXPLORER_JSON_END")
"""


def extract_one(thm: dict, base_mathlib_lp: str, mod_map: dict[str, Path],
                file_decl_cache: dict[Path, dict[str, dict]]) -> dict:
    name = thm["name"]
    tier = thm["tier"]
    if tier == "zero_import":
        sol_lp = f"{STMT_BUILD}:{SRC_BUILD}:{SOL_BUILD}"
    else:
        extra_paths = [str(REPO_ROOT / p) for p in thm.get("source_extra_lean_paths", [])]
        full_src_lp = ":".join(extra_paths + [base_mathlib_lp]) if extra_paths else base_mathlib_lp
        sol_lp = f"{STMT_BUILD}:{SOL_BUILD}:{full_src_lp}"

    max_keep = 450 if tier == "mathlib" else 350
    code = (
        LEAN_EXTRACTOR
        + f'\n#eval runExtract "{sol_lp}" "{name}Proved" "{name}Proved.theoremProved" {max_keep}\n'
    )
    env = os.environ.copy()
    env["LEAN_PATH"] = sol_lp
    proc = subprocess.run(
        [str(TC_BIN / "lean"), "--stdin"],
        input=code,
        env=env,
        text=True,
        capture_output=True,
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    m = re.search(r"EXPLORER_JSON_BEGIN\s*(\{.*\})\s*EXPLORER_JSON_END", combined, re.S)
    if proc.returncode != 0 or not m:
        raise RuntimeError(f"[{name}] Explorer extraction failed:\n{combined}")
    data = json.loads(m.group(1))

    # Attach source file, line numbers, docstring, role, and reverse edges (`used_by`)
    src_thms = set(thm.get("source_theorems_all", [])) | {thm["source_theorem"]}
    rev_map: dict[str, list[str]] = {nd["name"]: [] for nd in data["nodes"]}
    for nd in data["nodes"]:
        nd["deps"] = sorted(set(d for d in nd["deps"] if d in rev_map))
        for d in nd["deps"]:
            rev_map[d].append(nd["name"])

    for nd in data["nodes"]:
        dname = nd["name"]
        mod_name = nd["module"]
        nd["used_by"] = sorted(set(rev_map.get(dname, [])))

        if dname == f"{name}Proved.theoremProved":
            nd["role"] = "challenge_target"
        elif mod_name == f"{name}Proved":
            nd["role"] = "bridge"
        elif mod_name == name:
            nd["role"] = "statement"
        elif dname in src_thms:
            nd["role"] = "source_theorem"
        else:
            nd["role"] = "repo_decl"

        fpath = mod_map.get(mod_name)
        if fpath and fpath.exists():
            try:
                rel_p = str(fpath.relative_to(REPO_ROOT))
            except ValueError:
                rel_p = str(fpath)
            nd["file"] = rel_p
            if fpath not in file_decl_cache:
                file_decl_cache[fpath] = parse_file_declarations(fpath)
            fidx = file_decl_cache[fpath]
            short_tail = dname.split(".")[-1]
            info = fidx.get(dname) or fidx.get(short_tail)
            if info:
                nd["line_start"] = info["line_start"]
                nd["line_end"] = info["line_end"]
                nd["doc"] = info["doc"]
                nd["source"] = info["source"]
            else:
                nd["line_start"] = 1
                nd["line_end"] = 1
                nd["doc"] = ""
                nd["source"] = f"-- Declared in {rel_p} ({mod_name})"
        else:
            nd["file"] = mod_name.replace(".", "/") + ".lean"
            nd["line_start"] = 1
            nd["line_end"] = 1
            nd["doc"] = ""
            nd["source"] = f"-- Module {mod_name}"

    data["theorem"] = name
    data["project"] = thm["project"]
    data["tier"] = tier
    data["source_file"] = thm["source_file"]
    data["source_theorem"] = thm["source_theorem"]
    data["source_theorems_all"] = thm["source_theorems_all"]
    data["what_it_says"] = thm["what_it_says"]

    EXPLORER_DATA.mkdir(parents=True, exist_ok=True)
    out_p = EXPLORER_DATA / f"{name}.json"
    out_p.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n", encoding="utf-8")
    return {
        "name": name,
        "project": thm["project"],
        "tier": tier,
        "source_theorem": thm["source_theorem"],
        "kept_declarations": data["kept_declarations"],
        "total_repo_constants_visited": data["total_repo_constants_visited"],
        "data_file": f"data/{name}.json",
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", nargs="*")
    args = ap.parse_args()

    catalog = json.loads((SUITE_DIR / "catalog.json").read_text(encoding="utf-8"))
    base_mathlib_lp = bi.ensure_dirs_and_mathlib()
    mod_map = build_module_to_file_map(catalog)
    file_decl_cache: dict[Path, dict[str, dict]] = {}

    EXPLORER_DATA.mkdir(parents=True, exist_ok=True)
    manifest_p = EXPLORER_DATA / "manifest.json"
    if manifest_p.exists():
        existing = {e["name"]: e for e in json.loads(manifest_p.read_text(encoding="utf-8")).get("theorems", [])}
    else:
        existing = {}

    for thm in catalog["theorems"]:
        if args.only and thm["name"] not in set(args.only):
            continue
        sol_olean = SOL_BUILD / f"{thm['name']}Proved.olean"
        if not sol_olean.exists():
            print(f"  [skip] {thm['name']}Proved.olean not yet compiled")
            continue
        print(f"  [explorer] Extracting DAG for {thm['name']}...", flush=True)
        meta = extract_one(thm, base_mathlib_lp, mod_map, file_decl_cache)
        existing[thm["name"]] = meta
        print(
            f"             -> {meta['kept_declarations']} human declarations "
            f"(from {meta['total_repo_constants_visited']} repo kernel constants)",
            flush=True,
        )

    ordered = [existing[t["name"]] for t in catalog["theorems"] if t["name"] in existing]
    manifest_p.write_text(
        json.dumps({"projects": catalog["projects"], "theorems": ordered}, indent=2) + "\n",
        encoding="utf-8",
    )
    print(f"[PASS] Explorer data written for {len(ordered)}/{len(catalog['theorems'])} theorems.")


if __name__ == "__main__":
    main()
