#!/usr/bin/env python3
"""
Zero-Dependency Standalone Referee Cross-Verifier (Referee Track A)
===================================================================
Requires ONLY the Python 3.9+ standard library (0 third-party packages, no Lean installation needed).

Independently verifies directly from raw `.lean` source text:
  1. Complete transitive import cone of `UnconditionalFourColor.lean` (217 active modules) plus
     `referee_kit/SkepticalAudit.lean` and `referee_kit/TriTrieBench.lean`, strict 1-module vertex
     cut at `ClassicalPlanarInterface.lean`, transparent tier breakdown, zero-snapshot `PureCerts00..63`
     check, and hardened lexical + token-level zero-trust static scan (`0` `native_decide`, `0` custom
     `axiom`, `0` `opaque`, `0` `sorry`/`admit`, `0` `unsafe`/`partial`, `0` `extern`/`implemented_by`/`csimp`,
     `0` `elab`/`run_meta`, `0` `addDecl`/`mkSorryAx`/`ofReduceBool`/`ofReduceNat`,
     `0` `MinimalCounterexample`).
  2. Exact bidirectional graph-edge coverage (`req <= prog_edges <= req | arc_e`), zero vertex
     reuse after `forgetVertex`, and independent bounded-frontier synthesis of all `79` prime
     4-strand chromatic tangle tables (`17,620` canonical entries), `4` wheel-sector bimodules, and
     `200` marked C-quotient atoms directly from `seedK3`.
  3. Full zero-dependency verification of all `633` RSST reducible configurations (`249 D + 333 CF + 51 CM`):
     exact graph/rotation bijection (`checkActiveCfgsMatch`, `rotFullOK`), Gauss-Bonnet identity
     `r = 4 + 2m - 6*Q_int(K) - f_int`, gluing-word, bowtie, & cyclic wheel-trace embeddings, `CF`/`CM`
     safe-contraction certificates (`admissibleX`/`admissibleXM`, `foldSafeX`, `coherB`, `chordOrCycB`),
     and full Catalan Kempe closure (`GoodT`) over all canonical `r`-ring 4-colourings (`6 <= r <= 14`).
  4. Exact skew-symmetry of all `R = 66` positive 2-ball discharging rules (`rules66`, `scaleM10 = 10`,
     `35` schemas), exact 5-gram incoming max-SAT ceiling `<= cp3Gram <= 6` across all `5^5 = 3,125`
     5-grams (`d >= 15 -> 60 - 4d <= 0`), and verification of all `39,235` canonical link words
     (`27,471` zero-witness = `23,855` depth-0 UB<=0 + `3,616` rule-only DFS; `11,764` 2-ball B&B).
"""
from __future__ import annotations

from collections import Counter, defaultdict
import itertools
from pathlib import Path
import re
import sys
import time

REPO_ROOT = Path(__file__).resolve().parent.parent
SIMPLE_DIR = REPO_ROOT / "SimpleGraph"
FC_DIR = REPO_ROOT / "FourColor"
RED_DIR = FC_DIR / "Reducibility"
TANGLES_DIR = FC_DIR / "Tangles"
IMM_DIR = FC_DIR / "Immersion"
DISC_DIR = FC_DIR / "Discharging"
REF_DIR = REPO_ROOT / "referee_kit"


def set_repo_root(repo_root: Path) -> None:
    global REPO_ROOT, SIMPLE_DIR, FC_DIR, RED_DIR, TANGLES_DIR, IMM_DIR, DISC_DIR, REF_DIR
    REPO_ROOT = repo_root.resolve()
    SIMPLE_DIR = REPO_ROOT / "SimpleGraph"
    FC_DIR = REPO_ROOT / "FourColor"
    RED_DIR = FC_DIR / "Reducibility"
    TANGLES_DIR = FC_DIR / "Tangles"
    IMM_DIR = FC_DIR / "Immersion"
    DISC_DIR = FC_DIR / "Discharging"
    REF_DIR = REPO_ROOT / "referee_kit"

_CHAR_ESC_RE = re.compile(r"^'\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)'")
_CODE_STOP_RE = re.compile(r"/-|--|\"|'")
_BLK_STOP_RE = re.compile(r"/-|-/|\n")
_STR_STOP_RE = re.compile(r'\\|"|\n')


def strip_lean_comments(src: str) -> str:
    """
    Lexically strips Lean 4 line comments (`-- ...`), nested block comments (`/- ... -/`),
    string literals (`"..."` including `\\\\` escapes), and character literals (`'\"'`, `'\\''`, `'x'`),
    emitting spaces while preserving `\\n` so adjacent tokens never merge and line numbers match 1-for-1.
    """
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        if depth > 0:
            m = _BLK_STOP_RE.search(src, i)
            if m is None:
                out.append(" " * (n - i))
                i = n
                break
            pos = m.start()
            if pos > i:
                out.append(" " * (pos - i))
            tok = m.group(0)
            if tok == "/-":
                depth += 1
                out.append("  ")
                i = pos + 2
            elif tok == "-/":
                depth -= 1
                out.append("  ")
                i = pos + 2
            else:
                out.append("\n")
                i = pos + 1
            continue

        if in_str:
            m = _STR_STOP_RE.search(src, i)
            if m is None:
                out.append(" " * (n - i))
                i = n
                break
            pos = m.start()
            if pos > i:
                out.append(" " * (pos - i))
            tok = m.group(0)
            if tok == "\\":
                if pos + 1 < n:
                    nxt = src[pos + 1]
                    out.append(" \n" if nxt == "\n" else "  ")
                    i = pos + 2
                else:
                    out.append(" ")
                    i = pos + 1
            elif tok == '"':
                in_str = False
                out.append(" ")
                i = pos + 1
            else:
                out.append("\n")
                i = pos + 1
            continue

        m = _CODE_STOP_RE.search(src, i)
        if m is None:
            out.append(src[i:])
            break
        pos = m.start()
        if pos > i:
            out.append(src[i:pos])
        i = pos
        tok = m.group(0)
        if tok == "--":
            nl = src.find("\n", i + 2)
            if nl == -1:
                out.append(" " * (n - i))
                break
            out.append(" " * (nl - i))
            i = nl
            continue
        if tok == "/-":
            depth = 1
            out.append("  ")
            i += 2
            continue
        if tok == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        # tok == "'"
        if not (i > 0 and (src[i - 1].isalnum() or src[i - 1] in "_'!?")):
            if i + 2 < n and src[i + 1] not in ("'", "\\", "\n") and src[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
            m_esc = _CHAR_ESC_RE.match(src[i : i + 8])
            if m_esc is not None:
                k = len(m_esc.group(0))
                out.append(" " * k)
                i += k
                continue
        out.append("'")
        i += 1
    assert depth == 0 and not in_str, "Unclosed block comment or string literal in Lean source!"
    return "".join(out)


def parse_lean_imports(clean_code: str, mod_map: dict[str, Path], src_label: str) -> list[str]:
    local_imps: list[str] = []
    allowed_ext = ("Mathlib.", "Std.", "Init.", "Lean.")
    for m in re.finditer(r"^\s*(?:public\s+)?import\s+([^\n]+)", clean_code, re.M):
        for tok in m.group(1).split():
            if tok == "all":
                continue
            if tok in mod_map:
                local_imps.append(tok)
            else:
                assert tok.startswith(allowed_ext), (
                    f"Unexpected external import `{tok}` in {src_label} (must be local or {allowed_ext})"
                )
    return local_imps


def verify_import_cone_and_trust() -> int:
    print("[1/4] Tracing transitive import cone & running hardened zero-trust static scan...")
    mod_map: dict[str, Path] = {}
    for p in SIMPLE_DIR.rglob("*.lean"):
        rel = p.relative_to(SIMPLE_DIR)
        if any(pt.startswith(".") or pt == "MathlibTest" for pt in rel.parts):
            continue
        mod_map["Mathlib.Combinatorics.SimpleGraph." + ".".join(rel.with_suffix("").parts)] = p
    for p in FC_DIR.rglob("*.lean"):
        rel = p.relative_to(FC_DIR)
        if any(pt.startswith(".") for pt in rel.parts):
            continue
        assert p.stem not in mod_map, f"Duplicate Lean stem {p.stem}: {p} vs {mod_map[p.stem]}"
        mod_map[p.stem] = p

    visited: set[str] = set()
    adj: dict[str, list[str]] = {}
    stack = ["UnconditionalFourColor"]
    while stack:
        m = stack.pop()
        if m in visited:
            continue
        assert m in mod_map, f"Missing active module {m}"
        visited.add(m)
        clean = strip_lean_comments(mod_map[m].read_text(encoding="utf-8"))
        imps = parse_lean_imports(clean, mod_map, m)
        adj[m] = imps
        for imp in imps:
            if imp not in visited:
                stack.append(imp)

    # Verify ClassicalPlanarInterface is a strict 1-module vertex cut between Layer 4 and Classical Pre-Cut
    assert "ClassicalPlanarInterface" in visited, "Missing ClassicalPlanarInterface boundary module!"
    is_simple = {m: mod_map[m].is_relative_to(SIMPLE_DIR) for m in visited}
    is_reducibility = {m: mod_map[m].is_relative_to(RED_DIR) for m in visited}
    is_classical = {m: (is_simple[m] or is_reducibility[m]) for m in visited}
    for m in visited:
        if is_classical[m]:
            back_leaks = [imp for imp in adj[m] if not is_classical[imp]]
            assert not back_leaks, f"Classical module {m} imported Layer-4 module(s) {back_leaks}!"
        elif m != "ClassicalPlanarInterface":
            leaks = [imp for imp in adj[m] if is_classical[imp]]
            assert not leaks, f"Layer-4 module {m} bypassed ClassicalPlanarInterface to import {leaks}!"

    novel_core_mods = {
        "SingleRuleK3",
        "K3SynthDict79",
        "SphericalKirchhoffKarp",
        "EmbWitnessPure",
        "Window2BallRigidity",
        "Window2BallChords",
        "VerifiedRot633",
        "UnconditionalDischarging633",
        "UnconditionalFourColor",
    }
    cert_data_mods = {
        "FastTangleData633",
        "FastTangleCerts633",
        "FastTangleRegistry633",
        "K3SynthExec",
        "K3SynthPure79",
        "K3SynthMarked200",
        "VerifiedRotPure633",
        "KarpPure66",
        "DischargingData633",
        "RotSpecs633",
        *(f"PureCerts{i:02d}" for i in range(64)),
        *(p.stem for p in DISC_DIR.glob("Damped*.lean") if p.stem not in ("DampedB2Core", "DampedB2Soundness")),
    }

    forbidden_re = re.compile(
        r"\b(native_decide|axiom|opaque|sorry|admit|unsafe|partial|extern|implemented_by|csimp|"
        r"elab|macro|run_meta|addDecl|mkSorryAx|ofReduceBool|ofReduceNat|trustCompiler|MinimalCounterexample)\b"
    )

    total_loc = 0
    buckets = {
        "novel": [0, 0],
        "bridge": [0, 0],
        "data": [0, 0],
        "simple": [0, 0],
        "reducibility": [0, 0],
    }
    def scan_lean_file(fp: Path, is_layer4: bool) -> tuple[int, str]:
        raw = fp.read_text(encoding="utf-8")
        lines = raw.splitlines()
        clean = strip_lean_comments(raw)
        for hit in forbidden_re.finditer(clean):
            tok = hit.group(1)
            line_no = clean.count("\n", 0, hit.start()) + 1
            raw_line = lines[line_no - 1].strip() if line_no - 1 < len(lines) else ""
            raise AssertionError(f"Forbidden token `{tok}` at {fp}:{line_no}: {raw_line}")
        return len(lines), clean

    for m in sorted(visited):
        fp = mod_map[m]
        loc, _ = scan_lean_file(fp, is_layer4=not is_classical[m])
        total_loc += loc
        if is_simple[m]:
            bkey = "simple"
        elif is_reducibility[m]:
            bkey = "reducibility"
        elif m in novel_core_mods:
            bkey = "novel"
        elif m in cert_data_mods:
            bkey = "data"
        else:
            bkey = "bridge"
        buckets[bkey][0] += 1
        buckets[bkey][1] += loc

    # Also scan referee_kit audit/benchmark files, companion showcase modules, and any extra SimpleGraph modules they import
    extra_scanned = 0
    extra_lean_files = list(sorted(REF_DIR.glob("*.lean"))) + [
        p
        for p in (
            FC_DIR / "K3RewriteSystem.lean",
            FC_DIR / "BookShowcase.lean",
            FC_DIR / "SimpleEquivalences.lean",
            FC_DIR / "ConstructiveShowcase.lean",
        )
        if p.exists()
    ]
    seen_extra: set[Path] = set()
    for extra_p in extra_lean_files:
        _, clean_ex = scan_lean_file(extra_p, is_layer4=True)
        extra_scanned += 1
        seen_extra.add(extra_p.resolve())
        for imp in parse_lean_imports(clean_ex, mod_map, extra_p.name):
            if imp not in visited and mod_map[imp].resolve() not in seen_extra:
                scan_lean_file(mod_map[imp], is_layer4=False)
                seen_extra.add(mod_map[imp].resolve())
                extra_scanned += 1

    deductive_mods = buckets["novel"][0] + buckets["bridge"][0]
    deductive_loc = buckets["novel"][1] + buckets["bridge"][1]
    classical_mods = buckets["simple"][0] + buckets["reducibility"][0]
    classical_loc = buckets["simple"][1] + buckets["reducibility"][1]
    assert (len(visited), deductive_mods, buckets["data"][0], classical_mods) == (217, 24, 131, 62), (
        len(visited), deductive_mods, buckets["data"][0], classical_mods
    )
    lake_txt = (REPO_ROOT / "lakefile.toml").read_text(encoding="utf-8")
    assert "precompileModules" not in lake_txt, "lakefile.toml must not enable precompileModules!"
    assert 'name = "SimpleGraphPlanar"' in lake_txt, "lakefile.toml must declare SimpleGraphPlanar target!"

    # Verify all 64 PureCerts00..63 shards are 100% zero-snapshot and zero-hex
    pure_certs_bytes = 0
    for sh_idx in range(64):
        sh_path = TANGLES_DIR / f"PureCerts{sh_idx:02d}.lean"
        sh_raw = sh_path.read_text(encoding="utf-8")
        pure_certs_bytes += len(sh_raw.encode("utf-8"))
        assert "0x" not in sh_raw and "NTree" not in sh_raw, f"Snapshot/hex found in {sh_path.name}!"
    assert pure_certs_bytes < 120_000, f"Unexpected PureCerts total size: {pure_certs_bytes}"

    print(
        f"      PASS: {len(visited)} active cone modules ({total_loc:,} LOC) + {extra_scanned} audit/example modules scanned; "
        f"0 native_decide, 0 macros, 0 forbidden axioms/sorries/unsafe/extern/elab/ofReduceBool, 0 MinimalCounterexample."
    )
    print("            Strict 1-module vertex cut verified at ClassicalPlanarInterface.lean:")
    print(
        f"            • Layer-4 Deductive Proof & Bridges : {deductive_mods:2d} modules ({deductive_loc:6,d} LOC, {100*deductive_loc/total_loc:4.1f}%)"
    )
    print(
        f"                - Novel Specs & Main Theorems   : {buckets['novel'][0]:2d} modules ({buckets['novel'][1]:6,d} LOC, {100*buckets['novel'][1]/total_loc:4.1f}%)"
    )
    print(
        f"                - Soundness Bridges & Verifiers : {buckets['bridge'][0]:2d} modules ({buckets['bridge'][1]:6,d} LOC, {100*buckets['bridge'][1]/total_loc:4.1f}%)"
    )
    print(
        f"            • Layer-4 Certificate Data          : {buckets['data'][0]:2d} modules ({buckets['data'][1]:6,d} LOC, {100*buckets['data'][1]/total_loc:4.1f}%)"
    )
    print(
        f"            • Classical / Pre-Cut Infrastructure: {classical_mods:2d} modules ({classical_loc:6,d} LOC, {100*classical_loc/total_loc:4.1f}%)"
    )
    print(
        f"                - Reusable Planar/Spherical Map : {buckets['simple'][0]:2d} modules ({buckets['simple'][1]:6,d} LOC, {100*buckets['simple'][1]/total_loc:4.1f}%)"
    )
    print(
        f"                - Classical 4CT Reducibility    : {buckets['reducibility'][0]:2d} modules ({buckets['reducibility'][1]:6,d} LOC, {100*buckets['reducibility'][1]/total_loc:4.1f}%)"
    )
    return len(visited)


def canon_arc_code(n: int, cols: tuple[int, ...]) -> int:
    mp = [-1, -1, -1, -1]
    nxt = 0
    out = 0
    for i in range(n):
        c = cols[i]
        d = mp[c]
        if d == -1:
            d = nxt
            mp[c] = d
            nxt += 1
        out |= d << (2 * i)
    return out


ALL_PERMS4 = list(itertools.permutations(range(4)))
ARR2D_PAT = r"#\[(?:#\[[^\]]*\]\s*,?\s*)*\]"


def _parse_nat_list(s: str) -> list[int]:
    s = s.strip()
    if s.startswith("#["):
        s = s[2:-1]
    elif s.startswith("["):
        s = s[1:-1]
    return [int(x.strip()) for x in s.split(",") if x.strip()]


def _parse_adj2d(s: str) -> list[list[int]]:
    s = s.strip()
    if s == "#[]":
        return []
    parts = re.findall(r"#\[([^\[\]]*)\]", s[2:-1])
    return [[int(x.strip()) for x in p.split(",") if x.strip()] if p.strip() else [] for p in parts]


def _parse_pair_list(s: str) -> list[tuple[int, int]]:
    return [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", s)]


def _parse_pair_arr2d(s: str) -> list[list[tuple[int, int]]]:
    s = s.strip()
    if s == "#[]":
        return []
    return [_parse_pair_list(p) for p in re.findall(r"\[([^\[\]]*)\]", s[2:-1])]


def verify_seedk3_synthesis_all79() -> tuple[list[dict], list[dict], list[dict], str]:
    print("[2/4] Replaying single-triangle (`seedK3`) synthesis & edge-coverage audit across all 79 prime tangles...")
    data_txt = (TANGLES_DIR / "FastTangleData633.lean").read_text(encoding="utf-8")
    synth_txt = (TANGLES_DIR / "K3SynthExec.lean").read_text(encoding="utf-8")

    capsL: list[dict] = []
    capsR: list[dict] = []
    caps_by_name: dict[str, dict] = {}
    for m in re.finditer(
        rf'def (cap[LR]_\d+) : CapAtomSpec :=\s*\{{\s*idName := "([^"]+)",\s*nRing := (\d+),\s*mLocal := (\d+),\s*poleU := (\d+),\s*poleV := (\d+),\s*ringAdj := ({ARR2D_PAT})\s*,\s*intAdj := ({ARR2D_PAT})\s*,\s*canonTable := #\[(.*?)\]\s*\}}',
        data_txt,
        re.S,
    ):
        tag, name, nRing, mLocal, pU, pV, rAdj, iAdj, tbl_s = m.groups()
        exp_tbl = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", tbl_s)]
        entry = {
            "name": name,
            "nRing": int(nRing),
            "mLocal": int(mLocal),
            "poleU": int(pU),
            "poleV": int(pV),
            "ringAdj": _parse_adj2d(rAdj),
            "intAdj": _parse_adj2d(iAdj),
            "expTable": exp_tbl,
        }
        caps_by_name[name] = entry
        (capsL if tag.startswith("capL_") else capsR).append(entry)

    bimods: list[dict] = []
    bimods_by_name: dict[str, dict] = {}
    for m in re.finditer(
        rf'def (bimod_\d+) : BimodAtomSpec :=\s*\{{\s*idName := "([^"]+)",\s*nTop := (\d+),\s*nBot := (\d+),\s*mLocal := (\d+),\s*lu1 := (\d+),\s*lv1 := (\d+),\s*lu2 := (\d+),\s*lv2 := (\d+),\s*topAdj := ({ARR2D_PAT})\s*,\s*botAdj := ({ARR2D_PAT})\s*,\s*intAdj := ({ARR2D_PAT})\s*,\s*canonTable := #\[(.*?)\]\s*\}}',
        data_txt,
        re.S,
    ):
        _, name, nTop, nBot, mLocal, u1, v1, u2, v2, tAdj, bAdj, iAdj, tbl_s = m.groups()
        exp_tbl = [
            (int(k_s), [int(x.strip()) for x in row_s.split(",")])
            for k_s, row_s in re.findall(r"\((\d+),\s*#\[([^\]]+)\]\)", tbl_s)
        ]
        entry = {
            "name": name,
            "nTop": int(nTop),
            "nBot": int(nBot),
            "mLocal": int(mLocal),
            "lu1": int(u1),
            "lv1": int(v1),
            "lu2": int(u2),
            "lv2": int(v2),
            "topAdj": _parse_adj2d(tAdj),
            "botAdj": _parse_adj2d(bAdj),
            "intAdj": _parse_adj2d(iAdj),
            "expTable": exp_tbl,
        }
        bimods_by_name[name] = entry
        bimods.append(entry)

    assert (len(capsL), len(capsR), len(bimods)) == (6, 31, 42), (len(capsL), len(capsR), len(bimods))

    total_entries = 0
    spoke_gadgets = 0
    synthesized_names: set[str] = set()
    for m in re.finditer(r"def k3prog_([LMR]_\d+) : K3Prog :=(.*?)def ports_\1 : Array Nat := #\[([^\]]*)\]", synth_txt, re.S):
        name, body, ports_s = m.groups()
        ports = [int(x.strip()) for x in ports_s.split(",") if x.strip()]
        env: dict[str, tuple[list[dict[int, int]], set[int], set[int]]] = {}
        states: list[dict[int, int]] = []
        active_dom: set[int] = set()
        forgotten: set[int] = set()
        prog_edges: set[tuple[int, int]] = set()
        started_seed = False

        for line in body.strip().splitlines():
            line = line.strip()
            if not line:
                continue
            lm = re.match(r"let (\w+) := (.*)", line)
            var = lm.group(1) if lm else "_ret"
            expr = lm.group(2) if lm else line
            if "seedK3" in expr:
                u, v, w = map(int, re.findall(r"\d+", expr.split("seedK3")[1]))
                assert not started_seed and len({u, v, w}) == 3, f"Invalid seedK3 in {name}"
                started_seed = True
                cur = [{u: 0, v: 1, w: 2}]
                cur_dom = {u, v, w}
                cur_forg: set[int] = set()
                for a, b in ((u, v), (v, w), (u, w)):
                    if a < 1000 and b < 1000:
                        prog_edges.add((min(a, b), max(a, b)))
            elif "glueK3" in expr:
                parts = expr.split("glueK3")[1].strip().split()
                prev, prev_dom, prev_forg = env[parts[0]]
                a, b, w = map(int, parts[1:4])
                assert len({a, b, w}) == 3, f"Degenerate glueK3 triangle in {name}: {(a, b, w)}"
                assert not ({a, b, w} & prev_forg), f"Vertex reused after forgetVertex in {name}: {(a, b, w)} & {prev_forg}"
                for x, y in ((a, b), (b, w), (a, w)):
                    if x < 1000 and y < 1000:
                        prog_edges.add((min(x, y), max(x, y)))
                nxt = []
                for st in prev:
                    ca_opts = [st[a]] if a in st else [0, 1, 2, 3]
                    for ca in ca_opts:
                        st1 = st if a in st else {**st, a: ca}
                        cb_opts = [st1[b]] if b in st1 else [0, 1, 2, 3]
                        for cb in cb_opts:
                            if cb == ca:
                                continue
                            st2 = st1 if b in st1 else {**st1, b: cb}
                            cw_opts = [st2[w]] if w in st2 else [0, 1, 2, 3]
                            for cw in cw_opts:
                                if cw != ca and cw != cb:
                                    nxt.append(st2 if w in st2 else {**st2, w: cw})
                cur = nxt
                cur_dom = prev_dom | {a, b, w}
                cur_forg = set(prev_forg)
            elif "forgetVertex" in expr:
                parts = expr.split("forgetVertex")[1].strip().split()
                prev, prev_dom, prev_forg = env[parts[0]]
                h = int(parts[1])
                assert h in prev_dom and h not in prev_forg, f"Invalid forgetVertex {h} in {name}"
                if h >= 1000:
                    spoke_gadgets += 1
                seen = set()
                cur = []
                for st in prev:
                    st_p = {k: val for k, val in st.items() if k != h}
                    key = tuple(sorted(st_p.items()))
                    if key not in seen:
                        seen.add(key)
                        cur.append(st_p)
                cur_dom = prev_dom - {h}
                cur_forg = prev_forg | {h}
            else:
                raise AssertionError(f"Unknown K3Prog step in {name}: {expr}")
            env[var] = (cur, cur_dom, cur_forg)
            states, active_dom, forgotten = cur, cur_dom, cur_forg

        assert started_seed, f"{name} did not start from seedK3!"
        assert not (set(ports) & forgotten), f"Forgotten vertex appears in ports of {name}!"
        assert set(ports) <= active_dom, f"Unbound port in {name}: {set(ports) - active_dom}"
        synthesized_names.add(name)

        if name.startswith("L_") or name.startswith("R_"):
            spec = caps_by_name[name]
            nRing, mLocal, pU, pV = spec["nRing"], spec["mLocal"], spec["poleU"], spec["poleV"]
            rAdj, iAdj, exp_tbl = spec["ringAdj"], spec["intAdj"], spec["expTable"]
            assert len(ports) == 2 + nRing and ports[0] == pU and ports[1] == pV and pU != pV
            assert len(set(ports[2:])) == nRing and all(x >= mLocal for x in ports[2:])
            req = set()
            for a in range(mLocal):
                for t in rAdj[a]:
                    req.add((min(a, ports[2 + t]), max(a, ports[2 + t])))
                for b in iAdj[a]:
                    req.add((min(a, b), max(a, b)))
            arc_e = {(min(ports[2 + s], ports[2 + s + 1]), max(ports[2 + s], ports[2 + s + 1])) for s in range(nRing - 1)}
            assert req <= prog_edges <= (req | arc_e), f"Edge coverage mismatch on {name}"

            acc: dict[int, int] = {}
            for st in states:
                cu0, cv0 = st[ports[0]], st[ports[1]]
                rc0 = [st[ports[2 + s]] for s in range(nRing)]
                if any(rc0[s] == rc0[s + 1] for s in range(nRing - 1)):
                    continue
                for perm in ALL_PERMS4:
                    rc = tuple(perm[c] for c in rc0)
                    code = sum(rc[s] << (2 * s) for s in range(nRing))
                    if canon_arc_code(nRing, rc) == code:
                        bit = 1 << (4 * perm[cu0] + perm[cv0])
                        acc[code] = acc.get(code, 0) | bit
            got_tbl = sorted((k, v) for k, v in acc.items() if v != 0)
            assert got_tbl == exp_tbl, f"Table mismatch on {name}"
            spec["canonTable"] = dict(got_tbl)
            total_entries += len(got_tbl)
        else:
            spec = bimods_by_name[name]
            nTop, nBot, mLocal = spec["nTop"], spec["nBot"], spec["mLocal"]
            u1, v1, u2, v2 = spec["lu1"], spec["lv1"], spec["lu2"], spec["lv2"]
            tAdj, bAdj, iAdj, exp_tbl = spec["topAdj"], spec["botAdj"], spec["intAdj"], spec["expTable"]
            nTot = nTop + nBot
            assert len(ports) == 4 + nTot and ports[:4] == [u1, v1, u2, v2] and u1 != v1 and u2 != v2
            assert len(set(ports[4:])) == nTot and all(x >= mLocal for x in ports[4:])
            req = set()
            for a in range(mLocal):
                for t in tAdj[a]:
                    req.add((min(a, ports[4 + t]), max(a, ports[4 + t])))
                for t in bAdj[a]:
                    req.add((min(a, ports[4 + nTop + t]), max(a, ports[4 + nTop + t])))
                for b in iAdj[a]:
                    req.add((min(a, b), max(a, b)))
            arc_e = {(min(ports[4 + s], ports[4 + s + 1]), max(ports[4 + s], ports[4 + s + 1])) for s in range(nTop - 1)} | {
                (min(ports[4 + nTop + s], ports[4 + nTop + s + 1]), max(ports[4 + nTop + s], ports[4 + nTop + s + 1]))
                for s in range(nBot - 1)
            }
            assert req <= prog_edges <= (req | arc_e), f"Edge coverage mismatch on {name}"

            acc_b: dict[int, list[int]] = {}
            for st in states:
                c_poles = (st[ports[0]], st[ports[1]], st[ports[2]], st[ports[3]])
                rc0 = [st[ports[4 + s]] for s in range(nTot)]
                if any(rc0[s] == rc0[s + 1] for s in range(nTop - 1)) or any(
                    rc0[nTop + s] == rc0[nTop + s + 1] for s in range(nBot - 1)
                ):
                    continue
                for perm in ALL_PERMS4:
                    rc = tuple(perm[c] for c in rc0)
                    code = sum(rc[s] << (2 * s) for s in range(nTot))
                    if canon_arc_code(nTot, rc) == code:
                        p1 = 4 * perm[c_poles[0]] + perm[c_poles[1]]
                        p2 = 4 * perm[c_poles[2]] + perm[c_poles[3]]
                        row = acc_b.setdefault(code, [0] * 16)
                        row[p1] |= 1 << p2
            got_tbl_b = sorted((k, r) for k, r in acc_b.items() if any(x != 0 for x in r))
            assert got_tbl_b == exp_tbl, f"Table mismatch on {name}"
            spec["canonTable"] = dict(got_tbl_b)
            total_entries += len(got_tbl_b)

    assert len(synthesized_names) == 79 and total_entries == 17620

    # Also audit K3SynthMarked200.lean (4 wheel-sector bimodules + 200 marked C-quotients from seedK3)
    m200_txt = (TANGLES_DIR / "K3SynthMarked200.lean").read_text(encoding="utf-8")

    def eval_extended_k3prog(prog_name: str, body: str) -> tuple[list[dict[int, int]], set[int], set[int], set[tuple[int, int]]]:
        """Evaluates K3Prog bodies using only seedK3, glueK3, forgetVertex, seedEdge, and spokeGadgetFlex."""
        def eval_inline_ast(expr_s: str, env_map: dict):
            s = expr_s.strip()
            while s.startswith("(") and s.endswith(")"):
                depth_p = 0
                ok_wrap = True
                for idx_c, ch in enumerate(s):
                    if ch == "(":
                        depth_p += 1
                    elif ch == ")":
                        depth_p -= 1
                        if depth_p == 0 and idx_c < len(s) - 1:
                            ok_wrap = False
                            break
                if ok_wrap:
                    s = s[1:-1].strip()
                else:
                    break
            if s in env_map:
                return env_map[s]
            toks: list[str] = []
            cur_t: list[str] = []
            dp = 0
            for ch in s:
                if ch == "(":
                    dp += 1
                    cur_t.append(ch)
                elif ch == ")":
                    dp -= 1
                    cur_t.append(ch)
                elif ch.isspace() and dp == 0:
                    if cur_t:
                        toks.append("".join(cur_t))
                        cur_t = []
                else:
                    cur_t.append(ch)
            if cur_t:
                toks.append("".join(cur_t))
            op = toks[0].split(".")[-1]
            if op == "seedK3":
                u, v, w = int(toks[1]), int(toks[2]), int(toks[3])
                assert len({u, v, w}) == 3, f"Invalid seedK3 in {prog_name}"
                pe = {(min(x, y), max(x, y)) for x, y in ((u, v), (v, w), (u, w)) if x < 1000 and y < 1000}
                return [{u: 0, v: 1, w: 2}], {u, v, w}, set(), pe, True
            if op == "seedEdge":
                u, v, z = int(toks[1]), int(toks[2]), int(toks[3])
                assert z >= 1000 and u < 1000 and v < 1000 and u != v, f"Invalid seedEdge in {prog_name}"
                # seedEdge u v z := forgetVertex (seedK3 u v z) z
                return [{u: 0, v: 1}], {u, v}, {z}, {(min(u, v), max(u, v))}, True
            if op == "glueK3":
                prev_st, prev_dom, prev_forg, prev_e, ok_seed = eval_inline_ast(toks[1], env_map)
                a, b, w = int(toks[2]), int(toks[3]), int(toks[4])
                assert len({a, b, w}) == 3 and not ({a, b, w} & prev_forg), f"Invalid glueK3 in {prog_name}"
                ne = set(prev_e)
                for x, y in ((a, b), (b, w), (a, w)):
                    if x < 1000 and y < 1000:
                        ne.add((min(x, y), max(x, y)))
                nxt = []
                for st in prev_st:
                    ca_opts = [st[a]] if a in st else [0, 1, 2, 3]
                    for ca in ca_opts:
                        st1 = st if a in st else {**st, a: ca}
                        cb_opts = [st1[b]] if b in st1 else [0, 1, 2, 3]
                        for cb in cb_opts:
                            if cb == ca:
                                continue
                            st2 = st1 if b in st1 else {**st1, b: cb}
                            cw_opts = [st2[w]] if w in st2 else [0, 1, 2, 3]
                            for cw in cw_opts:
                                if cw != ca and cw != cb:
                                    nxt.append(st2 if w in st2 else {**st2, w: cw})
                return nxt, prev_dom | {a, b, w}, set(prev_forg), ne, ok_seed
            if op == "spokeGadgetFlex":
                a, b, x, w, z = int(toks[2]), int(toks[3]), int(toks[4]), int(toks[5]), int(toks[6])
                assert z >= 1000 and x in (a, b) and a != b and x != w
                # spokeGadgetFlex p a b x w z := forgetVertex (glueK3 (glueK3 p a b z) x z w) z
                g1 = f"(.glueK3 {toks[1]} {a} {b} {z})"
                g2 = f"(.glueK3 {g1} {x} {z} {w})"
                st2, dom2, forg2, _, ok_seed = eval_inline_ast(f"(.forgetVertex {g2} {z})", env_map)
                _, _, _, base_e, _ = eval_inline_ast(toks[1], env_map)
                ne = set(base_e) | {(min(a, b), max(a, b)), (min(x, w), max(x, w))}
                return st2, dom2, forg2, ne, ok_seed
            if op == "forgetVertex":
                prev_st, prev_dom, prev_forg, prev_e, ok_seed = eval_inline_ast(toks[1], env_map)
                h = int(toks[2])
                assert h in prev_dom and h not in prev_forg, f"Invalid forgetVertex {h} in {prog_name}"
                seen_k = set()
                cur_l = []
                for st in prev_st:
                    st_p = {k: val for k, val in st.items() if k != h}
                    key = tuple(sorted(st_p.items()))
                    if key not in seen_k:
                        seen_k.add(key)
                        cur_l.append(st_p)
                return cur_l, prev_dom - {h}, prev_forg | {h}, set(prev_e), ok_seed
            raise AssertionError(f"Unknown K3Prog op '{op}' in {prog_name}: {s}")

        env_m: dict = {}
        last_val = None
        for raw_ln in body.strip().splitlines():
            ln = raw_ln.strip()
            if not ln:
                continue
            lm = re.match(r"let (\w+) := (.*)", ln)
            if lm:
                env_m[lm.group(1)] = eval_inline_ast(lm.group(2), env_m)
                last_val = env_m[lm.group(1)]
            else:
                last_val = eval_inline_ast(ln, env_m)
        assert last_val is not None and last_val[4], f"{prog_name} did not originate at seedK3!"
        return last_val[0], last_val[1], last_val[2], last_val[3]

    def orient_cap_raw(C: dict, tau: bool) -> dict:
        if not tau:
            return C
        nR = C["nRing"]
        return {**C, "poleU": C["poleV"], "poleV": C["poleU"], "ringAdj": [[nR - 1 - r for r in s] for s in C["ringAdj"]]}

    def orient_bimod_raw(M: dict, tau: bool) -> dict:
        if not tau:
            return M
        nT, nB = M["nTop"], M["nBot"]
        return {
            **M,
            "nTop": nB,
            "nBot": nT,
            "lu1": M["lv1"],
            "lv1": M["lu1"],
            "lu2": M["lv2"],
            "lv2": M["lu2"],
            "topAdj": [[nB - 1 - r for r in s] for s in M["botAdj"]],
            "botAdj": [[nT - 1 - r for r in s] for s in M["topAdj"]],
        }

    wprog_exprs = {
        int(m.group(1)): m.group(2).strip()
        for m in re.finditer(r"def k3prog_W_(\d+) : K3Prog := ([^\n]+)", m200_txt)
    }
    wpts_map = {
        int(m.group(1)): [int(x.strip()) for x in m.group(2).split(",") if x.strip()]
        for m in re.finditer(r"\(wheelBimod_(\d+),\s*\[([^\]]*)\],\s*k3prog_W_\1\)", m200_txt)
    }
    assert sorted(wprog_exprs.keys()) == [0, 1, 2, 3] and sorted(wpts_map.keys()) == [0, 1, 2, 3]

    wheel_bimods: list[dict] = []
    for wm in re.finditer(
        rf'def wheelBimod_(\d+) : BimodAtomSpec :=\s*\{{\s*idName := "([^"]+)",\s*nTop := (\d+),\s*nBot := (\d+),\s*mLocal := (\d+),\s*lu1 := (\d+),\s*lv1 := (\d+),\s*lu2 := (\d+),\s*lv2 := (\d+),\s*topAdj := ({ARR2D_PAT})\s*,\s*botAdj := ({ARR2D_PAT})\s*,\s*intAdj := ({ARR2D_PAT})\s*,\s*canonTable := #\[(.*?)\]\s*\}}',
        m200_txt,
        re.S,
    ):
        widx_s, wname, nTop_s, nBot_s, mLocal_s, u1_s, v1_s, u2_s, v2_s, tAdj_s, bAdj_s, iAdj_s, tbl_s = wm.groups()
        widx = int(widx_s)
        nTop_w, nBot_w, mLocal_w = int(nTop_s), int(nBot_s), int(mLocal_s)
        u1_w, v1_w, u2_w, v2_w = int(u1_s), int(v1_s), int(u2_s), int(v2_s)
        tAdj_w, bAdj_w, iAdj_w = _parse_adj2d(tAdj_s), _parse_adj2d(bAdj_s), _parse_adj2d(iAdj_s)
        exp_tbl_w = [
            (int(k_s), [int(x.strip()) for x in row_s.split(",")])
            for k_s, row_s in re.findall(r"\((\d+),\s*#\[([^\]]+)\]\)", tbl_s)
        ]
        wpts = wpts_map[widx]
        w_states, w_dom, w_forg, w_edges = eval_extended_k3prog(f"k3prog_W_{widx}", wprog_exprs[widx])
        assert not ({x for x in wpts} & w_forg) and set(wpts) <= w_dom
        req_w = set()
        for a in range(mLocal_w):
            for t in tAdj_w[a]:
                req_w.add((min(a, 3 + t), max(a, 3 + t)))
            for b in iAdj_w[a]:
                req_w.add((min(a, b), max(a, b)))
        arc_ew = {(3 + s, 3 + s + 1) for s in range(max(0, nTop_w - 1))}
        assert req_w <= w_edges <= (req_w | arc_ew), f"Wheel edge coverage mismatch on {wname}"
        acc_w: dict[int, list[int]] = {}
        for st in w_states:
            for perm in ALL_PERMS4:
                rc = tuple(perm[st[wpts[4 + s]]] for s in range(nTop_w)) if nTop_w > 0 else ()
                if any(rc[s] == rc[s + 1] for s in range(max(0, nTop_w - 1))):
                    continue
                code_w = sum(rc[s] << (2 * s) for s in range(nTop_w))
                if nTop_w == 0 or canon_arc_code(nTop_w, rc) == code_w:
                    p1 = 4 * perm[st[wpts[0]]] + perm[st[wpts[1]]]
                    p2 = 4 * perm[st[wpts[2]]] + perm[st[wpts[3]]]
                    if p1 // 4 != p1 % 4 and p2 // 4 != p2 % 4:
                        row = acc_w.setdefault(code_w, [0] * 16)
                        row[p1] |= 1 << p2
        got_tbl_w = sorted((k, r) for k, r in acc_w.items() if any(x != 0 for x in r))
        assert got_tbl_w == exp_tbl_w, f"Wheel canonTable mismatch on {wname}"
        wheel_bimods.append({
            "name": wname,
            "nTop": nTop_w,
            "nBot": nBot_w,
            "mLocal": mLocal_w,
            "lu1": u1_w,
            "lv1": v1_w,
            "lu2": u2_w,
            "lv2": v2_w,
            "topAdj": tAdj_w,
            "botAdj": bAdj_w,
            "intAdj": iAdj_w,
            "canonTable": dict(got_tbl_w),
        })
    assert len(wheel_bimods) == 4

    mprog_bodies: dict[tuple[str, int], str] = {}
    for pm in re.finditer(r"private def (mCapL|mCapR|mBimod)_prog_(\d+) : K3Prog :=(.*?)(?=\nprivate def )", m200_txt, re.S):
        mprog_bodies[(pm.group(1), int(pm.group(2)))] = pm.group(3)
    assert len(mprog_bodies) == 200

    mcapL_synth: dict[tuple, dict[int, int]] = {}
    mcapR_synth: dict[tuple, dict[int, int]] = {}
    mbimod_synth: dict[tuple, dict[tuple[int, int], tuple[int, ...]]] = {}

    for cm in re.finditer(
        r"private def mCap([LR])_(\d+) : MarkedCapK3Spec :=\s*\{\s*atomIdx := (\d+),\s*tau := (true|false),\s*eqR := (\[[^\]]*\]),\s*eqI := (\[[^\]]*\]),\s*nQ := (\d+),\s*qMap := (#\[[^\]]*\]),\s*repMap := (#\[[^\]]*\])",
        m200_txt,
        re.S,
    ):
        side, idx_s, aidx_s, tau_s, eqR_s, eqI_s, nQ_s, qMap_s, repMap_s = cm.groups()
        idx_m, aidx, tau = int(idx_s), int(aidx_s), (tau_s == "true")
        eqR, eqI = _parse_pair_list(eqR_s), _parse_pair_list(eqI_s)
        nQ = int(nQ_s)
        qMap, repMap = _parse_nat_list(qMap_s), _parse_nat_list(repMap_s)
        Co = orient_cap_raw((capsL if side == "L" else capsR)[aidx], tau)
        m_loc, nR, pU, pV = Co["mLocal"], Co["nRing"], Co["poleU"], Co["poleV"]
        assert len(qMap) == m_loc + nR and len(repMap) == nQ
        assert all(0 <= q < nQ for q in qMap) and all(qMap[repMap[q]] == q for q in range(nQ))
        for t, x in eqR:
            assert qMap[m_loc + t] == qMap[x]
        for y, x in eqI:
            assert qMap[y] == qMap[x]
        m_states, m_dom, m_forg, m_edges = eval_extended_k3prog(f"mCap{side}_prog_{idx_m}", mprog_bodies[(f"mCap{side}", idx_m)])
        port_qs = [qMap[pU], qMap[pV]] + [qMap[m_loc + s] for s in range(nR)]
        assert not (set(port_qs) & m_forg) and set(range(nQ)) <= (set(port_qs) | m_forg)
        req_q = set()
        eqR_set, eqI_sym = set(eqR), set(eqI) | {(b, a) for a, b in eqI}
        for x in range(m_loc):
            for t in Co["ringAdj"][x]:
                if (t, x) not in eqR_set:
                    u_q, v_q = qMap[x], qMap[m_loc + t]
                    assert u_q != v_q
                    req_q.add((min(u_q, v_q), max(u_q, v_q)))
            for y in Co["intAdj"][x]:
                if y < x and (y, x) not in eqI_sym:
                    u_q, v_q = qMap[y], qMap[x]
                    assert u_q != v_q
                    req_q.add((min(u_q, v_q), max(u_q, v_q)))
        arc_eq = {(min(qMap[m_loc + s], qMap[m_loc + s + 1]), max(qMap[m_loc + s], qMap[m_loc + s + 1])) for s in range(max(0, nR - 1)) if qMap[m_loc + s] != qMap[m_loc + s + 1]}
        assert req_q <= m_edges <= (req_q | arc_eq), f"Marked cap edge coverage mismatch on mCap{side}_{idx_m}"
        tbl_mc: dict[int, int] = {}
        for st in m_states:
            for perm in ALL_PERMS4:
                rc = [perm[st[qMap[m_loc + s]]] for s in range(nR)]
                if any(rc[s] == rc[s + 1] for s in range(max(0, nR - 1))):
                    continue
                ac = sum(rc[s] << (2 * s) for s in range(nR))
                cu, cv = perm[st[qMap[pU]]], perm[st[qMap[pV]]]
                tbl_mc[ac] = tbl_mc.get(ac, 0) | (1 << (4 * cu + cv))
        key = (aidx, tau, tuple(eqR), tuple(eqI))
        (mcapL_synth if side == "L" else mcapR_synth)[key] = tbl_mc

    for bm in re.finditer(
        r"private def mBimod_(\d+) : MarkedBimodK3Spec :=\s*\{\s*atomIdx := (\d+),\s*tau := (true|false),\s*eqT := (\[[^\]]*\]),\s*eqB := (\[[^\]]*\]),\s*eqI := (\[[^\]]*\]),\s*nQ := (\d+),\s*qMap := (#\[[^\]]*\]),\s*repMap := (#\[[^\]]*\])",
        m200_txt,
        re.S,
    ):
        idx_s, aidx_s, tau_s, eqT_s, eqB_s, eqI_s, nQ_s, qMap_s, repMap_s = bm.groups()
        idx_m, aidx, tau = int(idx_s), int(aidx_s), (tau_s == "true")
        eqT, eqB, eqI = _parse_pair_list(eqT_s), _parse_pair_list(eqB_s), _parse_pair_list(eqI_s)
        nQ = int(nQ_s)
        qMap, repMap = _parse_nat_list(qMap_s), _parse_nat_list(repMap_s)
        Mo = orient_bimod_raw(bimods[aidx], tau)
        m_loc, nT, nB = Mo["mLocal"], Mo["nTop"], Mo["nBot"]
        u1, v1, u2, v2 = Mo["lu1"], Mo["lv1"], Mo["lu2"], Mo["lv2"]
        assert len(qMap) == m_loc + nT + nB and len(repMap) == nQ
        assert all(0 <= q < nQ for q in qMap) and all(qMap[repMap[q]] == q for q in range(nQ))
        for t, x in eqT:
            assert qMap[m_loc + t] == qMap[x]
        for t, x in eqB:
            assert qMap[m_loc + nT + t] == qMap[x]
        for y, x in eqI:
            assert qMap[y] == qMap[x]
        m_states, m_dom, m_forg, m_edges = eval_extended_k3prog(f"mBimod_prog_{idx_m}", mprog_bodies[("mBimod", idx_m)])
        port_qs = [qMap[u1], qMap[v1], qMap[u2], qMap[v2]] + [qMap[m_loc + s] for s in range(nT + nB)]
        assert not (set(port_qs) & m_forg) and set(range(nQ)) <= (set(port_qs) | m_forg)
        req_q = set()
        eqT_set, eqB_set = set(eqT), set(eqB)
        eqI_sym = set(eqI) | {(b, a) for a, b in eqI}
        for x in range(m_loc):
            for t in Mo["topAdj"][x]:
                if (t, x) not in eqT_set:
                    u_q, v_q = qMap[x], qMap[m_loc + t]
                    assert u_q != v_q
                    req_q.add((min(u_q, v_q), max(u_q, v_q)))
            for t in Mo["botAdj"][x]:
                if (t, x) not in eqB_set:
                    u_q, v_q = qMap[x], qMap[m_loc + nT + t]
                    assert u_q != v_q
                    req_q.add((min(u_q, v_q), max(u_q, v_q)))
            for y in Mo["intAdj"][x]:
                if y < x and (y, x) not in eqI_sym:
                    u_q, v_q = qMap[y], qMap[x]
                    assert u_q != v_q
                    req_q.add((min(u_q, v_q), max(u_q, v_q)))
        arc_eq = {
            (min(qMap[m_loc + s], qMap[m_loc + s + 1]), max(qMap[m_loc + s], qMap[m_loc + s + 1]))
            for s in range(max(0, nT - 1))
            if qMap[m_loc + s] != qMap[m_loc + s + 1]
        } | {
            (min(qMap[m_loc + nT + s], qMap[m_loc + nT + s + 1]), max(qMap[m_loc + nT + s], qMap[m_loc + nT + s + 1]))
            for s in range(max(0, nB - 1))
            if qMap[m_loc + nT + s] != qMap[m_loc + nT + s + 1]
        }
        assert req_q <= m_edges <= (req_q | arc_eq), f"Marked bimod edge coverage mismatch on mBimod_{idx_m}"
        tbl_mb: dict[tuple[int, int], list[int]] = {}
        for st in m_states:
            for perm in ALL_PERMS4:
                tc = [perm[st[qMap[m_loc + s]]] for s in range(nT)]
                bc = [perm[st[qMap[m_loc + nT + s]]] for s in range(nB)]
                if any(tc[s] == tc[s + 1] for s in range(max(0, nT - 1))) or any(bc[s] == bc[s + 1] for s in range(max(0, nB - 1))):
                    continue
                top_c = sum(tc[s] << (2 * s) for s in range(nT))
                bot_c = sum(bc[s] << (2 * s) for s in range(nB))
                p1 = 4 * perm[st[qMap[u1]]] + perm[st[qMap[v1]]]
                p2 = 4 * perm[st[qMap[u2]]] + perm[st[qMap[v2]]]
                row = tbl_mb.setdefault((top_c, bot_c), [0] * 16)
                row[p1] |= 1 << p2
        key = (aidx, tau, tuple(eqT), tuple(eqB), tuple(eqI))
        mbimod_synth[key] = {k_pair: tuple(r_arr) for k_pair, r_arr in tbl_mb.items()}

    assert (len(mcapL_synth), len(mbimod_synth), len(mcapR_synth)) == (17, 144, 39)

    print(
        f"      PASS: All 79/79 prime tangles ({total_entries:,} canonical entries, {spoke_gadgets} spoke gadgets), "
        f"4/4 wheel-sector bimodules, and 200/200 marked C-quotients (17L + 144M + 39R) synthesized from `seedK3`!"
    )
    return capsL, bimods, capsR, wheel_bimods, (mcapL_synth, mbimod_synth, mcapR_synth), data_txt


def verify_all633_reducible_configs(
    capsL: list[dict],
    bimods: list[dict],
    capsR: list[dict],
    wheel_bimods: list[dict],
    mdict200_synth: tuple[dict[tuple, dict[int, int]], dict[tuple, dict[tuple[int, int], tuple[int, ...]]], dict[tuple, dict[int, int]]],
    data_txt: str,
) -> None:
    print("[3/4] Verifying all 633 reducible configurations (bijection, Gauss-Bonnet, word embeds, CF/CM safety, & Kempe closure)...")
    t0 = time.time()
    reg_txt = (TANGLES_DIR / "FastTangleRegistry633.lean").read_text(encoding="utf-8")
    ddata_txt = (DISC_DIR / "DischargingData633.lean").read_text(encoding="utf-8")
    rots_txt = (DISC_DIR / "RotSpecs633.lean").read_text(encoding="utf-8")

    # Enforce zero hex obfuscation in DischargingData633 and RotSpecs633
    assert "rules281Hex" not in ddata_txt and "activeCfgs586Hex" not in ddata_txt and "activeCfgs633Hex" not in ddata_txt
    assert "rotSpecs586Hex" not in rots_txt and "rotSpecs633Hex" not in rots_txt and "decodeRotSpecsHex" not in rots_txt
    assert "def rotSpecs633 : List (ℕ × RawRot) :=" in rots_txt and "DischargingExec.rsst633Configs" in rots_txt

    cfs: dict[int, dict] = {}
    words: dict[int, dict] = {}
    bwords: dict[int, dict] = {}
    mss: dict[int, dict] = {}
    eqRs: dict[int, list[tuple[int, int]]] = {}
    eqIs: dict[int, list[tuple[int, int]]] = {}
    lbls: dict[int, list[int]] = {}

    for line in data_txt.splitlines():
        if line.startswith("def cf_"):
            m = re.match(
                rf'def cf_(\d+) : Conf := \{{ name := "([^"]+)", r := (\d+), m := (\d+), ringAdj := ({ARR2D_PAT}), intAdj := ({ARR2D_PAT})',
                line,
            )
            assert m is not None, line
            cfs[int(m.group(1))] = {
                "name": m.group(2),
                "r": int(m.group(3)),
                "m": int(m.group(4)),
                "ringAdj": _parse_adj2d(m.group(5)),
                "intAdj": _parse_adj2d(m.group(6)),
            }
        elif line.startswith("def word_"):
            m = re.match(
                rf'def word_(\d+) : GluingWordSpec := \{{ lIdx := (\d+), lTau := (true|false), mids := #\[([^\]]*)\], rIdx := (\d+), rTau := (true|false), emb := \{{ lRingMap := (#\[[^\]]*\]), lIntMap := (#\[[^\]]*\]), mTopMaps := ({ARR2D_PAT}), mBotMaps := ({ARR2D_PAT}), mIntMaps := ({ARR2D_PAT}), rRingMap := (#\[[^\]]*\]), rIntMap := (#\[[^\]]*\]), polePairs := #\[([^\]]*)\], owner := #\[([^\]]*)\] \}} \}}',
                line,
            )
            assert m is not None, line
            mids = [(int(a), b == "true") for a, b in re.findall(r"\((\d+),\s*(true|false)\)", m.group(4))]
            words[int(m.group(1))] = {
                "lIdx": int(m.group(2)),
                "lTau": m.group(3) == "true",
                "mids": mids,
                "rIdx": int(m.group(5)),
                "rTau": m.group(6) == "true",
                "lRingMap": _parse_nat_list(m.group(7)),
                "lIntMap": _parse_nat_list(m.group(8)),
                "mTopMaps": _parse_adj2d(m.group(9)),
                "mBotMaps": _parse_adj2d(m.group(10)),
                "mIntMaps": _parse_adj2d(m.group(11)),
                "rRingMap": _parse_nat_list(m.group(12)),
                "rIntMap": _parse_nat_list(m.group(13)),
                "polePairs": _parse_pair_list(m.group(14)),
                "owner": _parse_pair_list(m.group(15)),
            }
        elif line.startswith("def bword_"):
            m = re.match(
                r'def bword_(\d+) : BowtieWordSpec := \{ rIdx1 := (\d+), tau1 := (true|false), rIdx2 := (\d+), tau2 := (true|false), rRingMap1 := (#\[[^\]]*\]), rIntMap1 := (#\[[^\]]*\]), rRingMap2 := (#\[[^\]]*\]), rIntMap2 := (#\[[^\]]*\]), pinchGlobal := (\d+), owner := #\[([^\]]*)\] \}',
                line,
            )
            assert m is not None, line
            bwords[int(m.group(1))] = {
                "rIdx1": int(m.group(2)),
                "tau1": m.group(3) == "true",
                "rIdx2": int(m.group(4)),
                "tau2": m.group(5) == "true",
                "rRingMap1": _parse_nat_list(m.group(6)),
                "rIntMap1": _parse_nat_list(m.group(7)),
                "rRingMap2": _parse_nat_list(m.group(8)),
                "rIntMap2": _parse_nat_list(m.group(9)),
                "pinchGlobal": int(m.group(10)),
                "owner": _parse_pair_list(m.group(11)),
            }
        elif line.startswith("def ms_"):
            m = re.match(
                r'def ms_(\d+) : MarkedSlotArgs := \{ lEqR := (\[[^\]]*\]), lEqI := (\[[^\]]*\]), mEqT := (#\[.*?\]), mEqB := (#\[.*?\]), mEqI := (#\[.*?\]), rEqR := (\[[^\]]*\]), rEqI := (\[[^\]]*\]) \}',
                line,
            )
            assert m is not None, line
            mss[int(m.group(1))] = {
                "lEqR": _parse_pair_list(m.group(2)),
                "lEqI": _parse_pair_list(m.group(3)),
                "mEqT": _parse_pair_arr2d(m.group(4)),
                "mEqB": _parse_pair_arr2d(m.group(5)),
                "mEqI": _parse_pair_arr2d(m.group(6)),
                "rEqR": _parse_pair_list(m.group(7)),
                "rEqI": _parse_pair_list(m.group(8)),
            }
        elif line.startswith("def eqR_"):
            m = re.match(r"def eqR_(\d+) : List \(Nat × Nat\) := (\[.*\])", line)
            assert m is not None
            eqRs[int(m.group(1))] = _parse_pair_list(m.group(2))
        elif line.startswith("def eqI_"):
            m = re.match(r"def eqI_(\d+) : List \(Nat × Nat\) := (\[.*\])", line)
            assert m is not None
            eqIs[int(m.group(1))] = _parse_pair_list(m.group(2))
        elif line.startswith("def lbl_"):
            m = re.match(r"def lbl_(\d+) : List Nat := (\[.*\])", line)
            assert m is not None
            lbls[int(m.group(1))] = _parse_nat_list(m.group(2))

    assert (len(cfs), len(words), len(bwords), len(mss)) == (633, 621, 6, 384)

    # Parse DischargingData633.rsst633Configs (= rotSpecs633)
    rsst_cfgs: dict[int, tuple[int, int, list[int], list[list[tuple[bool, int]]]]] = {}
    for m in re.finditer(r"mkCfg\s+(\d+)\s+(\d+)\s+#\[(.*)\]", ddata_txt):
        cid, ring, inner = int(m.group(1)), int(m.group(2)), m.group(3)
        rows = []
        for rm in re.finditer(r"#\[([^\[\]]*)\]", inner):
            entries = []
            for tok in rm.group(1).split(","):
                t = tok.strip()
                if t:
                    kind_s, val_s = t.split()
                    entries.append((kind_s == "R", int(val_s)))
            rows.append(entries)
        rsst_cfgs[cid] = (ring, len(rows), [len(r) for r in rows], rows)
    assert len(rsst_cfgs) == 633

    # Parse FastTangleRegistry633
    entry_kind: dict[int, str] = {}
    for m in re.finditer(
        r"def fastEntry_(\d+) : \w+ := mk(?:Fast|Pure)(LinearDEntry|BowtieDEntry|TraceDEntry|LinearCEntryF|LinearCEntryM) \1\b",
        reg_txt,
    ):
        entry_kind[int(m.group(1))] = m.group(2)
    assert len(entry_kind) == 633

    # Parse 6 cyclic wheel trace words `tword_11..240` from PureTangleKempe.lean
    ptk_txt = (TANGLES_DIR / "PureTangleKempe.lean").read_text(encoding="utf-8")
    assert "confDfs" not in ptk_txt and "evalConfG0" not in ptk_txt and "NTree" not in ptk_txt
    twords: dict[int, dict] = {}
    for tm in re.finditer(
        r"def tword_(\d+) : TraceWordSpec :=\s*\{\s*steps := #\[(.*?)\],\s*owner := #\[(.*?)\]\s*\}",
        ptk_txt,
        re.S,
    ):
        tcid = int(tm.group(1))
        tsteps = [
            (int(bi), _parse_nat_list(tmap), _parse_nat_list(imap))
            for bi, tmap, imap in re.findall(r"⟨(\d+),\s*(#\[[^\]]*\]),\s*(#\[[^\]]*\])⟩", tm.group(2))
        ]
        twords[tcid] = {"steps": tsteps, "owner": _parse_pair_list(tm.group(3))}
    assert sorted(twords.keys()) == [11, 20, 99, 104, 108, 240]

    sec633 = reg_txt.split("def fastTangleRegistry633 : TangleEngine.TangleRegistry where")[1]
    reg_D = [int(x) for x in re.findall(r"fastEntry_(\d+)", sec633.split("C :=")[0])]
    reg_C = [int(x) for x in re.findall(r"fastEntry_(\d+)", sec633.split("C :=")[1].split("CF :=")[0])]
    reg_CF = [int(x) for x in re.findall(r"fastEntry_(\d+)", sec633.split("CF :=")[1].split("CM :=")[0])]
    reg_CM = [int(x) for x in re.findall(r"fastEntry_(\d+)", sec633.split("CM :=")[1].split("theorem ")[0])]
    assert (len(reg_D), len(reg_C), len(reg_CF), len(reg_CM)) == (249, 0, 333, 51)
    assert sorted(reg_D + reg_CF + reg_CM) == list(range(633))

    def orient_cap(C: dict, tau: bool) -> dict:
        if not tau:
            return C
        nR = C["nRing"]
        return {**C, "poleU": C["poleV"], "poleV": C["poleU"], "ringAdj": [[nR - 1 - r for r in s] for s in C["ringAdj"]]}

    def orient_bimod(M: dict, tau: bool) -> dict:
        if not tau:
            return M
        nT, nB = M["nTop"], M["nBot"]
        return {
            **M,
            "nTop": nB,
            "nBot": nT,
            "lu1": M["lv1"],
            "lv1": M["lu1"],
            "lu2": M["lv2"],
            "lv2": M["lu2"],
            "topAdj": [[nB - 1 - r for r in s] for s in M["botAdj"]],
            "botAdj": [[nT - 1 - r for r in s] for s in M["topAdj"]],
        }

    def check_sym_loop_rr(cf: dict, need_rr: bool) -> None:
        r, m, rA, iA = cf["r"], cf["m"], cf["ringAdj"], cf["intAdj"]
        assert 2 <= r <= 19
        for a in range(m):
            assert a not in iA[a]
            for b in iA[a]:
                assert 0 <= b < m and a in iA[b]
            if need_rr:
                assert all(0 <= t < r for t in rA[a])

    def check_rot_full_ok_and_match(cf: dict, ring: int, m_int: int, deg: list[int], rows: list[list[tuple[bool, int]]]) -> None:
        """Verifies `VerifiedRot633.checkActiveCfgsMatch` AND `rotFullOK` (including `ringFanOK`)."""
        r, m, rA, iA = cf["r"], cf["m"], cf["ringAdj"], cf["intAdj"]
        assert r == ring and m == m_int and r > 0 and m > 0 and len(rows) == m
        for a in range(m):
            ra = rows[a]
            assert len(ra) == deg[a] > 0
            # Exact projection match (`RotSpecs633.toActiveCfg` == `DischargingData633.activeCfgs633`)
            int_proj = [v for is_r, v in ra if not is_r]
            ring_proj = [v for is_r, v in ra if is_r]
            assert len(int_proj) == len(set(int_proj)) and set(iA[a]) == set(int_proj)
            assert len(ring_proj) == len(set(ring_proj)) and all(0 <= t < r for t in rA[a]) and set(rA[a]) == set(ring_proj)
            g = len(ra)
            for k in range(g):
                isr1, v1 = ra[(k + 1) % g]
                isr0, v0 = ra[k]
                if not isr1 and isr0:
                    assert v0 in rA[v1]
        for t in range(r):
            tp1, tp2 = (t + 1) % r, (t + 2) % r
            a0 = None
            for a in range(m):
                ra = rows[a]
                g = len(ra)
                if any(ra[k] == (True, t) and ra[(k + 1) % g] == (True, tp1) for k in range(g)):
                    a0 = a
                    break
            assert a0 is not None
            cur = a0
            ok_fan = False
            for _ in range(m + 1):
                ra = rows[cur]
                idx = next((k for k, s in enumerate(ra) if s == (True, tp1)), None)
                assert idx is not None
                isr_n, vn = ra[(idx + 1) % len(ra)]
                if isr_n:
                    ok_fan = vn == tp2
                    break
                cur = vn
            assert ok_fan

    def build_cand_paths(cf: dict, max_len: int) -> list[list[int]]:
        m, iA = cf["m"], cf["intAdj"]
        p1 = [[c] for c in range(m)]
        p2 = [p + [x] for p in p1 for x in iA[p[-1]]]
        p3 = [p + [x] for p in p2 for x in iA[p[-1]]]
        return (p2 + p3) if max_len == 3 else (p2 + p3 + [p + [x] for p in p3 for x in iA[p[-1]]])

    def excl_b(cf: dict, p: int, q: int) -> bool:
        r, m, rA, iA = cf["r"], cf["m"], cf["ringAdj"], cf["intAdj"]
        if q == (p + 1) % r or p == (q + 1) % r:
            return True
        return any(p in rA[c] and (q in rA[c] or any(a < m and q in rA[a] for a in iA[c])) for c in range(m))

    def cyc_cert_b(cf: dict, p: int, q: int, path: list[int], j: int, max_len: int) -> bool:
        k = len(path)
        if not (2 <= k <= max_len) or len(set(path)) != k or not (j + 1 < k):
            return False
        m, rA, iA = cf["m"], cf["ringAdj"], cf["intAdj"]
        if not all(i < m for i in path) or p not in rA[path[0]] or q not in rA[path[-1]]:
            return False
        if not all(path[i + 1] in iA[path[i]] for i in range(k - 1)):
            return False
        uj, uj1 = path[j], path[j + 1]
        if any(s in rA[uj1] for s in rA[uj]):
            return False
        for e in iA[uj]:
            if e in iA[uj1]:
                if e in path or (k == max_len and not any(f < m and f not in path for f in iA[e])):
                    return False
        return True

    def check_admissible_and_safety(cid: int, cf: dict, rows: list[list[tuple[bool, int]]], is_cf: bool) -> None:
        eqR, eqI, lbl = eqRs[cid], eqIs[cid], lbls[cid]
        r, m, rA, iA = cf["r"], cf["m"], cf["ringAdj"], cf["intAdj"]
        eqR_set, eqI_sym = set(eqR), set(eqI) | {(b, a) for a, b in eqI}
        assert 1 <= len(eqR) + len(eqI) <= 4 and len(lbl) == m + r
        assert all(a < m and t in rA[a] for t, a in eqR)
        assert all(a < m and b < m and a in iA[b] for a, b in eqI)
        for a in range(m):
            for t in rA[a]:
                assert t < r and ((lbl[a] == lbl[m + t]) if (t, a) in eqR_set else (lbl[a] != lbl[m + t]))
            for b in iA[a]:
                assert b < m and ((lbl[a] == lbl[b]) if (a, b) in eqI_sym else (lbl[a] != lbl[b]))
        if is_cf:
            assert len(set(lbl[m : m + r])) == r
        touched = {t for t, _ in eqR}
        cand4: list[list[int]] | None = None

        def cyc_ex(s: int, t: int) -> bool:
            nonlocal cand4
            if cand4 is None:
                cand4 = build_cand_paths(cf, 4)
            return any(cyc_cert_b(cf, s, t, path, j, 4) for path in cand4 for j in range(3))

        for a in range(m):
            for s in rA[a]:
                if (s, a) not in eqR_set:
                    for t in touched:
                        if lbl[m + t] == lbl[a] and s != t:
                            assert excl_b(cf, s, t) or cyc_ex(s, t)
            for b in iA[a]:
                if (a, b) not in eqI_sym:
                    for t in touched:
                        if lbl[m + t] == lbl[a]:
                            for tp in touched:
                                if lbl[m + tp] == lbl[b] and t != tp:
                                    assert excl_b(cf, t, tp) or cyc_ex(t, tp)
        if not is_cf:
            for s in touched:
                for t in touched:
                    if lbl[m + s] != lbl[m + t]:
                        assert excl_b(cf, s, t) or cyc_ex(s, t)
            cand3 = build_cand_paths(cf, 3)

            def slot_safe(c: int, t: int, slot: tuple[bool, int]) -> bool:
                is_r, p = slot
                return True if not is_r else (p != t and p in rA[c] and p < r)

            def chord_b_pair(s: int, t: int) -> bool:
                for c in range(m):
                    if t in rA[c]:
                        rc = rows[c]
                        gc = len(rc)
                        if any(
                            sl == (True, s) and slot_safe(c, t, rc[(j + 1) % gc]) and slot_safe(c, t, rc[(j - 1) % gc])
                            for j, sl in enumerate(rc)
                        ):
                            return True
                return False

            for s in touched:
                for t in touched:
                    if s != t and lbl[m + s] == lbl[m + t]:
                        assert chord_b_pair(s, t) or any(cyc_cert_b(cf, s, t, path, j, 3) for path in cand3 for j in range(2))

    def check_slot_owned(owner, slot_id: int, int_map: list[int], in_u, in_v, pole_in) -> bool:
        for x, g in enumerate(int_map):
            if g >= len(owner):
                return False
            if owner[g] == (slot_id, x):
                continue
            if in_u is not None and x == in_u and g == pole_in[0]:
                continue
            if in_v is not None and x == in_v and g == pole_in[1]:
                continue
            return False
        return True

    def check_ring_edge_slot(min_x: int, int_map: list[int], ring_map: list[int], r_adj: list[list[int]], a: int, t: int) -> bool:
        return any(x >= min_x and int_map[x] == a and any(ring_map[tl] == t for tl in r_adj[x]) for x in range(len(int_map)))

    def check_int_edge_slot(min_x: int, int_map: list[int], i_adj: list[list[int]], a: int, b: int) -> bool:
        for xa in range(min_x, len(int_map)):
            if int_map[xa] == a:
                for xb in range(min_x, len(int_map)):
                    if int_map[xb] == b and ((xb < xa and xb in i_adj[xa]) or (xa < xb and xa in i_adj[xb])):
                        return True
        return False

    def check_word_embed(W: dict, cf: dict) -> None:
        mids = W["mids"]
        k_mid = len(mids)
        assert W["lIdx"] < len(capsL) and W["rIdx"] < len(capsR) and all(mi < len(bimods) for mi, _ in mids)
        assert len(W["mTopMaps"]) == k_mid and len(W["mBotMaps"]) == k_mid and len(W["mIntMaps"]) == k_mid
        assert len(W["polePairs"]) == k_mid + 1 and len(W["owner"]) == cf["m"]
        CL, CR = orient_cap(capsL[W["lIdx"]], W["lTau"]), orient_cap(capsR[W["rIdx"]], W["rTau"])
        r, m = cf["r"], cf["m"]
        assert len(W["lRingMap"]) == CL["nRing"] and all(x < r for x in W["lRingMap"])
        assert len(W["lIntMap"]) == CL["mLocal"] and all(x < m for x in W["lIntMap"])
        assert len(W["rRingMap"]) == CR["nRing"] and all(x < r for x in W["rRingMap"])
        assert len(W["rIntMap"]) == CR["mLocal"] and all(x < m for x in W["rIntMap"])
        assert (W["lIntMap"][CL["poleU"]], W["lIntMap"][CL["poleV"]]) == W["polePairs"][0]
        assert (W["rIntMap"][CR["poleU"]], W["rIntMap"][CR["poleV"]]) == W["polePairs"][k_mid]
        assert check_slot_owned(W["owner"], 0, W["lIntMap"], None, None, (0, 0))
        assert check_slot_owned(W["owner"], k_mid + 1, W["rIntMap"], CR["poleU"], CR["poleV"], W["polePairs"][k_mid])
        Mos = []
        for i, (mi, mt) in enumerate(mids):
            Mo = orient_bimod(bimods[mi], mt)
            Mos.append(Mo)
            tm, bm, im = W["mTopMaps"][i], W["mBotMaps"][i], W["mIntMaps"][i]
            assert len(tm) == Mo["nTop"] and all(x < r for x in tm)
            assert len(bm) == Mo["nBot"] and all(x < r for x in bm)
            assert len(im) == Mo["mLocal"] and all(x < m for x in im)
            assert (im[Mo["lu1"]], im[Mo["lv1"]]) == W["polePairs"][i]
            assert (im[Mo["lu2"]], im[Mo["lv2"]]) == W["polePairs"][i + 1]
            assert check_slot_owned(W["owner"], i + 1, im, Mo["lu1"], Mo["lv1"], W["polePairs"][i])
        for a in range(m):
            s, x = W["owner"][a]
            if s == 0:
                assert x < CL["mLocal"] and W["lIntMap"][x] == a
            elif s <= k_mid:
                assert x < Mos[s - 1]["mLocal"] and W["mIntMaps"][s - 1][x] == a
            else:
                assert s == k_mid + 1 and x < CR["mLocal"] and W["rIntMap"][x] == a
        for a in range(m):
            for t in cf["ringAdj"][a]:
                assert (
                    check_ring_edge_slot(0, W["lIntMap"], W["lRingMap"], CL["ringAdj"], a, t)
                    or check_ring_edge_slot(0, W["rIntMap"], W["rRingMap"], CR["ringAdj"], a, t)
                    or any(
                        check_ring_edge_slot(0, W["mIntMaps"][i], W["mTopMaps"][i], Mos[i]["topAdj"], a, t)
                        or check_ring_edge_slot(0, W["mIntMaps"][i], W["mBotMaps"][i], Mos[i]["botAdj"], a, t)
                        for i in range(k_mid)
                    )
                )
            for b in cf["intAdj"][a]:
                if b < a:
                    assert (
                        check_int_edge_slot(0, W["lIntMap"], CL["intAdj"], a, b)
                        or check_int_edge_slot(0, W["rIntMap"], CR["intAdj"], a, b)
                        or any(check_int_edge_slot(0, W["mIntMaps"][i], Mos[i]["intAdj"], a, b) for i in range(k_mid))
                    )

    def check_marked_word_embed(W: dict, ms: dict, eqR: list[tuple[int, int]], eqI: list[tuple[int, int]], cf: dict) -> None:
        r, m = cf["r"], cf["m"]
        eqR_set, eqI_sym = set(eqR), set(eqI) | {(b, a) for a, b in eqI}

        def contig(rmap: list[int], n_arc: int) -> bool:
            return len(rmap) == n_arc and all(x < r for x in rmap) and all(
                rmap[s + 1] == (rmap[s] + 1) % r or rmap[s] == (rmap[s + 1] + 1) % r for s in range(n_arc - 1)
            )

        def slot_ring_ok(imap: list[int], rmap: list[int], m_loc: int, s_radj: list[list[int]], s_eqr) -> bool:
            s_set = set(s_eqr)
            return len(imap) == m_loc and all(
                imap[x] < m
                and all(rmap[tl] in cf["ringAdj"][imap[x]] and (((tl, x) in s_set) == ((rmap[tl], imap[x]) in eqR_set)) for tl in s_radj[x])
                for x in range(m_loc)
            )

        def slot_int_ok(imap: list[int], m_loc: int, s_iadj: list[list[int]], s_eqi) -> bool:
            s_sym = set(s_eqi) | {(b, a) for a, b in s_eqi}
            return len(imap) == m_loc and all(
                imap[x] < m
                and all(
                    y >= x or (imap[y] < m and imap[y] in cf["intAdj"][imap[x]] and (((x, y) in s_sym) == ((imap[x], imap[y]) in eqI_sym)))
                    for y in s_iadj[x]
                )
                for x in range(m_loc)
            )

        k_mid = len(W["mids"])
        assert len(ms["mEqT"]) == k_mid and len(ms["mEqB"]) == k_mid and len(ms["mEqI"]) == k_mid
        CL, CR = orient_cap(capsL[W["lIdx"]], W["lTau"]), orient_cap(capsR[W["rIdx"]], W["rTau"])
        assert contig(W["lRingMap"], CL["nRing"]) and contig(W["rRingMap"], CR["nRing"])
        assert slot_ring_ok(W["lIntMap"], W["lRingMap"], CL["mLocal"], CL["ringAdj"], ms["lEqR"])
        assert slot_int_ok(W["lIntMap"], CL["mLocal"], CL["intAdj"], ms["lEqI"])
        assert slot_ring_ok(W["rIntMap"], W["rRingMap"], CR["mLocal"], CR["ringAdj"], ms["rEqR"])
        assert slot_int_ok(W["rIntMap"], CR["mLocal"], CR["intAdj"], ms["rEqI"])
        for i, (mi, mt) in enumerate(W["mids"]):
            Mo = orient_bimod(bimods[mi], mt)
            tm, bm, im = W["mTopMaps"][i], W["mBotMaps"][i], W["mIntMaps"][i]
            assert contig(tm, Mo["nTop"]) and contig(bm, Mo["nBot"])
            assert slot_ring_ok(im, tm, Mo["mLocal"], Mo["topAdj"], ms["mEqT"][i])
            assert slot_ring_ok(im, bm, Mo["mLocal"], Mo["botAdj"], ms["mEqB"][i])
            assert slot_int_ok(im, Mo["mLocal"], Mo["intAdj"], ms["mEqI"][i])

    def check_bowtie_embed(B: dict, cf: dict) -> None:
        r, m = cf["r"], cf["m"]
        C1, C2 = capsR[B["rIdx1"]], capsR[B["rIdx2"]]
        for C in (C1, C2):
            assert C["mLocal"] >= 3 and C["nRing"] >= 2
            assert C["poleU"] < 2 and C["poleV"] < 2 and C["poleU"] != C["poleV"]
            assert 0 in C["ringAdj"][2] and (C["nRing"] - 1) in C["ringAdj"][2]
            assert C["poleU"] in C["intAdj"][2] and C["poleV"] in C["intAdj"][2]
        C1o, C2o = orient_cap(C1, B["tau1"]), orient_cap(C2, B["tau2"])
        assert len(B["owner"]) == m and B["pinchGlobal"] < m
        assert len(B["rRingMap1"]) == C1o["nRing"] and all(x < r for x in B["rRingMap1"])
        assert len(B["rIntMap1"]) == C1o["mLocal"] and all(x < m for x in B["rIntMap1"])
        assert len(B["rRingMap2"]) == C2o["nRing"] and all(x < r for x in B["rRingMap2"])
        assert len(B["rIntMap2"]) == C2o["mLocal"] and all(x < m for x in B["rIntMap2"])
        assert B["rIntMap1"][2] == B["pinchGlobal"] and B["rIntMap2"][2] == B["pinchGlobal"]
        for x in range(2, C1o["mLocal"]):
            assert B["owner"][B["rIntMap1"][x]] == (0, x)
        for x in range(2, C2o["mLocal"]):
            g = B["rIntMap2"][x]
            assert (x == 2 and g == B["pinchGlobal"]) or B["owner"][g] == (1, x)
        for a in range(m):
            s, x = B["owner"][a]
            assert x >= 2 and (
                (s == 0 and x < C1o["mLocal"] and B["rIntMap1"][x] == a)
                or (s == 1 and x < C2o["mLocal"] and B["rIntMap2"][x] == a)
            )
        for a in range(m):
            for t in cf["ringAdj"][a]:
                assert check_ring_edge_slot(2, B["rIntMap1"], B["rRingMap1"], C1o["ringAdj"], a, t) or check_ring_edge_slot(
                    2, B["rIntMap2"], B["rRingMap2"], C2o["ringAdj"], a, t
                )
            for b in cf["intAdj"][a]:
                if b < a:
                    assert check_int_edge_slot(2, B["rIntMap1"], C1o["intAdj"], a, b) or check_int_edge_slot(
                        2, B["rIntMap2"], C2o["intAdj"], a, b
                    )

    q_hist: Counter[int] = Counter()
    for cid in range(633):
        cf = cfs[cid]
        ring, m_int, deg, rows = rsst_cfgs[cid]
        check_rot_full_ok_and_match(cf, ring, m_int, deg, rows)
        int_darts = {(u, val) for u in range(m_int) for is_r, val in rows[u] if not is_r}
        assert all((v, u) in int_darts for u, v in int_darts), f"Asymmetric interior dart in config {cid}"

        # Proposition 4.2 Gauss-Bonnet & triangulation parities
        int_corners, n_spokes = 0, 0
        for u in range(m_int):
            gu = len(rows[u])
            for k in range(gu):
                isr1, _ = rows[u][k]
                isr2, _ = rows[u][(k + 1) % gu]
                if not isr1:
                    if not isr2:
                        int_corners += 1
                else:
                    n_spokes += 1
        assert int_corners % 3 == 0
        f_int = int_corners // 3
        q6 = sum(6 - d for d in deg)
        q_hist[q6] += 1
        assert ring == 4 + 2 * m_int - q6 - f_int, f"Gauss-Bonnet mismatch on cf_{cid}"
        assert (sum(deg) - ring - f_int) % 4 == 0
        assert (sum(deg) - n_spokes) % 2 == 0 and (sum(deg) + n_spokes + ring) % 3 == 0

        kind = entry_kind[cid]
        if kind == "LinearDEntry":
            check_sym_loop_rr(cf, False)
            check_word_embed(words[cid], cf)
        elif kind == "BowtieDEntry":
            check_sym_loop_rr(cf, False)
            check_bowtie_embed(bwords[cid], cf)
        elif kind == "TraceDEntry":
            check_sym_loop_rr(cf, False)
            tw = twords[cid]
            L_tr = len(tw["steps"])
            assert L_tr >= 1 and len(tw["owner"]) == m_int
            for s_idx, (bi, tmap, imap) in enumerate(tw["steps"]):
                WM = wheel_bimods[bi]
                assert len(tmap) == WM["nTop"] and len(imap) == WM["mLocal"]
                for s_arc in range(len(tmap) - 1):
                    u_a, v_a = tmap[s_arc], tmap[s_arc + 1]
                    assert (u_a + 1) % ring == v_a or (v_a + 1) % ring == u_a
                prev_s = (s_idx + L_tr - 1) % L_tr
                WM_prev = wheel_bimods[tw["steps"][prev_s][0]]
                prev_imap = tw["steps"][prev_s][2]
                assert imap[WM["lu1"]] == prev_imap[WM_prev["lu2"]]
                assert imap[WM["lv1"]] == prev_imap[WM_prev["lv2"]]
            for a_v in range(m_int):
                ow_s, ow_x = tw["owner"][a_v]
                assert tw["steps"][ow_s][2][ow_x] == a_v
        elif kind in ("LinearCEntryF", "LinearCEntryM"):
            check_sym_loop_rr(cf, True)
            check_word_embed(words[cid], cf)
            check_marked_word_embed(words[cid], mss[cid], eqRs[cid], eqIs[cid], cf)
            check_admissible_and_safety(cid, cf, rows, kind == "LinearCEntryF")
            W_c, ms_c = words[cid], mss[cid]
            mcapL_synth, mbimod_synth, mcapR_synth = mdict200_synth
            if ms_c["lEqR"] or ms_c["lEqI"]:
                assert (W_c["lIdx"], W_c["lTau"], tuple(ms_c["lEqR"]), tuple(ms_c["lEqI"])) in mcapL_synth
            if ms_c["rEqR"] or ms_c["rEqI"]:
                assert (W_c["rIdx"], W_c["rTau"], tuple(ms_c["rEqR"]), tuple(ms_c["rEqI"])) in mcapR_synth
            for i_m, (m_idx, m_tau) in enumerate(W_c["mids"]):
                if ms_c["mEqT"][i_m] or ms_c["mEqB"][i_m] or ms_c["mEqI"][i_m]:
                    assert (
                        m_idx,
                        m_tau,
                        tuple(ms_c["mEqT"][i_m]),
                        tuple(ms_c["mEqB"][i_m]),
                        tuple(ms_c["mEqI"][i_m]),
                    ) in mbimod_synth

    assert [q_hist[k] for k in range(7)] == [6, 249, 223, 81, 59, 14, 1] and sum(q_hist.values()) == 633

    # Vectorized Tangle Word Evaluation + Width-Compacting Catalan Kempe Closure (`GoodT`)
    def ncm(verts: list[int]) -> list[list[tuple[int, int]]]:
        if not verts:
            return [[]]
        a, rest = verts[0], verts[1:]
        return [
            [(a, rest[j])] + m1 + m2
            for j in range(0, len(rest), 2)
            for m1 in ncm(rest[:j])
            for m2 in ncm(rest[j + 1 :])
        ]

    raw_ncms = [ncm(list(range(2 * p))) for p in range(8)]
    assert [len(x) for x in raw_ncms] == [1, 1, 2, 5, 14, 42, 132, 429]
    tau_perm16 = [4 * (b % 4) + (b // 4) for b in range(16)]
    zero_trans = (0,) * 16
    byte_bits = [[b for b in range(8) if (v >> b) & 1] for v in range(256)]

    def canon_perm_code(n: int, w: int) -> tuple[int, tuple[int, int, int, int]]:
        mp = [4, 4, 4, 4]
        u = 0
        acc = 0
        for pos in range(n):
            c = (w >> (2 * pos)) & 3
            d = mp[c]
            if d == 4:
                d = u
                mp[c] = d
                u += 1
            acc |= d << (2 * pos)
        for c in range(4):
            if mp[c] == 4:
                mp[c] = u
                u += 1
        return acc, (mp[0], mp[1], mp[2], mp[3])

    def rev_code(n: int, w: int) -> int:
        out = 0
        for t in range(n):
            out |= ((w >> (2 * (n - 1 - t))) & 3) << (2 * t)
        return out

    cap_cache: dict[tuple[int, int, bool, int], int] = {}

    def lookup_cap_op_mask16(is_right: bool, idx: int, tau: bool, arc_code: int) -> int:
        key = (1 if is_right else 0, idx, tau, arc_code)
        res = cap_cache.get(key)
        if res is not None:
            return res
        C = (capsR if is_right else capsL)[idx]
        n = C["nRing"]
        w_can, p = canon_perm_code(n, rev_code(n, arc_code) if tau else arc_code)
        m_nat = C["canonTable"].get(w_can, 0)
        if m_nat == 0:
            cap_cache[key] = 0
            return 0
        out = 0
        for cu in range(4):
            pcu = 4 * p[cu]
            for cv in range(4):
                if (m_nat >> (pcu + p[cv])) & 1:
                    out |= 1 << ((4 * cv + cu) if tau else (4 * cu + cv))
        cap_cache[key] = out
        return out

    bimod_cache: dict[tuple[int, bool, int, int], tuple[int, ...]] = {}

    def lookup_bimod_op_trans16(idx: int, tau: bool, top_code: int, bot_code: int) -> tuple[int, ...]:
        key = (idx, tau, top_code, bot_code)
        res = bimod_cache.get(key)
        if res is not None:
            return res
        M = bimods[idx]
        nT, nB = M["nTop"], M["nBot"]
        pair_code = (
            (top_code | (bot_code << (2 * nT)))
            if not tau
            else (rev_code(nT, bot_code) | (rev_code(nB, top_code) << (2 * nT)))
        )
        w_can, p = canon_perm_code(nT + nB, pair_code)
        arr_nat = M["canonTable"].get(w_can)
        if arr_nat is None:
            bimod_cache[key] = zero_trans
            return zero_trans
        pmap = [4 * p[b // 4] + p[b % 4] for b in range(16)]
        out = [0] * 16
        for b1 in range(16):
            row_nat = arr_nat[pmap[tau_perm16[b1] if tau else b1]]
            if row_nat:
                m2 = 0
                for b2 in range(16):
                    if (row_nat >> pmap[tau_perm16[b2] if tau else b2]) & 1:
                        m2 |= 1 << b2
                out[b1] = m2
        res_t = tuple(out)
        bimod_cache[key] = res_t
        return res_t

    def cap_has_ext_mask16(Co: dict, eqR, eqI, arc_code: int) -> int:
        m_loc, pu, pv = Co["mLocal"], Co["poleU"], Co["poleV"]
        r_adj, i_adj = Co["ringAdj"], Co["intAdj"]
        eqR_set, eqI_sym = set(eqR), set(eqI) | {(b, a) for a, b in eqI}
        arc_cols = [(arc_code >> (2 * t)) & 3 for t in range(Co["nRing"])]
        valid_x = []
        for a in range(m_loc):
            va = [x for x in range(4) if all((arc_cols[t] == x) if (t, a) in eqR_set else (arc_cols[t] != x) for t in r_adj[a])]
            if not va:
                return 0
            valid_x.append(va)
        prev_iadj = [[(b, (b, a) in eqI_sym) for b in i_adj[a] if b < a] for a in range(m_loc)]
        out_mask = 0
        cols = [0] * m_loc

        def dfs(a: int) -> None:
            nonlocal out_mask
            if a == m_loc:
                out_mask |= 1 << (4 * cols[pu] + cols[pv])
                return
            for x in valid_x[a]:
                if all((cols[b] == x) if req_eq else (cols[b] != x) for b, req_eq in prev_iadj[a]):
                    cols[a] = x
                    dfs(a + 1)

        dfs(0)
        return out_mask

    def bimod_has_ext_trans16(Mo: dict, eqT, eqB, eqI, top_code: int, bot_code: int) -> tuple[int, ...]:
        m_loc = Mo["mLocal"]
        u1, v1, u2, v2 = Mo["lu1"], Mo["lv1"], Mo["lu2"], Mo["lv2"]
        t_adj, b_adj, i_adj = Mo["topAdj"], Mo["botAdj"], Mo["intAdj"]
        eqT_set, eqB_set = set(eqT), set(eqB)
        eqI_sym = set(eqI) | {(b, a) for a, b in eqI}
        t_cols = [(top_code >> (2 * t)) & 3 for t in range(Mo["nTop"])]
        b_cols = [(bot_code >> (2 * t)) & 3 for t in range(Mo["nBot"])]
        valid_x = []
        for a in range(m_loc):
            va = [
                x
                for x in range(4)
                if all((t_cols[t] == x) if (t, a) in eqT_set else (t_cols[t] != x) for t in t_adj[a])
                and all((b_cols[t] == x) if (t, a) in eqB_set else (b_cols[t] != x) for t in b_adj[a])
            ]
            if not va:
                return zero_trans
            valid_x.append(va)
        prev_iadj = [[(b, (b, a) in eqI_sym) for b in i_adj[a] if b < a] for a in range(m_loc)]
        out = [0] * 16
        cols = [0] * m_loc

        def dfs(a: int) -> None:
            if a == m_loc:
                out[4 * cols[u1] + cols[v1]] |= 1 << (4 * cols[u2] + cols[v2])
                return
            for x in valid_x[a]:
                if all((cols[b] == x) if req_eq else (cols[b] != x) for b, req_eq in prev_iadj[a]):
                    cols[a] = x
                    dfs(a + 1)

        dfs(0)
        return tuple(out)

    def ring_colourings(r: int) -> list[int]:
        cur = [(0, 1)]
        for i in range(1, r):
            nxt = []
            sh, sh_prev, is_last = 2 * i, 2 * (i - 1), (i + 1 == r)
            for k, used in cur:
                prev = (k >> sh_prev) & 3
                c0 = k & 3
                lim = 4 if used >= 3 else used + 1
                for c in range(lim):
                    if c != prev and (not is_last or c != c0):
                        nxt.append((k | (c << sh), used + 1 if c == used else used))
            cur = nxt
        return [k for k, _ in cur]

    def enum_arc_leaves(col_eq: list[list[int]], rmap: list[int], all_states_mask: int) -> list[tuple[int, int]]:
        leaves: list[tuple[int, int]] = []
        n = len(rmap)

        def go(pos: int, code: int, mask: int) -> None:
            if pos == n:
                leaves.append((code, mask))
                return
            ce = col_eq[rmap[pos]]
            sh = 2 * pos
            for c in range(4):
                m2 = mask & ce[c]
                if m2:
                    go(pos + 1, code | (c << sh), m2)

        go(0, 0, all_states_mask)
        return leaves

    mcapL_synth, mbimod_synth, mcapR_synth = mdict200_synth

    def eval_linear_word_bitmask(W: dict, col_eq: list[list[int]], all_states_mask: int, ms: dict | None = None) -> int:
        vec = [0] * 16
        l_idx, l_tau = W["lIdx"], W["lTau"]
        l_marked = ms is not None and (bool(ms["lEqR"]) or bool(ms["lEqI"]))
        CLo = orient_cap(capsL[l_idx], l_tau) if l_marked else {}
        l_tbl = mcapL_synth[(l_idx, l_tau, tuple(ms["lEqR"]), tuple(ms["lEqI"]))] if l_marked else {}  # type: ignore[index]
        for arc_code, lmask in enum_arc_leaves(col_eq, W["lRingMap"], all_states_mask):
            if l_marked:
                nR_l = CLo["nRing"]
                l_proper = all(((arc_code >> (2 * s)) & 3) != ((arc_code >> (2 * (s + 1))) & 3) for s in range(max(0, nR_l - 1)))
                m16 = l_tbl.get(arc_code, 0) if l_proper else 0
                if l_proper:
                    assert m16 == cap_has_ext_mask16(CLo, ms["lEqR"], ms["lEqI"], arc_code)  # type: ignore[index]
            else:
                m16 = lookup_cap_op_mask16(False, l_idx, l_tau, arc_code)
            while m16:
                lsb = m16 & -m16
                vec[lsb.bit_length() - 1] |= lmask
                m16 ^= lsb

        for i, (m_idx, m_tau) in enumerate(W["mids"]):
            active_any = 0
            for b in range(16):
                active_any |= vec[b]
            if not active_any:
                return 0
            nxt_vec = [0] * 16
            m_marked = ms is not None and (bool(ms["mEqT"][i]) or bool(ms["mEqB"][i]) or bool(ms["mEqI"][i]))
            Mo = orient_bimod(bimods[m_idx], m_tau)
            nT, nB = Mo["nTop"], Mo["nBot"]
            t_mask = (1 << (2 * nT)) - 1
            m_tbl = mbimod_synth[(m_idx, m_tau, tuple(ms["mEqT"][i]), tuple(ms["mEqB"][i]), tuple(ms["mEqI"][i]))] if m_marked else {}  # type: ignore[index]
            for pair_code, pmask in enum_arc_leaves(col_eq, W["mTopMaps"][i] + W["mBotMaps"][i], active_any):
                top_c, bot_c = pair_code & t_mask, pair_code >> (2 * nT)
                if m_marked:
                    m_proper = all(((top_c >> (2 * s)) & 3) != ((top_c >> (2 * (s + 1))) & 3) for s in range(max(0, nT - 1))) and all(
                        ((bot_c >> (2 * s)) & 3) != ((bot_c >> (2 * (s + 1))) & 3) for s in range(max(0, nB - 1))
                    )
                    T16 = m_tbl.get((top_c, bot_c), zero_trans) if m_proper else zero_trans
                    if m_proper:
                        assert T16 == bimod_has_ext_trans16(Mo, ms["mEqT"][i], ms["mEqB"][i], ms["mEqI"][i], top_c, bot_c)  # type: ignore[index]
                else:
                    T16 = lookup_bimod_op_trans16(m_idx, m_tau, top_c, bot_c)
                for b1 in range(16):
                    if T16[b1]:
                        src_m = vec[b1] & pmask
                        if src_m:
                            t_row = T16[b1]
                            while t_row:
                                lsb = t_row & -t_row
                                nxt_vec[lsb.bit_length() - 1] |= src_m
                                t_row ^= lsb
            vec = nxt_vec

        active_end = 0
        for b in range(16):
            active_end |= vec[b]
        if not active_end:
            return 0
        r_idx, r_tau = W["rIdx"], W["rTau"]
        r_marked = ms is not None and (bool(ms["rEqR"]) or bool(ms["rEqI"]))
        CRo = orient_cap(capsR[r_idx], r_tau) if r_marked else {}
        r_tbl = mcapR_synth[(r_idx, r_tau, tuple(ms["rEqR"]), tuple(ms["rEqI"]))] if r_marked else {}  # type: ignore[index]
        good_mask = 0
        for arc_code, rmask in enum_arc_leaves(col_eq, W["rRingMap"], active_end):
            if r_marked:
                nR_r = CRo["nRing"]
                r_proper = all(((arc_code >> (2 * s)) & 3) != ((arc_code >> (2 * (s + 1))) & 3) for s in range(max(0, nR_r - 1)))
                m16 = r_tbl.get(arc_code, 0) if r_proper else 0
                if r_proper:
                    assert m16 == cap_has_ext_mask16(CRo, ms["rEqR"], ms["rEqI"], arc_code)  # type: ignore[index]
            else:
                m16 = lookup_cap_op_mask16(True, r_idx, r_tau, arc_code)
            while m16:
                lsb = m16 & -m16
                good_mask |= vec[lsb.bit_length() - 1] & rmask
                m16 ^= lsb
        return good_mask

    def ear_witness_pair(c0: int, cn1: int, cp: int) -> tuple[int, int]:
        if c0 == cn1:
            cu = next(x for x in range(4) if x != c0 and x != cp)
            cv = next(x for x in range(4) if x != c0 and x != cp and x != cu)
            return cu, cv
        return next(x for x in range(4) if x != c0 and x != cn1 and x != cp), c0

    def eval_bowtie_bitmask(B: dict, col_eq: list[list[int]], all_states_mask: int) -> int:
        n1, n2 = capsR[B["rIdx1"]]["nRing"], capsR[B["rIdx2"]]["nRing"]
        pm1, pm2 = [0, 0, 0, 0], [0, 0, 0, 0]
        for arc1, m1 in enum_arc_leaves(col_eq, B["rRingMap1"], all_states_mask):
            c0, cn1 = arc1 & 3, (arc1 >> (2 * (n1 - 1))) & 3
            cap_m = lookup_cap_op_mask16(True, B["rIdx1"], B["tau1"], arc1)
            if cap_m:
                for cp in range(4):
                    if cp != c0 and cp != cn1:
                        cu, cv = ear_witness_pair(c0, cn1, cp)
                        if (cap_m >> (4 * cu + cv)) & 1:
                            pm1[cp] |= m1
        for arc2, m2 in enum_arc_leaves(col_eq, B["rRingMap2"], all_states_mask):
            c0, cn1 = arc2 & 3, (arc2 >> (2 * (n2 - 1))) & 3
            cap_m = lookup_cap_op_mask16(True, B["rIdx2"], B["tau2"], arc2)
            if cap_m:
                for cp in range(4):
                    if cp != c0 and cp != cn1:
                        cu, cv = ear_witness_pair(c0, cn1, cp)
                        if (cap_m >> (4 * cu + cv)) & 1:
                            pm2[cp] |= m2
        return (pm1[0] & pm2[0]) | (pm1[1] & pm2[1]) | (pm1[2] & pm2[2]) | (pm1[3] & pm2[3])

    def eval_trace_bitmask(tw: dict, col_eq: list[list[int]], all_states_mask: int) -> int:
        good_mask = 0
        for init_p in range(16):
            if init_p % 5 == 0:
                continue  # poles (0, 1) of wheelBimod always form an edge (`cu != cv`)
            vec = [0] * 16
            vec[init_p] = all_states_mask
            for bi, tmap, _ in tw["steps"]:
                WM = wheel_bimods[bi]
                nT = WM["nTop"]
                nxt_vec = [0] * 16
                active_any = 0
                for b in range(16):
                    active_any |= vec[b]
                if not active_any:
                    break
                for top_c, pmask in enum_arc_leaves(col_eq, tmap, active_any):
                    w_can, p = canon_perm_code(nT, top_c)
                    row_can = WM["canonTable"].get(w_can)
                    if row_can is None:
                        continue
                    for cu1 in range(4):
                        for cv1 in range(4):
                            b1 = 4 * cu1 + cv1
                            src_m = vec[b1] & pmask
                            if not src_m:
                                continue
                            rc = row_can[4 * p[cu1] + p[cv1]]
                            if rc:
                                for cu2 in range(4):
                                    for cv2 in range(4):
                                        if (rc >> (4 * p[cu2] + p[cv2])) & 1:
                                            nxt_vec[4 * cu2 + cv2] |= src_m
                vec = nxt_vec
            good_mask |= vec[init_p]
        return good_mask

    def eval_catalan_trie(node: dict, g_mask: int, ops: dict) -> int:
        if not node:
            return g_mask
        res = -1
        for ch, child in node.items():
            op = ops[ch]
            if op[0] == 1:
                _, m0, m1, d_sh = op
                g_ch = g_mask | ((g_mask & m0) << d_sh) | ((g_mask & m1) >> d_sh)
            else:
                _, m00, m11, d_sum, m01, m10, d_diff = op
                g_ch = (
                    g_mask
                    | ((g_mask & m00) << d_sum)
                    | ((g_mask & m11) >> d_sum)
                    | ((g_mask & m01) << d_diff)
                    | ((g_mask & m10) >> d_diff)
                )
            sub = eval_catalan_trie(child, g_ch, ops)
            res = sub if res == -1 else (res & sub)
            if res == 0:
                return 0
        return res

    tries_by_p: dict[int, dict] = {}
    chords_by_p: dict[int, set[tuple[int, int]]] = {}
    for p in range(2, 8):
        trie: dict = {}
        dc: set[tuple[int, int]] = set()
        for M in raw_ncms[p]:
            cur = trie
            for ch in M:
                dc.add(ch)
                cur = cur.setdefault(ch, {})
        tries_by_p[p] = trie
        chords_by_p[p] = dc

    def build_chord_ops(max_p_build: int, nb: int, k_act: int) -> dict[int, dict]:
        B_bits = 8 * nb
        o_b = ((1 << k_act) - 1).to_bytes(nb, "little")
        z_b = b"\x00" * nb
        out_ops: dict[int, dict] = {}
        for p in range(2, max_p_build + 1):
            n_idx = 1 << (2 * p - 1)
            ops = {}
            for sq, tq in chords_by_p[p]:
                if sq == 0:
                    bt = 1 << (tq - 1)
                    d_sh = B_bits * bt
                    m0 = int.from_bytes(b"".join(o_b if not (idx & bt) else z_b for idx in range(n_idx)), "little")
                    ops[(sq, tq)] = (1, m0, m0 << d_sh, d_sh)
                else:
                    bs, bt = 1 << (sq - 1), 1 << (tq - 1)
                    c00, c11, c01, c10 = [], [], [], []
                    for idx in range(n_idx):
                        vs, vt = bool(idx & bs), bool(idx & bt)
                        c00.append(o_b if (not vs and not vt) else z_b)
                        c11.append(o_b if (vs and vt) else z_b)
                        c01.append(o_b if (vs and not vt) else z_b)
                        c10.append(o_b if (not vs and vt) else z_b)
                    ops[(sq, tq)] = (
                        2,
                        int.from_bytes(b"".join(c00), "little"),
                        int.from_bytes(b"".join(c11), "little"),
                        B_bits * (bt + bs),
                        int.from_bytes(b"".join(c01), "little"),
                        int.from_bytes(b"".join(c10), "little"),
                        B_bits * (bt - bs),
                    )
            out_ops[p] = ops
        return out_ops

    by_r: dict[int, list[int]] = defaultdict(list)
    for cid in range(633):
        by_r[cfs[cid]["r"]].append(cid)

    for r in sorted(by_r.keys()):
        cids = by_r[r]
        K_r = len(cids)
        ks = ring_colourings(r)
        N = len(ks)
        all_states_mask = (1 << N) - 1
        n_bytes = (N + 7) // 8
        col_eq = [[0, 0, 0, 0] for _ in range(r)]
        for i, k in enumerate(ks):
            bit = 1 << i
            for v in range(r):
                col_eq[v][(k >> (2 * v)) & 3] |= bit

        init_masks: list[int] = []
        marked_masks: dict[int, int] = {}
        for pos_c, cid in enumerate(cids):
            kind = entry_kind[cid]
            if kind == "LinearDEntry":
                im = eval_linear_word_bitmask(words[cid], col_eq, all_states_mask, None)
            elif kind == "BowtieDEntry":
                im = eval_bowtie_bitmask(bwords[cid], col_eq, all_states_mask)
            elif kind == "TraceDEntry":
                im = eval_trace_bitmask(twords[cid], col_eq, all_states_mask)
            else:
                im = eval_linear_word_bitmask(words[cid], col_eq, all_states_mask, None)
                marked_masks[pos_c] = eval_linear_word_bitmask(words[cid], col_eq, all_states_mask, mss[cid])
            init_masks.append(im)

        good = [0] * N
        for pos_c, im in enumerate(init_masks):
            c_bit = 1 << pos_c
            for bi, bv in enumerate(im.to_bytes(n_bytes, "little")):
                if bv:
                    base_i = bi << 3
                    for b in byte_bits[bv]:
                        good[base_i + b] |= c_bit

        tm_tables: dict[int, list[int]] = {}
        for i, k in enumerate(ks):
            d = [0] * r
            c_cur = k & 3
            for v in range(r):
                c_nxt = (k >> (2 * (v + 1))) & 3 if v + 1 < r else (k & 3)
                d[v] = c_cur ^ c_nxt
                c_cur = c_nxt
            for th, hi_val in ((1, 3), (2, 3), (3, 2)):
                tm, beta, bit_pos = 0, 0, 0
                for v in range(r):
                    dv = d[v]
                    if dv != th:
                        tm |= 1 << v
                        if dv == hi_val:
                            beta |= 1 << bit_pos
                        bit_pos += 1
                if bit_pos < 4:
                    continue
                tbl = tm_tables.get(tm)
                if tbl is None:
                    tbl = [0] * (1 << (bit_pos - 1))
                    tm_tables[tm] = tbl
                comp = ((1 << bit_pos) - 1) ^ beta
                tbl[beta >> 1] = i
                tbl[comp >> 1] = i

        tm_records: list[tuple[int, list[int], tuple[int, ...], list[int]]] = []
        st_to_tms: list[list[int]] = [[] for _ in range(N)]
        for tm, tbl in tm_tables.items():
            p = bin(tm).count("1") // 2
            uniq_sts = tuple(set(tbl))
            tid = len(tm_records)
            tm_records.append((p, tbl, uniq_sts, tbl[: 1 << (2 * p - 2)]))
            for st_i in uniq_sts:
                st_to_tms[st_i].append(tid)
        # Process smaller p first within each round
        order_tid = sorted(range(len(tm_records)), key=lambda tid: tm_records[tid][0])
        old_to_sorted = [0] * len(tm_records)
        for new_id, old_id in enumerate(order_tid):
            old_to_sorted[old_id] = new_id
        tm_records = [tm_records[old_id] for old_id in order_tid]
        for st_i in range(N):
            st_to_tms[st_i] = [old_to_sorted[old_id] for old_id in st_to_tms[st_i]]
        n_tms = len(tm_records)

        active_orig_pos: list[int] = []
        rem_targets: list[int] = []
        for pos_c, cid in enumerate(cids):
            kind = entry_kind[cid]
            tgt_mask = all_states_mask if kind in ("LinearDEntry", "BowtieDEntry", "TraceDEntry") else marked_masks[pos_c]
            rem = bin(tgt_mask & ~init_masks[pos_c]).count("1")
            if rem > 0:
                active_orig_pos.append(pos_c)
                rem_targets.append(rem)

        def build_lanes(orig_positions: list[int]):
            k_act = len(orig_positions)
            nb = (k_act + 7) // 8
            g_act = [0] * N
            tgt_act = [0] * N
            for lane, pos_c in enumerate(orig_positions):
                l_bit = 1 << lane
                orig_bit = 1 << pos_c
                for i in range(N):
                    if good[i] & orig_bit:
                        g_act[i] |= l_bit
                if entry_kind[cids[pos_c]] in ("LinearDEntry", "BowtieDEntry", "TraceDEntry"):
                    for i in range(N):
                        tgt_act[i] |= l_bit
                else:
                    for bi, bv in enumerate(marked_masks[pos_c].to_bytes(n_bytes, "little")):
                        if bv:
                            base_i = bi << 3
                            for b in byte_bits[bv]:
                                tgt_act[base_i + b] |= l_bit
            return k_act, nb, g_act, [g.to_bytes(nb, "little") for g in g_act], tgt_act

        max_p = r // 2
        if active_orig_pos:
            k_act, nb, g_act, g_bytes, tgt_act = build_lanes(active_orig_pos)
            unsolved_mask = (1 << k_act) - 1
            main_max_p = min(max_p, 6)
            chord_ops = build_chord_ops(main_max_p, nb, k_act)
            # Initially only tm tables containing >=1 already-good state can fire!
            tm_dirty = [0] * n_tms
            for st_i in range(N):
                gs = g_act[st_i]
                if gs:
                    for tid in st_to_tms[st_i]:
                        tm_dirty[tid] |= gs
            dirty_tids = [tid for tid in range(n_tms) if tm_dirty[tid]]
            include_p7 = False

            while unsolved_mask:
                new_nb = (bin(unsolved_mask).count("1") + 7) // 8
                if nb >= 2 and new_nb * 2 <= nb:
                    for lane, pos_c in enumerate(active_orig_pos):
                        l_bit, orig_bit = 1 << lane, 1 << pos_c
                        for i in range(N):
                            if g_act[i] & l_bit:
                                good[i] |= orig_bit
                    new_orig, new_rem = [], []
                    lane_remap: list[tuple[int, int]] = []
                    for lane, pos_c in enumerate(active_orig_pos):
                        if (unsolved_mask >> lane) & 1:
                            lane_remap.append((1 << lane, 1 << len(new_orig)))
                            new_orig.append(pos_c)
                            new_rem.append(rem_targets[lane])
                    new_tm_dirty = [0] * n_tms
                    for tid in dirty_tids:
                        od = tm_dirty[tid]
                        nd = 0
                        for old_b, new_b in lane_remap:
                            if od & old_b:
                                nd |= new_b
                        new_tm_dirty[tid] = nd
                    tm_dirty = new_tm_dirty
                    dirty_tids = [tid for tid in dirty_tids if tm_dirty[tid]]
                    active_orig_pos, rem_targets = new_orig, new_rem
                    k_act, nb, g_act, g_bytes, tgt_act = build_lanes(active_orig_pos)
                    unsolved_mask = (1 << k_act) - 1
                    chord_ops = build_chord_ops(max_p if include_p7 else main_max_p, nb, k_act)

                prog = 0
                p_lim = max_p if include_p7 else main_max_p
                cur_tids = dirty_tids
                dirty_tids = []
                in_next_dirty = bytearray(n_tms)
                deferred_p7: list[tuple[int, int]] = []

                for tid in cur_tids:
                    if not unsolved_mask:
                        break
                    p, tbl, uniq_sts, half_tbl = tm_records[tid]
                    chg_or = tm_dirty[tid]
                    tm_dirty[tid] = 0
                    if p > p_lim:
                        deferred_p7.append((tid, chg_or & unsolved_mask))
                        continue
                    tm_cand = unsolved_mask & chg_or
                    if not tm_cand:
                        continue
                    unsolved_or = 0
                    for st_i in uniq_sts:
                        unsolved_or |= ~g_act[st_i]
                    tm_act = tm_cand & unsolved_or
                    if not tm_act:
                        continue
                    g_mask = int.from_bytes(b"".join(g_bytes[st_i] for st_i in tbl), "little")
                    if g_mask == 0:
                        continue
                    sat_all = eval_catalan_trie(tries_by_p[p], g_mask, chord_ops[p])
                    if not sat_all:
                        continue
                    sat_b = sat_all.to_bytes((1 << (2 * p - 1)) * nb, "little")
                    for idx_h, st_i in enumerate(half_tbl):
                        gi = g_act[st_i]
                        need = tm_act & ~gi
                        if need:
                            off = idx_h * nb
                            s_val = int.from_bytes(sat_b[off : off + nb], "little")
                            win = s_val & need
                            if win:
                                ng = gi | win
                                g_act[st_i] = ng
                                g_bytes[st_i] = ng.to_bytes(nb, "little")
                                prog |= win
                                for ntid in st_to_tms[st_i]:
                                    tm_dirty[ntid] |= win
                                    if not in_next_dirty[ntid]:
                                        in_next_dirty[ntid] = 1
                                        dirty_tids.append(ntid)
                                hit_tgt = win & tgt_act[st_i]
                                while hit_tgt:
                                    lsb = hit_tgt & -hit_tgt
                                    ln = lsb.bit_length() - 1
                                    rem_targets[ln] -= 1
                                    if rem_targets[ln] == 0:
                                        unsolved_mask &= ~lsb
                                    hit_tgt ^= lsb
                for tid7, d7 in deferred_p7:
                    if d7 & unsolved_mask:
                        tm_dirty[tid7] |= d7 & unsolved_mask
                        if not in_next_dirty[tid7]:
                            in_next_dirty[tid7] = 1
                            dirty_tids.append(tid7)
                dirty_tids.sort()
                if prog:
                    include_p7 = False
                elif not include_p7 and max_p >= 7 and dirty_tids:
                    include_p7 = True
                    chord_ops = build_chord_ops(max_p, nb, k_act)
                else:
                    break

            for lane, pos_c in enumerate(active_orig_pos):
                l_bit, orig_bit = 1 << lane, 1 << pos_c
                for i in range(N):
                    if g_act[i] & l_bit:
                        good[i] |= orig_bit

        for pos_c, cid in enumerate(cids):
            c_bit = 1 << pos_c
            if entry_kind[cid] in ("LinearDEntry", "BowtieDEntry", "TraceDEntry"):
                assert all((good[i] & c_bit) != 0 for i in range(N)), f"D-reducibility failed on cf_{cid}"
            else:
                for bi, bv in enumerate(marked_masks[pos_c].to_bytes(n_bytes, "little")):
                    if bv:
                        base_i = bi << 3
                        for b in byte_bits[bv]:
                            assert (good[base_i + b] & c_bit) != 0, f"C-reducibility failed on cf_{cid}"

    print(
        f"      PASS: All 633/633 configurations (249 D + 333 CF + 51 CM; 621 linear + 6 bowtie + 6 wheel; "
        f"Gauss-Bonnet turn bands [6, 249, 223, 81, 59, 14, 1]) verified in {time.time() - t0:.2f}s!"
    )


def verify_rules_karp_and_shards(use_cached: bool = False) -> None:
    mode_s = (
        "cached witness replay"
        if use_cached
        else "first-principles generation from schemas35 + rsst633Configs + DampedDeg05..14 verification"
    )
    print(f"[4/4] Cross-checking 35 rule schemas (`rules66`), 5-gram max-SAT ceiling, & 39,235 link words [{mode_s}]...")

    if str(REF_DIR) not in sys.path:
        sys.path.insert(0, str(REF_DIR))
    import generate_from_first_principles as gfp

    schemas, cfgs = gfp.parse_schemas_and_configs(str(DISC_DIR / "DischargingData633.lean"))
    rules, mperm = gfp.expand_schemas_to_rules(schemas)
    assert len(schemas) == 35 and len(rules) == 66 and len(cfgs) == 633
    for i, j in enumerate(mperm):
        assert mperm[j] == i
        nU, w, subs = rules[i]
        assert w in (1, 2)
        mir_subs = tuple(
            (
                subs[(4 + 2 * nU - k) % nU][0],
                subs[(5 + 2 * nU - k) % nU][1],
                tuple(reversed(subs[(4 + 2 * nU - k) % nU][2])),
            )
            for k in range(nU)
        )
        assert (nU, w, mir_subs) == rules[j], f"Mirror mismatch at rule {i}"

    # Verify closed-form 3-gram cpVal <= 6 (eliminating all d >= 15 via 10*(6 - d) + 6*d = 60 - 4*d <= 0)
    skk_txt = (DISC_DIR / "SphericalKirchhoffKarp.lean").read_text(encoding="utf-8")
    assert "theorem cpVal_le_six" in skk_txt and "theorem karp_tail_eliminates_deg_ge_15" in skk_txt
    assert not (DISC_DIR / "CertD15.lean").exists() and not (DISC_DIR / "CertPure0.lean").exists()
    assert all((DISC_DIR / f"DampedDeg{d:02d}.lean").exists() for d in range(5, 15))

    stats = gfp.run_pipeline(use_cached=use_cached, emit_shards=False, quiet=True, repo_root=str(REPO_ROOT))
    assert stats["total_words"] == 39235
    assert stats["depth0_ub0_words"] == 23855
    assert stats["imm_words"] == stats["depth0_ub0_words"] + stats["rule_only_dfs_words"]
    assert stats["imm_words"] + stats["emb_words"] == 39235
    print(
        f"      PASS: 35 schemas -> 66 mirror-paired positive rules (`rules66`, `scaleM10 = 10`), "
        f"exact 3,125 5-gram max-SAT <= cp3Gram <= 6 (d>=15 -> <= 0), "
        f"{stats['total_words']:,} words ({stats['imm_words']:,} zero-witness = "
        f"{stats['depth0_ub0_words']:,} depth-0 UB<=0 + {stats['rule_only_dfs_words']:,} rule-only DFS; "
        f"{stats['emb_words']:,} 2-ball B&B)."
    )


def main() -> None:
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--use-cached",
        action="store_true",
        help="Replay pre-generated witness shards instead of generating 2-ball embeddings & K3Progs from scratch.",
    )
    ap.add_argument(
        "--cone-only",
        action="store_true",
        help="Run only Step [1/4] (transitive import cone, ClassicalPlanarInterface cut, and zero-trust static scan).",
    )
    ap.add_argument(
        "--repo-root",
        type=str,
        default=None,
        help="Optional override for the repository root path.",
    )
    args = ap.parse_args()
    if args.repo_root is not None:
        set_repo_root(Path(args.repo_root))
    t0 = time.time()
    print("=== Standalone First-Principles Referee Cross-Verification ===")
    verify_import_cone_and_trust()
    if args.cone_only:
        print(f"[cone-only] Static cone & ClassicalPlanarInterface cut verified in {time.time() - t0:.2f}s (exit 0)!")
        return
    capsL, bimods, capsR, wheel_bimods, mdict200_keys, data_txt = verify_seedk3_synthesis_all79()
    verify_all633_reducible_configs(capsL, bimods, capsR, wheel_bimods, mdict200_keys, data_txt)
    verify_rules_karp_and_shards(use_cached=args.use_cached)
    print(f"=== ALL STANDALONE CHECKS PASSED CLEANLY in {time.time() - t0:.2f}s (exit 0)! ===")


if __name__ == "__main__":
    main()
