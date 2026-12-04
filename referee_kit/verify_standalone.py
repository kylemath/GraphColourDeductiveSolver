#!/usr/bin/env python3
"""
Zero-Dependency Standalone Referee Cross-Verifier (Referee Track A)
===================================================================
Requires ONLY the Python 3.9+ standard library (0 third-party packages, no Lean installation needed).

Independently verifies directly from raw `.lean` source text:
  1. Complete transitive import cone of `UnconditionalFourColor.lean` (175 active modules), pure-Mathlib
     zero-trust specification gate `FourColor/Statements.lean` (0 local imports), `FourColor/Main.lean`,
     Farkas trilogy modules (`PlanarSpanFarkas`, `TwoConeFarkas`, `ZeroKempeObstruction`), and
     `referee_kit/SkepticalAudit.lean` + `referee_kit/TriTrieBench.lean`, strict 1-module vertex cut at
     `ClassicalPlanarInterface.lean`, zero-snapshot `PureCerts00..31` check, and hardened lexical +
     token-level zero-trust static scan (`0` `native_decide`, `0` custom `axiom`, `0` `opaque`,
     `0` `sorry`/`admit`, `0` `unsafe`/`partial`, `0` `extern`/`implemented_by`/`csimp`,
     `0` `elab`/`macro`/`run_meta`, `0` `addDecl`/`mkSorryAx`/`ofReduceBool`/`ofReduceNat`/`trustCompiler`,
     `0` `MinimalCounterexample`).
  2. Exact structural well-formedness (`wfProg`, `allForgottenGe`, `checkNoFreeGe`), bidirectional
     graph-edge / C-quotient coverage (`checkDProg` on all `633` D-programs + `checkCProg` on all `384`
     C-quotient programs = `1,017` `SingleRuleK3.K3Prog`s), and independent bounded-frontier bit-parallel
     synthesis of every `r`-ring extendability bitmask directly from `seedK3` (with `S_3` colour-permutation
     equivariance verified across all `3^(r-1)` `V_4`-normalized states).
  3. Full zero-dependency verification of all `633` RSST reducible configurations (`249 D + 384 C`):
     exact graph/rotation bijection (`checkActiveCfgsMatch`, `rotFullOK` including `ringFanOK`),
     Gauss-Bonnet identity `r = 4 + 2m - 6*Q_int(K) - f_int`, unified C-quotient safe-contraction
     certificates (`admissibleXM`, `foldSafeX`, `coherB`, `chordOrCycB` across all `384` C-entries =
     `333` ring-injective + `51` ring-merging), strict two-pairing (`θ ∈ {1, 2}`, `w_3 ≡ 0`) Catalan Kempe
     closure on the `Z_2 = {id, perm213}` quotient across all `633` configurations, and explicit unquotiented
     `cubeCorner` + closed-form `allowedBasinFarkasWeight 2` (`B = 3 * 4^r`, winning weight `-B^(k - lev) - 1`,
     `w_1 + w_2 = -1`, `0 <= sum_{Q} w_theta`) verification across all `r <= 9` configurations.
  4. Exact skew-symmetry of all `R = 66` positive 2-ball discharging rules (`rules66`, `scaleM10 = 10`,
     `35` schemas), exact 5-gram incoming max-SAT ceiling `<= cp3Gram <= 6` across all `5^5 = 3,125`
     5-grams (`d >= 15 -> 60 - 4d <= 0`), and verification of all `39,235` canonical link words
     (`27,471` zero-witness = `23,855` depth-0 UB<=0 + `3,616` rule-only DFS; `11,764` 2-ball B&B).
"""
from __future__ import annotations

from collections import Counter, defaultdict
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
    print("[1/4] Tracing transitive import cone, pure-Mathlib gate, & hardened zero-trust static scan...")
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
        "PlanarSpanFarkas",
        "TwoConeFarkas",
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
        "VerifiedRotPure633",
        "KarpPure66",
        "DischargingData633",
        "RotSpecs633",
        *(f"PureCerts{i:02d}" for i in range(64)),
        *(p.stem for p in DISC_DIR.glob("H9Deg*.lean")),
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

    # Verify FourColor/Statements.lean is a pure upstream-Mathlib zero-trust gate (0 local imports)
    stmt_path = FC_DIR / "Statements.lean"
    assert stmt_path.exists(), "Missing FourColor/Statements.lean zero-trust gate!"
    _, clean_stmt = scan_lean_file(stmt_path, is_layer4=True)
    stmt_local_imps = parse_lean_imports(clean_stmt, mod_map, "Statements.lean")
    assert stmt_local_imps == [], f"Statements.lean must have 0 local imports, got {stmt_local_imps}"

    # Also scan referee_kit audit/benchmark files, Main, ZeroKempeObstruction, and companion showcase modules
    extra_scanned = 0
    extra_lean_files = (
        list(sorted(REF_DIR.glob("*.lean")))
        + list(sorted((FC_DIR / "ZeroKempe").glob("*.lean")))
        + [
            p
            for p in (
                FC_DIR / "Statements.lean",
                FC_DIR / "EulerHomology.lean",
                FC_DIR / "Main.lean",
                FC_DIR / "ZeroKempeObstruction.lean",
                FC_DIR / "K3RewriteSystem.lean",
                FC_DIR / "BookShowcase.lean",
                FC_DIR / "SimpleEquivalences.lean",
                FC_DIR / "ConstructiveShowcase.lean",
            )
            if p.exists()
        ]
    )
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
    assert (len(visited), deductive_mods, buckets["data"][0], classical_mods) == (175, 25, 88, 62), (
        len(visited),
        deductive_mods,
        buckets["data"][0],
        classical_mods,
    )
    lake_txt = (REPO_ROOT / "lakefile.toml").read_text(encoding="utf-8")
    assert "precompileModules" not in lake_txt, "lakefile.toml must not enable precompileModules!"
    assert 'name = "SimpleGraphPlanar"' in lake_txt, "lakefile.toml must declare SimpleGraphPlanar target!"

    # Verify all 32 PureCerts00..31 shards are 100% zero-snapshot and zero-hex
    pure_certs_bytes = 0
    for sh_idx in range(32):
        sh_path = TANGLES_DIR / f"PureCerts{sh_idx:02d}.lean"
        sh_raw = sh_path.read_text(encoding="utf-8")
        pure_certs_bytes += len(sh_raw.encode("utf-8"))
        assert "0x" not in sh_raw and "NTree" not in sh_raw, f"Snapshot/hex found in {sh_path.name}!"
    assert pure_certs_bytes < 120_000, f"Unexpected PureCerts total size: {pure_certs_bytes}"

    print(
        f"      PASS: {len(visited)} active cone modules ({total_loc:,} LOC) + {extra_scanned} gate/audit/showcase modules scanned; "
        f"Statements.lean verified 100% pure Mathlib (0 local imports); "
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


def _ring_z2_colourings(r: int) -> list[int]:
    """All proper 4-colourings of `C_r` with `c[0] = 0`, quotiented ONLY by `Z_2 = {id, perm213}`
    (swapping colours `1 <-> 2` while fixing `0` and `3`, matching `InTwoConeBasin.map_perm_fix3`:
    e.g. `92` classes at `r = 6`, `273` at `r = 7`, `597,871` at `r = 14`)."""
    cur = [(0, False)]  # (packed_k, seen_1_or_2)
    for i in range(1, r):
        nxt = []
        sh, sh_prev, is_last = 2 * i, 2 * (i - 1), (i + 1 == r)
        for k, seen12 in cur:
            prev = (k >> sh_prev) & 3
            for c in range(4):
                if c == prev or (is_last and c == 0):
                    continue
                if not seen12 and c == 2:
                    continue
                nxt.append((k | (c << sh), seen12 or (c in (1, 2))))
        cur = nxt
    return [k for k, _ in cur]


def _idx_of_code(r: int, k: int) -> int:
    idx = 0
    mul = 1
    prev = k & 3
    assert prev == 0
    for t in range(1, r):
        cur = (k >> (2 * t)) & 3
        step = prev ^ cur
        assert 1 <= step <= 3
        idx += (step - 1) * mul
        mul *= 3
        prev = cur
    return idx


def _build_ring_v4_ctx(r: int):
    """Builds `(prop_mask, cm[r][4], z2_ks, z2_idxs, perm213_idxs, perm321_idxs)` for ring size `r`."""
    d = r - 1
    n_tot = 3 ** d
    cols = [[0] * n_tot for _ in range(r)]
    for t in range(d):
        block = 3 ** t
        period = 3 * block
        for idx in range(n_tot):
            step = ((idx % period) // block) + 1
            cols[t + 1][idx] = cols[t][idx] ^ step
    prop_bytes = bytearray((n_tot + 7) // 8)
    cm_bytes = [[bytearray((n_tot + 7) // 8) for _ in range(4)] for _ in range(r)]
    for idx in range(n_tot):
        b_i, bit = idx >> 3, 1 << (idx & 7)
        if cols[d][idx] != 0:
            prop_bytes[b_i] |= bit
        for t in range(r):
            cm_bytes[t][cols[t][idx]][b_i] |= bit
    prop = int.from_bytes(prop_bytes, "little")
    cm = [[int.from_bytes(cm_bytes[t][c], "little") for c in range(4)] for t in range(r)]
    z2_ks = _ring_z2_colourings(r)
    z2_idxs = [_idx_of_code(r, k) for k in z2_ks]
    p213 = (0, 2, 1, 3)
    p321 = (0, 3, 2, 1)
    z2_idxs_213 = []
    z2_idxs_321 = []
    for k in z2_ks:
        k213 = sum(p213[(k >> (2 * t)) & 3] << (2 * t) for t in range(r))
        k321 = sum(p321[(k >> (2 * t)) & 3] << (2 * t) for t in range(r))
        z2_idxs_213.append(_idx_of_code(r, k213))
        z2_idxs_321.append(_idx_of_code(r, k321))
    return prop, cm, z2_ks, z2_idxs, z2_idxs_213, z2_idxs_321


def _eval_k3prog_mask_v4(r: int, prop: int, cm: list[list[int]], ops: list[tuple]) -> int:
    """1-for-1 standalone replay of `PureTangleKempe.evalK3ProgMask` directly from `seedK3`."""
    fvars: list[int] = []
    rows: dict[int, int] = {0: prop}

    def expand_var(x: int) -> None:
        nonlocal rows
        if x < r or x in fvars:
            return
        sh = 2 * len(fvars)
        fvars.append(x)
        rows = {c | (d << sh): m for c, m in rows.items() if m for d in range(4)}

    def vert_col_mask(z: int, code: int, m: int, c: int) -> int:
        if z < r:
            return m & cm[z][c]
        pos = fvars.index(z)
        return m if ((code >> (2 * pos)) & 3) == c else 0

    def restrict_neq(x: int, y: int, code: int, m: int) -> int:
        vx0 = vert_col_mask(x, code, m, 0)
        vx1 = vert_col_mask(x, code, m, 1)
        vx2 = vert_col_mask(x, code, m, 2)
        vx3 = vert_col_mask(x, code, m, 3)
        vy0 = vert_col_mask(y, code, m, 0)
        vy1 = vert_col_mask(y, code, m, 1)
        vy2 = vert_col_mask(y, code, m, 2)
        vy3 = vert_col_mask(y, code, m, 3)
        return (
            (vx0 & (vy1 | vy2 | vy3))
            | (vx1 & (vy0 | vy2 | vy3))
            | (vx2 & (vy0 | vy1 | vy3))
            | (vx3 & (vy0 | vy1 | vy2))
        )

    def apply_tri(u: int, v: int, w: int) -> None:
        nonlocal rows
        expand_var(w)
        expand_var(v)
        expand_var(u)
        nxt: dict[int, int] = {}
        for code, m in rows.items():
            m1 = restrict_neq(u, v, code, m)
            if not m1:
                continue
            m2 = restrict_neq(v, w, code, m1)
            if not m2:
                continue
            m3 = restrict_neq(u, w, code, m2)
            if m3:
                nxt[code] = m3
        rows = nxt

    def forget_var(h: int) -> None:
        nonlocal rows
        if h not in fvars:
            return
        pos = fvars.index(h)
        fvars.pop(pos)
        low_mask = (1 << (2 * pos)) - 1
        sh_hi = 2 * (pos + 1)
        sh_lo = 2 * pos
        nxt: dict[int, int] = {}
        for code, m in rows.items():
            if m:
                nc = (code & low_mask) | ((code >> sh_hi) << sh_lo)
                nxt[nc] = nxt.get(nc, 0) | m
        rows = nxt

    assert ops and ops[0][0] == "seed"
    apply_tri(ops[0][1], ops[0][2], ops[0][3])
    for op in ops[1:]:
        if op[0] == "glue":
            apply_tri(op[1], op[2], op[3])
        else:
            forget_var(op[1])
    assert fvars == [], f"Unforgotten frontier variables {fvars}"
    return rows.get(0, 0)


def _check_dprog_pure(cf: dict, ops: list[tuple]) -> int:
    """Verifies `PureTangleKempe.checkDProg` (`wfProg` + exact graph-edge coverage); returns spoke gadget count."""
    r, m, rA, iA = cf["r"], cf["m"], cf["ringAdj"], cf["intAdj"]
    bound: set[int] = set()
    tris: list[tuple[int, int, int]] = []
    spoke_cnt = 0
    assert ops[0][0] == "seed"
    u0, v0, w0 = ops[0][1], ops[0][2], ops[0][3]
    assert len({u0, v0, w0}) == 3
    tris.append((u0, v0, w0))
    for op in ops[1:]:
        if op[0] == "glue":
            _, a, b, w = op
            assert len({a, b, w}) == 3 and not ({a, b, w} & bound), f"wfProg glue violation in {cf['name']}"
            tris.append((a, b, w))
        else:
            _, h = op
            assert h >= r and h not in bound, f"wfProg forget violation in {cf['name']}"
            if h >= 1000:
                spoke_cnt += 1
            bound.add(h)
    tri_edges = set()
    for a, b, c in tris:
        tri_edges.add((min(a, b), max(a, b)))
        tri_edges.add((min(b, c), max(b, c)))
        tri_edges.add((min(a, c), max(a, c)))
    for a in range(m):
        for t in rA[a]:
            assert (min(t, r + a), max(t, r + a)) in tri_edges, f"Uncovered ring edge {(t, a)} in {cf['name']}"
        for b in iA[a]:
            assert (min(r + a, r + b), max(r + a, r + b)) in tri_edges, f"Uncovered int edge {(a, b)} in {cf['name']}"
    return spoke_cnt


def _check_cprog_pure(cf: dict, eqR: list[tuple[int, int]], eqI: list[tuple[int, int]], ops: list[tuple], build_c_rep_fn) -> int:
    """Verifies `PureTangleKempe.checkCProg` (`allForgottenGe`, `checkNoFreeGe`, `checkCTri`); returns eq-gadget count."""
    r, m, rA, iA = cf["r"], cf["m"], cf["ringAdj"], cf["intAdj"]
    assert m < 500
    rep = build_c_rep_fn(r, m, eqR, eqI)
    eqR_s, eqI_s = set(eqR), set(eqI) | {(b, a) for a, b in eqI}
    c_edges = set()
    for t in range(r):
        u, v = rep[t], rep[(t + 1) % r]
        c_edges.add((min(u, v), max(u, v)))
    for a in range(m):
        ra = rep[r + a]
        for t in rA[a]:
            if (t, a) not in eqR_s:
                rt = rep[t]
                c_edges.add((min(rt, ra), max(rt, ra)))
        for b in iA[a]:
            if (b, a) not in eqI_s:
                rb = rep[r + b]
                c_edges.add((min(ra, rb), max(ra, rb)))
    tris: list[tuple[int, int, int]] = []
    free_ge: set[int] = set()
    assert ops[0][0] == "seed"
    for op in ops:
        if op[0] in ("seed", "glue"):
            a, b, w = op[1], op[2], op[3]
            tris.append((a, b, w))
            for z in (a, b, w):
                if z >= r:
                    free_ge.add(z)
        else:
            h = op[1]
            assert h >= r
            free_ge.discard(h)
    assert not free_ge, f"Unforgotten free vertex >= r in cprog of {cf['name']}: {free_ge}"

    def find_spoke_edge(w: int):
        for a, b, c in tris:
            if c == w:
                return (a, b)
        return None

    def find_eq_anchor(z1: int):
        for a, b, c in tris:
            if a < r and b == z1 and c == z1 + 1:
                return a
        return None

    eq_gadgets = 0
    for x, y, w in tris:
        if x < r + m and y < r + m and w < r + m:
            assert (min(x, y), max(x, y)) in c_edges
            assert (min(y, w), max(y, w)) in c_edges
            assert (min(x, w), max(x, w)) in c_edges
        elif x < r + m and y < r + m and 1000 <= w < 2000:
            assert (min(x, y), max(x, y)) in c_edges and find_spoke_edge(w) == (x, y)
        elif 2000 <= x and (x - 2000) % 3 == 0 and y == x + 1 and w == x + 2:
            assert find_eq_anchor(x) is not None
            eq_gadgets += 1
        elif x < r and 2000 <= y and (y - 2000) % 3 == 0 and w == y + 1:
            s = find_eq_anchor(y)
            assert s is not None and rep[x] == rep[s]
        elif x < r and 2000 <= y and (y - 2000) % 3 == 1 and w == y + 1:
            s = find_eq_anchor(y - 1)
            assert s is not None and rep[x] == rep[s]
        else:
            raise AssertionError(f"Invalid C-quotient triangle {(x, y, w)} in {cf['name']}")
    return eq_gadgets


def verify_seedk3_programs_all1017():
    print("[2/4] Replaying unified `seedK3` synthesis & coverage audit across all 1,017 `K3Prog`s (633 D + 384 C)...")
    t0 = time.time()
    if str(REF_DIR) not in sys.path:
        sys.path.insert(0, str(REF_DIR))
    import generate_from_first_principles as gfp

    cfs, dprogs, eqRs, eqIs, lbls, cprogs = gfp.parse_unified_tangle_data(str(TANGLES_DIR / "FastTangleData633.lean"))
    by_r: dict[int, list[int]] = defaultdict(list)
    for cid in range(633):
        by_r[cfs[cid]["r"]].append(cid)

    spoke_gadgets = 0
    eq_gadgets = 0
    dmasks_z2: dict[int, int] = {}
    cmasks_z2: dict[int, int] = {}
    dmasks_v4_small: dict[int, int] = {}
    cmasks_v4_small: dict[int, int] = {}
    ring_z2_ks: dict[int, list[int]] = {}

    for r in sorted(by_r.keys()):
        prop, cm, z2_ks, z2_idxs, z2_idxs_213, z2_idxs_321 = _build_ring_v4_ctx(r)
        ring_z2_ks[r] = z2_ks
        n_v4_bytes = (3 ** (r - 1) + 7) // 8
        n_z2_bytes = (len(z2_idxs) + 7) // 8
        z2_triples = [
            (
                pos >> 3,
                1 << (pos & 7),
                i0 >> 3,
                i0 & 7,
                i213 >> 3,
                i213 & 7,
                i321 >> 3,
                i321 & 7,
            )
            for pos, (i0, i213, i321) in enumerate(zip(z2_idxs, z2_idxs_213, z2_idxs_321))
        ]

        def _extract_z2_mask(mv4: int, label: str) -> int:
            assert (mv4 & ~prop) == 0
            mb = mv4.to_bytes(n_v4_bytes, "little")
            out_b = bytearray(n_z2_bytes)
            for pb, pbit, b0i, s0, b1i, s1, b2i, s2 in z2_triples:
                v0 = (mb[b0i] >> s0) & 1
                if v0 != ((mb[b1i] >> s1) & 1) or v0 != ((mb[b2i] >> s2) & 1):
                    raise AssertionError(f"S3 equivariance failed on {label}")
                if v0:
                    out_b[pb] |= pbit
            return int.from_bytes(out_b, "little")

        for cid in by_r[r]:
            cf = cfs[cid]
            spoke_gadgets += _check_dprog_pure(cf, dprogs[cid])
            mv4_d = _eval_k3prog_mask_v4(r, prop, cm, dprogs[cid])
            dmasks_z2[cid] = _extract_z2_mask(mv4_d, f"dprog_{cid}")
            if r <= 9:
                dmasks_v4_small[cid] = mv4_d

            if cid in cprogs:
                eq_gadgets += _check_cprog_pure(cf, eqRs[cid], eqIs[cid], cprogs[cid], gfp.build_c_rep_fp)
                mv4_c = _eval_k3prog_mask_v4(r, prop, cm, cprogs[cid])
                cmasks_z2[cid] = _extract_z2_mask(mv4_c, f"cprog_{cid}")
                if r <= 9:
                    cmasks_v4_small[cid] = mv4_c

    print(
        f"      PASS: All 1,017/1,017 `K3Prog`s (633 D-patches [{spoke_gadgets} spoke gadgets] + "
        f"384 C-quotients [{eq_gadgets} V4 equality gadgets]) synthesized from `seedK3` in {time.time() - t0:.2f}s!"
    )
    return cfs, eqRs, eqIs, lbls, dmasks_z2, cmasks_z2, ring_z2_ks, dmasks_v4_small, cmasks_v4_small


def _verify_explicit_cube_corner_farkas_weights(
    cfs: dict[int, dict],
    entry_kind: dict[int, str],
    raw_ncms: list[list[list[tuple[int, int]]]],
    dmasks_v4_small: dict[int, int],
    cmasks_v4_small: dict[int, int],
) -> tuple[int, int]:
    """
    Directly replays Lean's unquotiented `cubeCorner`, `KempeCube r θ`, `InAllowedBasin 2 r S0 k`,
    `allowedBasinLevel 2`, `allowedBasinWinPair 2`, and `allowedBasinFarkasWeight 2` (`B = 3 * 4^r`,
    winning weight `-B^(k - lev) - 1`, `w_3 ≡ 0`) on `V4ProperRingCol r` across all configs with `r <= 9`.
    """

    def same_face_arc(M_cat: list[tuple[int, int]], i: int, j: int) -> bool:
        return all((a <= i < b) == (a <= j < b) for a, b in M_cat)

    def arc_regions_exact(n_tr: int, M_cat: list[tuple[int, int]]) -> tuple[list[int], int]:
        rs: list[int] = []
        for j in range(n_tr):
            if not any(same_face_arc(M_cat, r0, j) for r0 in rs):
                rs.append(j)
        lab = [next(idx for idx, r0 in enumerate(rs) if same_face_arc(M_cat, r0, j)) for j in range(n_tr)]
        return lab, max(len(rs) - 1, 0)

    arc_labs_by_p = [[arc_regions_exact(2 * p, M_cat) for M_cat in raw_ncms[p]] for p in range(5)]
    assert [lab for lab, _ in arc_labs_by_p[2]] == [[0, 1, 2, 1], [0, 1, 0, 2]]

    small_by_r: dict[int, list[int]] = defaultdict(list)
    for cid in sorted(dmasks_v4_small.keys()):
        small_by_r[cfs[cid]["r"]].append(cid)

    n_checked_cfgs = 0
    n_checked_cubes = 0

    for r in sorted(small_by_r.keys()):
        # Enumerate all V4ProperRingCol r colourings `col = (0, c_1, ..., c_{r-1})`
        cur_cols: list[tuple[int, ...]] = [(0,)]
        for pos in range(1, r):
            is_last = pos + 1 == r
            cur_cols = [
                col + (c,)
                for col in cur_cols
                for c in range(4)
                if c != col[-1] and not (is_last and c == 0)
            ]
        M_v4 = len(cur_cols)
        col_to_vid = {col: vid for vid, col in enumerate(cur_cols)}
        vid_to_v4bit = [
            1 << _idx_of_code(r, sum(col[t] << (2 * t) for t in range(r)))
            for col in cur_cols
        ]

        # Build exact `cubeCornerFinset(col, θ, M_cat)` and deduplicated `KempeCube r θ` for θ ∈ {1, 2}
        cubes_at_col: dict[int, list[list[tuple[int, ...]]]] = {}
        kempe_cubes: dict[int, list[tuple[int, ...]]] = {}
        for theta in (1, 2):
            per_col: list[list[tuple[int, ...]]] = []
            seen_q: set[tuple[int, ...]] = set()
            for col in cur_cols:
                T = [v for v in range(r) if (col[v] ^ col[(v + 1) % r]) not in (0, theta)]
                n_tr = len(T)
                assert n_tr % 2 == 0
                p = n_tr // 2
                if n_tr == 0:
                    q_tup = (col_to_vid[col],)
                    per_col.append([q_tup])
                    seen_q.add(q_tup)
                else:
                    arc_of = [(sum(1 for t in T if t < v) + n_tr - 1) % n_tr for v in range(r)]
                    a0 = arc_of[0]
                    col_qs: list[tuple[int, ...]] = []
                    for lab, K in arc_labs_by_p[p]:
                        g0 = lab[a0]
                        corners: list[int] = []
                        for s in range(1 << K):
                            rb0 = (g0 != 0) and bool((s >> (g0 - 1)) & 1)
                            c_new = tuple(
                                (col[v] ^ theta)
                                if (((lab[arc_of[v]] != 0) and bool((s >> (lab[arc_of[v]] - 1)) & 1)) ^ rb0)
                                else col[v]
                                for v in range(r)
                            )
                            corners.append(col_to_vid[c_new])
                        q_tup = tuple(sorted(set(corners)))
                        assert len(q_tup) == (1 << K)
                        col_qs.append(q_tup)
                        seen_q.add(q_tup)
                    per_col.append(col_qs)
            cubes_at_col[theta] = per_col
            kempe_cubes[theta] = sorted(seen_q)

        B_radix = 3 * (4 ** r)
        for cid in small_by_r[r]:
            dm = dmasks_v4_small[cid]
            in_s0 = [bool(dm & b) for b in vid_to_v4bit]
            if entry_kind[cid] == "DEntry":
                in_sinit = [True] * M_v4
            else:
                cm_mask = cmasks_v4_small[cid]
                in_sinit = [bool(cm_mask & b) for b in vid_to_v4bit]

            in_basin = list(in_s0)
            level = [0 if s else -1 for s in in_s0]
            win_pair = [1] * M_v4
            k_rounds = 0
            while k_rounds < 200:
                newly: list[tuple[int, int]] = []
                for vid in range(M_v4):
                    if in_basin[vid]:
                        continue
                    won_theta = 0
                    for theta in (1, 2):
                        if all(any(in_basin[u] for u in q_tup) for q_tup in cubes_at_col[theta][vid]):
                            won_theta = theta
                            break
                    if won_theta:
                        newly.append((vid, won_theta))
                if not newly:
                    break
                k_rounds += 1
                for vid, wth in newly:
                    in_basin[vid] = True
                    level[vid] = k_rounds
                    win_pair[vid] = wth

            assert all(in_basin[vid] for vid in range(M_v4) if in_sinit[vid]), (
                f"Unquotiented cubeCorner two-pairing closure failed on cf_{cid}"
            )

            # Exact `allowedBasinFarkasWeight 2 r k S0 θ`: B = 3 * 4^r, winning weight -B^(k - lev) - 1, w_3 = 0
            pow_B = [B_radix ** e for e in range(k_rounds + 1)]
            w1 = [0] * M_v4
            w2 = [0] * M_v4
            for vid in range(M_v4):
                if not in_s0[vid] and in_basin[vid]:
                    p_val = pow_B[k_rounds - level[vid]]
                    if win_pair[vid] == 1:
                        w1[vid] = -p_val - 1
                        w2[vid] = p_val
                    else:
                        assert win_pair[vid] == 2
                        w1[vid] = p_val
                        w2[vid] = -p_val - 1
                # Pointwise Farkas dual objective: w_1 + w_2 + w_3 <= 0 everywhere, and == -1 on Basin_k \ S_0
                s_tot = w1[vid] + w2[vid]
                if not in_s0[vid] and in_basin[vid]:
                    assert s_tot == -1
                else:
                    assert s_tot == 0
                if in_sinit[vid] and not in_s0[vid]:
                    assert s_tot < 0

            for theta, w_th in ((1, w1), (2, w2)):
                for q_tup in kempe_cubes[theta]:
                    if not any(in_s0[u] for u in q_tup):
                        n_checked_cubes += 1
                        assert sum(w_th[u] for u in q_tup) >= 0, (
                            f"Surviving KempeCube nonnegativity failed on cf_{cid}, θ={theta}"
                        )
            n_checked_cfgs += 1

    return n_checked_cfgs, n_checked_cubes


def verify_all633_reducible_configs(
    cfs: dict[int, dict],
    eqRs: dict[int, list[tuple[int, int]]],
    eqIs: dict[int, list[tuple[int, int]]],
    lbls: dict[int, list[int]],
    dmasks_z2: dict[int, int],
    cmasks_z2: dict[int, int],
    ring_z2_ks: dict[int, list[int]],
    dmasks_v4_small: dict[int, int],
    cmasks_v4_small: dict[int, int],
) -> None:
    print("[3/4] Verifying all 633 configs (249 D + 384 C), unified C-safety, & strict Two-Pairing (`θ ∈ {1, 2}`) Farkas closure...")
    t0 = time.time()
    reg_txt = (TANGLES_DIR / "FastTangleRegistry633.lean").read_text(encoding="utf-8")
    vrot_txt = (FC_DIR / "VerifiedRotPure633.lean").read_text(encoding="utf-8")
    ddata_txt = (DISC_DIR / "DischargingData633.lean").read_text(encoding="utf-8")
    rots_txt = (DISC_DIR / "RotSpecs633.lean").read_text(encoding="utf-8")
    ptk_txt = (TANGLES_DIR / "PureTangleKempe.lean").read_text(encoding="utf-8")

    assert "rules281Hex" not in ddata_txt and "activeCfgs586Hex" not in ddata_txt and "activeCfgs633Hex" not in ddata_txt
    assert "rotSpecs586Hex" not in rots_txt and "rotSpecs633Hex" not in rots_txt and "decodeRotSpecsHex" not in rots_txt
    assert "def rotSpecs633 : List (ℕ × RawRot) :=" in rots_txt and "DischargingExec.rsst633Configs" in rots_txt
    assert "confDfs" not in ptk_txt and "evalConfG0" not in ptk_txt and "NTree" not in ptk_txt
    assert "CF :=" not in reg_txt and "CM :=" not in reg_txt, "Legacy 4-stratum registry fields still present!"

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

    # Parse FastTangleRegistry633 & VerifiedRotPure633 (supporting both single-source-of-truth and legacy formats)
    entry_kind: dict[int, str] = {}
    if "buildDEntries allSpecs633" in reg_txt:
        assert "buildCEntries allSpecs633" in reg_txt
        assert "allSpecs633.map hdrOfSpec" in vrot_txt
        for cid in range(633):
            entry_kind[cid] = "CEntry" if cid in cmasks_z2 else "DEntry"
        reg_D = [cid for cid in range(633) if entry_kind[cid] == "DEntry"]
        reg_C = [cid for cid in range(633) if entry_kind[cid] == "CEntry"]
        assert (len(reg_D), len(reg_C)) == (249, 384)
    else:
        for m in re.finditer(r"def fastEntry_(\d+) : \w+ := mkPure(DEntry|CEntry) \1\b", reg_txt):
            entry_kind[int(m.group(1))] = m.group(2)
        assert len(entry_kind) == 633
        sec633 = reg_txt.split("def fastTangleRegistry633 : TangleEngine.TangleRegistry where")[1]
        reg_D = [int(x) for x in re.findall(r"fastEntry_(\d+)", sec633.split("C :=")[0])]
        reg_C = [int(x) for x in re.findall(r"fastEntry_(\d+)", sec633.split("C :=")[1].split("theorem ")[0])]
        assert (len(reg_D), len(reg_C)) == (249, 384)
        assert sorted(reg_D + reg_C) == list(range(633))
        assert set(reg_C) == set(cmasks_z2.keys())
        vhdrs = [(int(t), int(c)) for t, c in re.findall(r"\(\s*([01])\s*,\s*(\d+)\s*,\s*cf_\2\.to18", vrot_txt)]
        assert len(vhdrs) == 633
        assert [c for t, c in vhdrs if t == 0] == reg_D
        assert [c for t, c in vhdrs if t == 1] == reg_C

    def check_sym_loop_rr(cf: dict, need_rr: bool) -> None:
        r, m, rA, iA = cf["r"], cf["m"], cf["ringAdj"], cf["intAdj"]
        assert 2 <= r <= 14 and 0 < m < 500
        for a in range(m):
            assert a not in iA[a]
            for b in iA[a]:
                assert 0 <= b < m and a in iA[b]
            if need_rr:
                assert all(0 <= t < r for t in rA[a])

    def check_rot_full_ok_and_match(cf: dict, ring: int, m_int: int, deg: list[int], rows: list[list[tuple[bool, int]]]) -> None:
        r, m, rA, iA = cf["r"], cf["m"], cf["ringAdj"], cf["intAdj"]
        assert r == ring and m == m_int and r > 0 and m > 0 and len(rows) == m
        for a in range(m):
            ra = rows[a]
            assert len(ra) == deg[a] > 0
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

    def check_unified_c_safety(cid: int, cf: dict, rows: list[list[tuple[bool, int]]]) -> bool:
        """Verifies unified `admissibleXM && coherB && foldSafeX && chordOrCycB`; returns True iff ring-injective."""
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
        touched = {t for t, _ in eqR}
        cand4: list[list[int]] | None = None

        def cyc_ex(s: int, t: int) -> bool:
            nonlocal cand4
            if cand4 is None:
                cand4 = build_cand_paths(cf, 4)
            return any(cyc_cert_b(cf, s, t, path, j, 4) for path in cand4 for j in range(3))

        # foldSafeX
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
        # coherB
        for s in touched:
            for t in touched:
                if lbl[m + s] != lbl[m + t]:
                    assert excl_b(cf, s, t) or cyc_ex(s, t)
        # chordOrCycB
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
        return len(set(lbl[m : m + r])) == r

    q_hist: Counter[int] = Counter()
    c_ring_inj = 0
    c_ring_merge = 0
    for cid in range(633):
        cf = cfs[cid]
        ring, m_int, deg, rows = rsst_cfgs[cid]
        check_rot_full_ok_and_match(cf, ring, m_int, deg, rows)
        int_darts = {(u, val) for u in range(m_int) for is_r, val in rows[u] if not is_r}
        assert all((v, u) in int_darts for u, v in int_darts), f"Asymmetric interior dart in config {cid}"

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

        if entry_kind[cid] == "DEntry":
            check_sym_loop_rr(cf, False)
        else:
            check_sym_loop_rr(cf, True)
            if check_unified_c_safety(cid, cf, rows):
                c_ring_inj += 1
            else:
                c_ring_merge += 1

    assert (c_ring_inj, c_ring_merge) == (333, 51)
    assert [q_hist[k] for k in range(7)] == [6, 249, 223, 81, 59, 14, 1] and sum(q_hist.values()) == 633

    # Vectorized Catalan Kempe Closure + Two-Cone/Three-Cone Farkas (`InTwoConeBasin` / `twoConeBasinFarkasWeight`) Verification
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
    byte_bits = [[b for b in range(8) if (v >> b) & 1] for v in range(256)]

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
    for p in range(1, 8):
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
        for p in range(1, max_p_build + 1):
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
        ks = ring_z2_ks[r]
        N = len(ks)
        all_states_mask = (1 << N) - 1
        n_bytes = (N + 7) // 8
        init_masks = [dmasks_z2[cid] for cid in cids]
        marked_masks = {pos_c: cmasks_z2[cid] for pos_c, cid in enumerate(cids) if entry_kind[cid] == "CEntry"}

        good = [0] * N
        for pos_c, im in enumerate(init_masks):
            c_bit = 1 << pos_c
            for bi, bv in enumerate(im.to_bytes(n_bytes, "little")):
                if bv:
                    base_i = bi << 3
                    for b in byte_bits[bv]:
                        good[base_i + b] |= c_bit

        # Strict Two-Pairing (`θ ∈ {1, 2}` ONLY, zero `θ = 3`) closure on Z_2 = {id, perm213} classes:
        # `perm213` swaps colours `1 <-> 2` (conjugating `θ = 1 <-> θ = 2`), so indexing both `k` and
        # `perm213(k)` under `θ = 1` (`hi_val = 3`) with `p >= 1` (`bit_pos >= 2`) and zero `comp`
        # folding implements exact `{1, 2}`-closure (`InTwoConeBasin` / `allowedBasinFarkasWeight 2`).
        p213_tbl = (0, 2, 1, 3)
        tm_tables: dict[int, list[int]] = {}
        for i, k in enumerate(ks):
            k_213 = sum(p213_tbl[(k >> (2 * v)) & 3] << (2 * v) for v in range(r))
            reps = (k,) if k_213 == k else (k, k_213)
            for k_use in reps:
                d_edg = [0] * r
                c_cur = k_use & 3
                for v in range(r):
                    c_nxt = (k_use >> (2 * (v + 1))) & 3 if v + 1 < r else (k_use & 3)
                    d_edg[v] = c_cur ^ c_nxt
                    c_cur = c_nxt
                tm, beta, bit_pos = 0, 0, 0
                for v in range(r):
                    dv = d_edg[v]
                    if dv != 1:
                        tm |= 1 << v
                        if dv == 3:
                            beta |= 1 << bit_pos
                        bit_pos += 1
                if bit_pos < 2:
                    continue
                tbl = tm_tables.get(tm)
                if tbl is None:
                    tbl = [-1] * (1 << (bit_pos - 1))
                    tm_tables[tm] = tbl
                tbl[beta >> 1] = i

        tm_records: list[tuple[int, list[int], tuple[int, ...]]] = []
        st_to_tms: list[list[int]] = [[] for _ in range(N)]
        for tm, tbl in tm_tables.items():
            p = bin(tm).count("1") // 2
            uniq_sts = tuple(set(tbl))
            tid = len(tm_records)
            tm_records.append((p, tbl, uniq_sts))
            for st_i in uniq_sts:
                st_to_tms[st_i].append(tid)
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
            tgt_mask = all_states_mask if entry_kind[cid] == "DEntry" else marked_masks[pos_c]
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
                if entry_kind[cids[pos_c]] == "DEntry":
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
                    p, tbl, uniq_sts = tm_records[tid]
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
                    for idx_h, st_i in enumerate(tbl):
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
            if entry_kind[cid] == "DEntry":
                assert all((good[i] & c_bit) != 0 for i in range(N)), f"D-basin closure failed on cf_{cid}"
            else:
                for bi, bv in enumerate(marked_masks[pos_c].to_bytes(n_bytes, "little")):
                    if bv:
                        base_i = bi << 3
                        for b in byte_bits[bv]:
                            assert (good[base_i + b] & c_bit) != 0, f"C-basin closure failed on cf_{cid}"

    n_exp_cfgs, n_exp_cubes = _verify_explicit_cube_corner_farkas_weights(
        cfs, entry_kind, raw_ncms, dmasks_v4_small, cmasks_v4_small
    )

    print(
        f"      PASS: All 633/633 configurations closed under strict Two-Pairing (`θ ∈ {{1, 2}}`, `w_3 = 0`) "
        f"on Z_2 (249 D + 384 C [333 ring-inj + 51 ring-merge]) + explicit `cubeCorner` & `B = 3*4^r` weights "
        f"verified on {n_exp_cfgs} configs ({n_exp_cubes:,} surviving cubes) in {time.time() - t0:.2f}s!"
    )


def verify_rules_karp_and_shards(use_cached: bool = False) -> None:
    mode_s = (
        "cached witness replay"
        if use_cached
        else "first-principles generation from schemas35 + rsst633Configs + H9Deg05..14 verification"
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

    skk_txt = (DISC_DIR / "SphericalKirchhoffKarp.lean").read_text(encoding="utf-8")
    assert "theorem cpVal_le_six" in skk_txt and "theorem karp_tail_eliminates_deg_ge_15" in skk_txt
    assert not (DISC_DIR / "CertD15.lean").exists() and not (DISC_DIR / "CertPure0.lean").exists()
    assert not any(DISC_DIR.glob("DampedDeg*.lean")) and not any(DISC_DIR.glob("DampedGauge*.lean"))
    assert all((DISC_DIR / f"H9Deg{d:02d}.lean").exists() for d in range(5, 15))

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
    verify_all633_reducible_configs(*verify_seedk3_programs_all1017())
    verify_rules_karp_and_shards(use_cached=args.use_cached)
    print(f"=== ALL STANDALONE CHECKS PASSED CLEANLY in {time.time() - t0:.2f}s (exit 0)! ===")


if __name__ == "__main__":
    main()
