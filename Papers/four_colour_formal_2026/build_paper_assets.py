#!/usr/bin/env python3
"""
Deterministic asset builder for the flagship manuscript:
  Papers/four_colour_formal_2026/four_colour_formal_2026.tex

1. Traverses the live Lean 4 transitive dependency cone of UnconditionalFourColor.lean,
   computes live module/LOC counts across the repository, decodes DischargingData633 /
   SphericalKirchhoffKarp / CertD05..14 / FastTangleData633 / FastTangleRegistry633,
   computes exact depth-zero vs. rule-only DFS link-word counts and empirical maximum
   post-discharging charges across degrees 5..14, and counts live native_decide axioms.
2. Emits audit_macros.tex and repo-relative paper_metrics.json (zero machine-specific paths).
3. Renders four native 1:1 scale (6.5 in = \\textwidth) publication-grade vector figures
   (figures/fig1..fig4.pdf + 300 DPI .png) using STIX vector math glyphs and strictly
   enforcing clean-scientific-figures rules.
"""

from __future__ import annotations

import argparse
import collections
import json
import math
import re
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec
from matplotlib.lines import Line2D
from matplotlib.patches import Circle, FancyArrowPatch, FancyBboxPatch, Polygon
import numpy as np

REPO = Path(__file__).resolve().parents[2]
PAPER_DIR = REPO / "Papers" / "four_colour_formal_2026"
FIG_DIR = PAPER_DIR / "figures"

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", re.M)

LAYER2_STEMS = {
    "EulerSharp",
    "MinimalFrame",
    "OccToRing",
    "RingChains",
    "RingJordan",
    "SideTriangle",
}


def rel_posix(path: Path) -> str:
    """Return a clean repo-relative POSIX path with zero machine-specific prefixes."""
    resolved = path.resolve()
    if resolved.is_relative_to(REPO):
        return resolved.relative_to(REPO).as_posix()
    return path.name


_CODE_STOP_RE = re.compile(r"/-|--|\"|'")
_BLK_STOP_RE = re.compile(r"/-|-/|\n")
_STR_STOP_RE = re.compile(r'\\|"|\n')


def strip_lean_comments(src: str) -> str:
    """
    Lexical Lean 4 comment and string/char literal stripper.
    Handles arbitrarily nested `/- ... -/` block comments, `--` line comments,
    char literals (`'\\''`, `'\"'`, `'/'`), and escaped string literals (`"\\\\"`, `"\\\""`).
    """
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        if depth > 0:
            m = _BLK_STOP_RE.search(src, i)
            if m is None:
                out.append(" " * (n - i))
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
                break
            pos = m.start()
            if pos > i:
                out.append(" " * (pos - i))
            tok = m.group(0)
            if tok == "\\":
                if pos + 1 < n:
                    out.append(" \n" if src[pos + 1] == "\n" else "  ")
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
                break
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
        if i + 2 < n and src[i + 1] != "\\" and src[i + 1] != "\n" and src[i + 2] == "'":
            out.append("   ")
            i += 3
            continue
        if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
            out.append("    ")
            i += 4
            continue
        out.append("'")
        i += 1
    return "".join(out)


def count_lines(text: str) -> int:
    return text.count("\n") + (1 if text and not text.endswith("\n") else 0)


def scan_repo_lean_files(repo: Path) -> tuple[int, int]:
    """Count all repository .lean files and lines (excluding dot-directories such as .lake/.venv/.build_deps)."""
    n_files = 0
    n_lines = 0
    for p in sorted(repo.rglob("*.lean")):
        rel_parts = p.relative_to(repo).parts
        if (
            any(part.startswith(".") for part in rel_parts)
            or "MathlibTest" in rel_parts
            or "IndustrialIPBenchmarks" in rel_parts
        ):
            continue
        txt = p.read_text(encoding="utf-8", errors="replace")
        n_files += 1
        n_lines += count_lines(txt)
    return n_files, n_lines


def build_search_map(repo: Path) -> tuple[dict[str, str], dict[str, tuple[int, Path]]]:
    """
    Build a map from Lean import names to canonical module keys and `(layer, path)` pairs.
    Supports the consolidated `SimpleGraph/` + `FourColor/` hierarchy.
    """
    alias_to_key: dict[str, str] = {}
    mod_info: dict[str, tuple[int, Path]] = {}

    sg_dir = repo / "SimpleGraph"
    if sg_dir.exists():
        for p in sorted(sg_dir.rglob("*.lean")):
            rel_parts = p.relative_to(sg_dir).parts
            if any(part.startswith(".") for part in rel_parts) or "MathlibTest" in rel_parts:
                continue
            rel = p.relative_to(sg_dir).with_suffix("")
            mod_key = "Mathlib.Combinatorics.SimpleGraph." + ".".join(rel.parts)
            lyr = 2 if p.stem in LAYER2_STEMS else 1
            mod_info[mod_key] = (lyr, p)
            alias_to_key[mod_key] = mod_key
            alias_to_key["SimpleGraph." + ".".join(rel.parts)] = mod_key

    fc_dir = repo / "FourColor"
    if fc_dir.exists():
        for p in sorted(fc_dir.rglob("*.lean")):
            rel_parts = p.relative_to(fc_dir).parts
            if any(part.startswith(".") for part in rel_parts):
                continue
            rel = p.relative_to(fc_dir).with_suffix("")
            mod_key = p.stem
            lyr = 3 if (len(rel_parts) > 1 and rel_parts[0] == "Reducibility") else 4
            mod_info[mod_key] = (lyr, p)
            alias_to_key[mod_key] = mod_key
            alias_to_key[".".join(rel.parts)] = mod_key
            alias_to_key["FourColor." + ".".join(rel.parts)] = mod_key

    return alias_to_key, mod_info


def find_visited_mod(visited: dict[str, tuple[int, Path, int]], *candidates: str) -> tuple[int, Path, int]:
    for c in candidates:
        if c in visited:
            return visited[c]
    raise KeyError(f"None of {candidates} found in visited cone ({len(visited)} modules)")


def detect_live_axioms(
    repo: Path,
    visited: dict[str, tuple[int, Path, int]],
    active_ids: set[int],
    audit_log_override: Path | None = None,
) -> dict:
    """
    Determine exact axiom breakdown for `sphericalMap_four_color`:
    1. If an explicit --audit-log or a fresh referee_kit audit output exists (newer than
       UnconditionalFourColor.lean), parse the untruncated `#print axioms` list directly.
    2. Otherwise, inspect the live Lean source files in the active dependency cone.
    """
    cone_max_mtime = max(path.stat().st_mtime for _, path, _ in visited.values())

    candidate_logs: list[Path] = []
    if audit_log_override is not None:
        candidate_logs.append(audit_log_override)
    for rel in [
        "referee_kit/skeptical_audit_out.txt",
        "referee_kit/audit_out.txt",
    ]:
        p = repo / rel
        if p.exists() and p.stat().st_mtime >= cone_max_mtime:
            candidate_logs.append(p)

    def normalize_ns(ns: str) -> str:
        if ns in ("FastTangleCerts633", "FastTangleCerts586"):
            return "FastTangleCerts633"
        if ns in ("K3SynthDict79", "K3SynthDict74"):
            return "K3SynthDict79"
        if ns in ("VerifiedRot633", "VerifiedRot586"):
            return "VerifiedRot633"
        return ns

    for log_p in candidate_logs:
        if log_p.exists():
            txt = log_p.read_text(encoding="utf-8", errors="replace")
            m = re.search(
                r"'sphericalMap_four_color' depends on axioms:\s*\[(.*?)\]",
                txt,
                flags=re.S,
            )
            if m:
                raw = [a.strip() for a in m.group(1).split(",") if a.strip()]
                std = [a for a in raw if a in ("propext", "Classical.choice", "Quot.sound")]
                nd = [a for a in raw if "._native.native_decide." in a]
                other = [a for a in raw if a not in std and a not in nd]
                by_ns = collections.Counter(normalize_ns(a.split(".")[0]) for a in nd)
                dcheck_nd = by_ns.get("DCheck", 0)
                l4_nd = len(nd) - dcheck_nd
                return {
                    "source": rel_posix(log_p),
                    "total": len(raw),
                    "std": len(std),
                    "native_decide": len(nd),
                    "other": len(other),
                    "layer3_nd": dcheck_nd,
                    "layer4_nd": l4_nd,
                    "by_ns": dict(by_ns),
                }

    # Live source parser across active dependency cone
    by_ns: collections.Counter[str] = collections.Counter()

    freg_path = find_visited_mod(visited, "FastTangleRegistry633", "FastTangleRegistry586")[1]
    freg_txt = strip_lean_comments(freg_path.read_text(encoding="utf-8", errors="replace"))
    uses_dict_backtrack = (
        ("dict79Exec_valid" in freg_txt and "dict79Exec_valid_from_seedK3" not in freg_txt)
        or ("dict74Exec_valid" in freg_txt and "dict74Exec_valid_from_seedK3" not in freg_txt)
    )
    uses_seedk3_in_cone = any(
        tok in freg_txt
        for tok in ("K3SynthDict79", "dict79Exec_valid_from_seedK3", "K3SynthDict74", "dict74Exec_valid_from_seedK3")
    )

    for mod, (_lyr, path, _) in visited.items():
        clean = strip_lean_comments(path.read_text(encoding="utf-8", errors="replace"))
        if "native_decide" not in clean:
            continue

        if mod.startswith("FastTangleCertShard") or mod in ("FastTangleCerts633", "FastTangleCerts586"):
            per_cfg_matches = re.findall(r"theorem\s+cert_(\d+)\b[^:=]*:=\s*by\s+native_decide", clean)
            if per_cfg_matches:
                for cid_s in per_cfg_matches:
                    if int(cid_s) in active_ids:
                        by_ns["FastTangleCerts633"] += 1
            else:
                by_ns["FastTangleCerts633"] += len(re.findall(r"\bby\s+native_decide\b", clean))
            if mod in ("FastTangleCerts633", "FastTangleCerts586") and uses_dict_backtrack:
                if re.search(r"theorem\s+dict(?:79|74)Exec_valid\b[^:=]*:=\s*by\s+native_decide", clean):
                    by_ns["FastTangleCerts633"] += 1

        elif mod.startswith("K3Synth"):
            if uses_seedk3_in_cone:
                by_ns["K3SynthDict79"] += len(re.findall(r"\bby\s+native_decide\b", clean))

        elif mod.startswith("CertPure") or mod == "DischargingPure":
            total_nd = len(re.findall(r"\bby\s+native_decide\b", clean))
            unused_nd = len(re.findall(
                r"theorem\s+(?:phi625Data_all_zero|karpPure_verified|deg16_pure_empty|deg17_pure_empty)\b[^;]*?:=\s*by\s+native_decide",
                clean,
            ))
            by_ns["DischargingPure"] += max(0, total_nd - unused_nd)

        elif mod == "DischargingSoundness":
            by_ns["SimpleGraph"] += len(re.findall(r"\bby\s+native_decide\b", clean))

        elif mod in ("VerifiedRot633", "VerifiedRot586"):
            total_nd = len(re.findall(r"\bby\s+native_decide\b", clean))
            unused_585 = len(re.findall(r"theorem\s+checkRot585_ok\b[^;]*?:=\s*by\s+native_decide", clean))
            by_ns["VerifiedRot633"] += max(0, total_nd - unused_585)

        elif mod == "DCheckRingMeet":
            by_ns["DCheck"] += len(re.findall(r"\bby\s+native_decide\b", clean))

        elif mod == "DCheckR1":
            per_r = re.findall(r"theorem\s+(check\d+)\b[^;]*?:=\s*by\s+native_decide", clean)
            if per_r:
                for name in per_r:
                    if int(name.replace("check", "")) <= 9:
                        by_ns["DCheck"] += 1
            else:
                by_ns["DCheck"] += len(re.findall(r"\bby\s+native_decide\b", clean))

    nd_total = sum(by_ns.values())
    dcheck_nd = by_ns.get("DCheck", 0)
    return {
        "source": "live_lean_cone",
        "total": 3 + nd_total,
        "std": 3,
        "native_decide": nd_total,
        "other": 0,
        "layer3_nd": dcheck_nd,
        "layer4_nd": nd_total - dcheck_nd,
        "seedk3_in_main_cone": uses_seedk3_in_cone,
        "by_ns": dict(by_ns),
    }


# ---------------------------------------------------------------------------
# Live Discharging Rule & Symbolic Upper-Bound Evaluators (for exact metrics)
# ---------------------------------------------------------------------------
def parse_and_expand_rules(ddata_txt: str) -> tuple[list[tuple[bool, int, int]], list[tuple[int, int, tuple]]]:
    schemas_meta: list[tuple[bool, int, int]] = []
    rules: list[tuple[int, int, tuple]] = []
    for m in re.finditer(r"⟨(true|false)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*\[([^\]]*)\]⟩", ddata_txt):
        achiral = m.group(1) == "true"
        nU = int(m.group(2))
        w = int(m.group(3))
        conds_s = m.group(4).strip()
        conds = []
        if conds_s:
            for part in conds_s.split(","):
                toks = part.strip().split()
                conds.append((toks[0], [int(x) for x in toks[1:]]))
        schemas_meta.append((achiral, nU, w))

        sp = [(5, 9)] * nU
        hat = [(5, 9)] * nU
        fans: list[list[tuple[int, int]]] = [[] for _ in range(nU)]
        for kind, nums in conds:
            if kind == ".sp":
                k, lo, hi = nums
                sp[k] = (lo, hi)
            elif kind == ".hat":
                k, lo, hi = nums
                hat[k] = (lo, hi)
        for kind, nums in conds:
            if kind == ".fan":
                k, fi, lo, hi = nums
                nf = sp[k][0] - 5
                if not fans[k]:
                    fans[k] = [(5, 9)] * nf
                fans[k][fi] = (lo, hi)
        su = tuple((sp[k], hat[k], tuple(fans[k])) for k in range(nU))
        rules.append((nU, w, su))
        if not achiral:
            msu = tuple(
                (
                    su[(4 + 2 * nU - k) % nU][0],
                    su[(5 + 2 * nU - k) % nU][1],
                    tuple(reversed(su[(4 + 2 * nU - k) % nU][2])),
                )
                for k in range(nU)
            )
            rules.append((nU, w, msu))
    return schemas_meta, rules


def _npriv(L: int) -> int:
    return 0 if L == 5 else (3 if L >= 9 else L - 5)


def _site_key(c: int) -> tuple[int, int, int]:
    if c < 200:
        return (c - 100, 0, 0)
    if c < 300:
        return ((c - 200) // 3, 1, (c - 200) % 3)
    if c < 400:
        return (1000 + (c - 300), 2, 0)
    return (2000 + (c - 400) // 3, 3, (c - 400) % 3)


def build_symbolic_ub(rules: list, d: int, link: list[int]) -> tuple[list, list]:
    r2_base = [0] * (d + 1)
    for u in range(d):
        r2_base[u + 1] = r2_base[u] + _npriv(link[u]) + 1
    m_r2 = r2_base[d]

    def sym_spoke(is_out: bool, i: int, sj: int):
        if is_out:
            return ("c", link[(i + sj) % d])
        L = link[i]
        im1, ip1 = (i - 1) % d, (i + 1) % d
        if sj == 0:
            return ("c", min(d, 9))
        if sj == 1:
            return ("c", link[im1])
        if sj == L - 1:
            return ("c", link[ip1])
        if sj == 2:
            return ("v", 100 + im1)
        if sj == L - 2:
            return ("v", 100 + i)
        return ("v", 200 + 3 * i + (sj - 3))

    def sym_hat(is_out: bool, i: int, sj: int):
        if is_out:
            k = (i + sj) % d
            return ("v", 100 + (k - 1) % d)
        L = link[i]
        im1, im2, ip1, ip2 = (i - 1) % d, (i - 2) % d, (i + 1) % d, (i + 2) % d
        if sj == 0:
            return ("c", link[ip2])
        if sj == 1:
            return ("c", link[im2])
        if sj == L - 1:
            return ("v", 100 + ip1 if link[ip1] == 5 else 200 + 3 * ip1)
        if sj == 2:
            return ("v", 100 + im2 if link[im1] == 5 else 200 + 3 * im1 + (_npriv(link[im1]) - 1))
        return ("v", 300 + r2_base[i] + (sj - 3))

    def sym_fan(is_out: bool, i: int, sj: int, nf: int, fi: int):
        if is_out:
            k = (i + sj) % d
            Lk = link[k]
            return ("v", 200 + 3 * k + fi) if (6 <= Lk <= 8 and fi < Lk - 5) else ("x", 0)
        L = link[i]
        im1, im2, ip1 = (i - 1) % d, (i - 2) % d, (i + 1) % d
        if sj == 0:
            return ("c", link[(i + 3 + fi) % d]) if (6 <= d <= 8 and fi < d - 5) else ("x", 0)
        if sj == 1:
            Lm1 = link[im1]
            if 6 <= Lm1 <= 8 and fi < Lm1 - 5:
                return ("v", 100 + im2 if fi == 0 else 200 + 3 * im1 + (fi - 1))
            return ("x", 0)
        if sj == L - 1:
            Lp1 = link[ip1]
            if 6 <= Lp1 <= 8 and fi < Lp1 - 5:
                return ("v", 200 + 3 * ip1 + (fi + 1) if fi + 1 < Lp1 - 5 else 100 + ip1)
            return ("x", 0)
        if sj == 2:
            mc = r2_base[i]
            mp = (mc + m_r2 - 1) % m_r2
            return ("v", 300 + mp if fi == 0 else 400 + 3 * mc + (fi - 1))
        if sj == L - 2:
            mc = r2_base[ip1]
            return ("v", 400 + 3 * mc + fi if fi + 1 < nf else 300 + mc)
        mc = r2_base[i] + (sj - 2)
        return ("v", 400 + 3 * mc + fi)

    def fit_rule(is_out: bool, i: int, rule):
        nU, w, su = rule
        if is_out and nU != d:
            return None
        if not is_out and nU != link[i]:
            return None
        conds: dict[int, tuple[int, int]] = {}

        def add_test(sd, r):
            if r == (5, 9):
                return True
            kind, val = sd
            if kind == "x":
                return False
            if kind == "c":
                return r[0] <= val <= r[1]
            prev = conds.get(val, (5, 9))
            nlo, nhi = max(prev[0], r[0]), min(prev[1], r[1])
            if nlo > nhi:
                return False
            conds[val] = (nlo, nhi)
            return True

        for j in range(nU):
            sj = (nU - 2 + j) % nU
            sp, hat, fans = su[j]
            if not add_test(sym_spoke(is_out, i, sj), sp):
                return None
            if not add_test(sym_hat(is_out, i, sj), hat):
                return None
            for fi, rf in enumerate(fans):
                if not add_test(sym_fan(is_out, i, sj, len(fans), fi), rf):
                    return None
        return (w, tuple(sorted(conds.items())))

    plus_l, minus_l = [], []
    for i in range(d):
        if 5 <= d <= 8:
            for r in rules:
                res = fit_rule(True, i, r)
                if res is not None:
                    minus_l.append(res)
        if link[i] <= 8:
            for r in rules:
                res = fit_rule(False, i, r)
                if res is not None:
                    plus_l.append(res)
    return plus_l, minus_l


def cp3_val(b: int, c: int, d: int) -> int:
    b5 = lambda x: 2 if x == 0 else (1 if x == 1 else 0)
    b6 = lambda x: 3 if x == 0 else (2 if x == 1 else 0)
    if c == 0:
        return 2 + b5(b) + b5(d)
    if c == 1:
        return b6(b) + b6(d)
    if c == 2:
        if b <= 1 and d <= 1:
            return b6(b) + b6(d)
        if (b == 0 and d == 2) or (b == 2 and d == 0):
            return 3
        if b <= 1 or d <= 1:
            return 2
        return 0
    if c == 3:
        return 4 if (b == 0 and d == 0) else 0
    return 0


def exact_max_c1_for_word(d: int, plus_l: list, minus_l: list, cur_best: int) -> int:
    """Exact maximum symbolic post-discharging charge (scale M=10) over {5..9}^nv."""
    base = 10 * (6 - d)
    init_p = sum(w for w, _ in plus_l)
    init_m = sum(w for w, cs in minus_l if not cs)
    if base + init_p - init_m <= cur_best:
        return cur_best
    allc = plus_l + minus_l
    vars_sorted = sorted({vc for _, cs in allc for vc, _ in cs}, key=_site_key)
    nv = len(vars_sorted)
    if nv == 0:
        return max(cur_best, base + init_p - init_m)
    var_pos = {vc: k for k, vc in enumerate(vars_sorted)}

    classes = []
    for vc in vars_sorted:
        ts = [(lo, hi) for _, cs in allc for v, (lo, hi) in cs if v == vc]
        pat = lambda x: tuple(lo <= x <= hi for lo, hi in ts)
        p9 = pat(9)
        c9 = tuple(x for x in (5, 6, 7, 8, 9) if pat(x) == p9)
        singles = [(x,) for x in (5, 6, 7, 8) if pat(x) != p9]
        classes.append([c9] + singles)

    w_plus = [w for w, _ in plus_l]
    w_minus = [w for w, _ in minus_l]
    nP = len(plus_l)
    kill_p, keep_p, keep_m, finish_m = [], [], [], [0] * nv
    for k, vc in enumerate(vars_sorted):
        kp_row, dp_row, km_row = [], [], []
        for S in classes[k]:
            rep = S[0]
            kl = 0
            for t, (_, cs) in enumerate(plus_l):
                if any(v == vc and not (lo <= rep <= hi) for v, (lo, hi) in cs):
                    kl |= 1 << t
            dp_row.append(kl)
            kp_row.append(((1 << nP) - 1) ^ kl)
            km = 0
            for t, (_, cs) in enumerate(minus_l):
                if cs and not any(v == vc and not (lo <= rep <= hi) for v, (lo, hi) in cs):
                    km |= 1 << t
            km_row.append(km)
        kill_p.append(dp_row)
        keep_p.append(kp_row)
        keep_m.append(km_row)

    init_alive_m = 0
    for t, (_, cs) in enumerate(minus_l):
        if cs:
            init_alive_m |= 1 << t
            finish_m[max(var_pos[v] for v, _ in cs)] |= 1 << t

    def sum_bits(mask: int, ws: list[int]) -> int:
        s = 0
        while mask:
            lsb = mask & -mask
            s += ws[lsb.bit_length() - 1]
            mask ^= lsb
        return s

    best = cur_best

    def dfs(dep: int, cur_p: int, cur_m: int, ap: int, am: int) -> None:
        nonlocal best
        if base + cur_p - cur_m <= best:
            return
        if dep == nv:
            best = base + cur_p - cur_m
            return
        for b in range(len(classes[dep])):
            dead_p = ap & kill_p[dep][b]
            np_val = cur_p - sum_bits(dead_p, w_plus)
            nap = ap & keep_p[dep][b]
            nam = am & keep_m[dep][b]
            nm_val = cur_m + sum_bits(nam & finish_m[dep], w_minus)
            dfs(dep + 1, np_val, nm_val, nap, nam)

    dfs(0, init_p, init_m, (1 << nP) - 1, init_alive_m)
    return best


def parse_prime_tangle_metrics(fdata_txt: str, active_ids: set[int]) -> dict:
    """Dynamically parse all prime tangle counts, canonical table entries, and reuse frequencies."""
    m_dict = re.search(r"def\s+dict(?:79|74)Exec\s*:\s*PrimeDict\s*:=\s*\{(.*?)\}", fdata_txt, re.S)
    if m_dict is None:
        return {
            "prime_tables": 0,
            "prime_caps_l": 0,
            "prime_bimods": 0,
            "prime_caps_r": 0,
            "prime_base_tables": 0,
            "prime_entries": 0,
            "prime_base_entries": 0,
            "tangle_factor_instances": 0,
            "tangle_reuse_ranked": [],
        }
    dbody = m_dict.group(1)
    caps_l_names = re.findall(r"\bcapL_\d+\b", dbody)
    bimod_names = re.findall(r"\bbimod_\d+\b", dbody)
    caps_r_names = re.findall(r"\bcapR_\d+\b", dbody)

    atom_entries: dict[str, int] = {}
    bimod_has_int_tri: dict[str, bool] = {}

    for m in re.finditer(
        r"def\s+((?:capL|bimod|capR)_\d+)\s*:\s*(?:CapAtomSpec|BimodAtomSpec)\s*:=\s*\{(.*?)\}\n",
        fdata_txt,
        re.S,
    ):
        aname, body = m.group(1), m.group(2)
        ct_m = re.search(r"canonTable\s*:=\s*#\[(.*)\]", body, re.S)
        assert ct_m is not None, f"Missing canonTable in {aname}"
        ct_s = ct_m.group(1)
        if aname.startswith("bimod_"):
            atom_entries[aname] = len(re.findall(r"\(\d+\s*,\s*#\[", ct_s))
            ia_m = re.search(r"intAdj\s*:=\s*(#\[(?:#\[[^\]]*\]\s*,?\s*)*\])", body)
            assert ia_m is not None
            parts = [
                [int(x) for x in p.split(",") if x.strip()]
                for p in re.findall(r"#\[([^\[\]]*)\]", ia_m.group(1)[2:-1])
            ]
            has_tri = any(
                w in parts[u] and w in parts[v]
                for u in range(len(parts))
                for v in parts[u]
                if u < v
                for w in parts[u]
                if v < w
            )
            bimod_has_int_tri[aname] = has_tri
        else:
            atom_entries[aname] = len(re.findall(r"\(\d+\s*,\s*\d+\)", ct_s))

    prime_caps_l = len(caps_l_names)
    prime_bimods = len(bimod_names)
    prime_caps_r = len(caps_r_names)
    prime_tables = prime_caps_l + prime_bimods + prime_caps_r

    base_bimod_names = [b for b in bimod_names if bimod_has_int_tri[b]]
    prime_base_tables = prime_caps_l + len(base_bimod_names) + prime_caps_r

    prime_entries = sum(atom_entries[a] for a in caps_l_names + bimod_names + caps_r_names)
    prime_base_entries = sum(atom_entries[a] for a in caps_l_names + base_bimod_names + caps_r_names)

    # Reuse across active configurations (`word_<i>` and `bword_<i>`)
    use_L: collections.Counter[int] = collections.Counter()
    use_M: collections.Counter[int] = collections.Counter()
    use_R: collections.Counter[int] = collections.Counter()

    for m in re.finditer(
        r"def\s+word_(\d+)\s*:\s*GluingWordSpec\s*:=\s*\{\s*lIdx\s*:=\s*(\d+).*?mids\s*:=\s*#\[([^\]]*)\].*?rIdx\s*:=\s*(\d+)",
        fdata_txt,
        re.S,
    ):
        cid = int(m.group(1))
        if cid in active_ids:
            use_L[int(m.group(2))] += 1
            for mid_s in re.findall(r"\((\d+)\s*,", m.group(3)):
                use_M[int(mid_s)] += 1
            use_R[int(m.group(4))] += 1

    for m in re.finditer(
        r"def\s+bword_(\d+)\s*:\s*BowtieWordSpec\s*:=\s*\{\s*rIdx1\s*:=\s*(\d+).*?rIdx2\s*:=\s*(\d+)",
        fdata_txt,
        re.S,
    ):
        cid = int(m.group(1))
        if cid in active_ids:
            use_R[int(m.group(2))] += 1
            use_R[int(m.group(3))] += 1

    reuse_records = []
    for i in range(prime_caps_l):
        reuse_records.append({"kind": "L", "id": f"L_{i:02d}", "uses": use_L[i]})
    for i in range(prime_bimods):
        reuse_records.append({"kind": "M", "id": f"M_{i:02d}", "uses": use_M[i]})
    for i in range(prime_caps_r):
        reuse_records.append({"kind": "R", "id": f"R_{i:02d}", "uses": use_R[i]})
    reuse_records.sort(key=lambda r: (-r["uses"], r["kind"], r["id"]))

    return {
        "prime_tables": prime_tables,
        "prime_caps_l": prime_caps_l,
        "prime_bimods": prime_bimods,
        "prime_caps_r": prime_caps_r,
        "prime_base_tables": prime_base_tables,
        "prime_entries": prime_entries,
        "prime_base_entries": prime_base_entries,
        "tangle_factor_instances": sum(r["uses"] for r in reuse_records),
        "tangle_reuse_ranked": reuse_records,
    }


def collect_metrics(audit_log_override: Path | None = None) -> dict:
    repo_files_scanned, repo_lines_scanned = scan_repo_lean_files(REPO)
    alias_to_key, mod_info = build_search_map(REPO)

    visited: dict[str, tuple[int, Path, int]] = {}
    start_key = alias_to_key["UnconditionalFourColor"]
    queue = [start_key]
    while queue:
        m = queue.pop(0)
        if m in visited or m not in mod_info:
            continue
        layer, path = mod_info[m]
        txt = path.read_text(encoding="utf-8", errors="replace")
        visited[m] = (layer, path, count_lines(txt))
        for imp in IMPORT_RE.findall(strip_lean_comments(txt)):
            if imp in alias_to_key:
                k = alias_to_key[imp]
                if k not in visited:
                    queue.append(k)

    layer_files = collections.Counter()
    layer_loc = collections.Counter()
    for _, (lyr, _, loc) in visited.items():
        layer_files[lyr] += 1
        layer_loc[lyr] += loc

    novel_core_mods = {
        "SingleRuleK3",
        "PlanarSpanFarkas",
        "TwoConeFarkas",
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
        *(f"CertPure{i}" for i in range(4)),
        *(f"PureCerts{i:02d}" for i in range(64)),
        *(p.stem for p in (REPO / "FourColor/Discharging").glob("Damped*.lean")
          if p.stem not in ("DampedB2Core", "DampedB2Soundness")),
        *(p.stem for p in (REPO / "FourColor/Discharging").glob("H9Deg*.lean")),
    }
    tier_files = collections.Counter()
    tier_loc = collections.Counter()
    for mod, (lyr, _, loc) in visited.items():
        tier = (
            "classical" if lyr in (1, 2, 3)
            else "novel" if mod in novel_core_mods
            else "data" if mod in cert_data_mods
            else "bridge"
        )
        tier_files[tier] += 1
        tier_loc[tier] += loc

    # Decode human-readable `schemas35` & closed-form 3-gram cpVal & CertD05..14
    ddata_path = find_visited_mod(visited, "DischargingData633", "DischargingData586")[1]
    ddata_txt = ddata_path.read_text(encoding="utf-8", errors="replace")
    schemas_meta, rules = parse_and_expand_rules(ddata_txt)
    assert len(schemas_meta) == 35, f"Expected 35 schemas, got {len(schemas_meta)}"

    scale_m_match = re.search(r"def\s+scaleM(?:10|586|633)\s*:\s*Int\s*:=\s*(\d+)", ddata_txt)
    scale_M = int(scale_m_match.group(1)) if scale_m_match else 10

    cp3125 = [
        cp3_val(b, c, d)
        for _a in range(5)
        for b in range(5)
        for c in range(5)
        for d in range(5)
        for _e in range(5)
    ]
    karp_lambda = max(cp3125)

    def h3(s: str, p: int) -> tuple[int, int]:
        return int(s[p : p + 3], 16), p + 3

    rule_nU_counts: collections.Counter[int] = collections.Counter()
    n_rules = 0
    for ach, nu, _w in schemas_meta:
        mult = 1 if ach else 2
        rule_nU_counts[nu] += mult
        n_rules += mult
    assert len(rules) == n_rules

    dis_dir = ddata_path.parent
    shard_stats: dict[int, tuple[int, int, int]] = {}
    words_depth_zero = 0
    words_rule_dfs = 0
    empirical_max_c1: dict[int, float] = {}
    wild_stats: dict[int, tuple[int, int, int, int]] = {}

    ref_dir = REPO / "referee_kit"
    if str(ref_dir) not in sys.path:
        sys.path.insert(0, str(ref_dir))
    import generate_from_first_principles as gfp

    for d in range(5, 16):
        # Count live pure-kernel discharging shard metrics (Damped* 1-root mutex-clique)
        dr_p = dis_dir / f"DampedRules{d:02d}.lean"
        if dr_p.exists():
            dr_txt = dr_p.read_text(encoding="utf-8")
            dd_txt = (dis_dir / f"DampedDeg{d:02d}.lean").read_text(encoding="utf-8")
            n_wemb = len(re.findall(r"^\s*\(\d+,\s*\[[^\n]*,\s*(?:true|false),", dr_txt, re.M))
            gauge_files = sorted(dis_dir.glob(f"DampedGauge{d:02d}_*.lean"))
            emb_files = sorted(dis_dir.glob(f"DampedEmb{d:02d}_*.lean"))
            n_whb = 0
            n_wleaves = (
                dd_txt.count(".Z")
                + dd_txt.count("(.E ")
                + dd_txt.count("(.C ")
                + dd_txt.count("(.G ")
            )
            for gf in gauge_files:
                gtxt = gf.read_text(encoding="utf-8")
                n_whb += len(re.findall(r"^\s*\(\[\(", gtxt, re.M))
                n_wleaves += (
                    gtxt.count(".Z")
                    + gtxt.count("(.E ")
                    + gtxt.count("(.C ")
                    + gtxt.count("(.G ")
                )
            n_wfiles = 2 + len(gauge_files) + len(emb_files)
            wild_stats[d] = (n_whb, n_wemb, n_wleaves, n_wfiles)
        else:
            h9_base = dis_dir / f"H9Deg{d:02d}Base.lean"
            h9_main = dis_dir / f"H9Deg{d:02d}.lean"
            h9_shards = sorted(dis_dir.glob(f"H9Deg{d:02d}_*.lean"))
            src_emb = h9_base if h9_base.exists() else h9_main
            n_wemb = 0
            if src_emb.exists():
                etxt = src_emb.read_text(encoding="utf-8")
                n_wemb = len(re.findall(r"^\s*\(\d+,\s*\[[^\n]*,\s*(?:true|false),", etxt, re.M))
            n_wfiles = (1 if h9_main.exists() else 0) + (1 if h9_base.exists() else 0) + len(h9_shards)
            wild_stats[d] = (0, n_wemb, 0, n_wfiles)

        words_d = gfp.gen_expected_words(d)
        n_words = len(words_d)
        if n_words == 0:
            shard_stats[d] = (0, 0, 0)
        else:
            imm_nonpos = 0
            with_embs = 0
            best_c1 = exact_max_c1_for_word(d, *build_symbolic_ub(rules, d, [5] * d), -10**9)
            for lk in words_d:
                lk_list = list(lk)
                plus_l, minus_l = build_symbolic_ub(rules, d, lk_list)
                ub0 = (
                    10 * (6 - d)
                    + sum(w for w, _ in plus_l)
                    - sum(w for w, cs in minus_l if not cs)
                )
                if ub0 <= 0:
                    imm_nonpos += 1
                    words_depth_zero += 1
                elif exact_max_c1_for_word(d, plus_l, minus_l, 0) <= 0:
                    imm_nonpos += 1
                    words_rule_dfs += 1
                else:
                    with_embs += 1

                cyc_ceil = 10 * (6 - d) + sum(
                    cp3_val(lk_list[(i - 1) % d] - 5, lk_list[i] - 5, lk_list[(i + 1) % d] - 5)
                    for i in range(d)
                )
                if cyc_ceil > best_c1:
                    best_c1 = exact_max_c1_for_word(d, plus_l, minus_l, best_c1)

            shard_stats[d] = (n_words, imm_nonpos, with_embs)
            empirical_max_c1[d] = best_c1 / float(scale_M)

    # FastTangleRegistry633 & FastTangleData633
    freg_path = find_visited_mod(visited, "FastTangleRegistry633", "FastTangleRegistry586")[1]
    fdata_path = find_visited_mod(visited, "FastTangleData633", "FastTangleData586")[1]
    freg_txt = freg_path.read_text(encoding="utf-8", errors="replace")
    fdata_txt = fdata_path.read_text(encoding="utf-8", errors="replace")

    cf_rm = {}
    for m_cf in re.finditer(r"def\s+cf_(\d+)\s*:\s*Conf\s*:=\s*\{[^}]*?\br\s*:=\s*(\d+),\s*m\s*:=\s*(\d+)", fdata_txt):
        cf_rm[int(m_cf.group(1))] = (int(m_cf.group(2)), int(m_cf.group(3)))

    reg_split = re.split(r"def\s+fastTangleRegistry(?:633|586)\s*:", freg_txt, maxsplit=1)
    assert len(reg_split) == 2, "Missing fastTangleRegistry633 definition"
    reg_block = reg_split[1]
    if "def fastTangleRegistry585 :" in reg_block:
        reg_block = reg_block.split("def fastTangleRegistry585 :")[0]

    d_ids = [int(x) for x in re.findall(r"(?:fastEntry_|pureEntry_)(\d+)", re.search(r"D\s*:=\s*\[(.*?)\]", reg_block, re.S).group(1))]
    m_cf_blk = re.search(r"CF\s*:=\s*\[(.*?)\]", reg_block, re.S)
    if m_cf_blk is not None:
        cf_ids = [int(x) for x in re.findall(r"(?:fastEntry_|pureEntry_)(\d+)", m_cf_blk.group(1))]
        cm_ids = [int(x) for x in re.findall(r"(?:fastEntry_|pureEntry_)(\d+)", re.search(r"CM\s*:=\s*\[(.*?)\]", reg_block, re.S).group(1))]
    else:
        c_ids = [int(x) for x in re.findall(r"(?:fastEntry_|pureEntry_)(\d+)", re.search(r"C\s*:=\s*\[(.*?)\]", reg_block, re.S).group(1))]
        lbl_map: dict[int, list[int]] = {}
        for m_lb in re.finditer(r"def\s+lbl_(\d+)\s*:\s*List\s+(?:Nat|ℕ)\s*:=\s*\[([^\]]*)\]", fdata_txt):
            lbl_map[int(m_lb.group(1))] = [int(x.strip()) for x in m_lb.group(2).split(",") if x.strip()]
        cf_ids, cm_ids = [], []
        for cid in c_ids:
            r_c, m_c = cf_rm[cid]
            lb = lbl_map.get(cid, [])
            if len(set(lb[m_c : m_c + r_c])) == r_c:
                cf_ids.append(cid)
            else:
                cm_ids.append(cid)
    active_ids = set(d_ids) | set(cf_ids) | set(cm_ids)
    assert len(active_ids) in (586, 633)

    linear_d = len(re.findall(r"mkFastLinearDEntry|mkPureLinearDEntry", freg_txt))
    bowtie_d = len(re.findall(r"mkFastBowtieDEntry|mkPureBowtieDEntry", freg_txt))
    wheel_d = len(re.findall(r"mkFastWheelDEntry|mkPureWheelDEntry|mkPureTraceDEntry", freg_txt))

    ring_d = collections.Counter(cf_rm[i][0] for i in d_ids)
    ring_cf = collections.Counter(cf_rm[i][0] for i in cf_ids)
    ring_cm = collections.Counter(cf_rm[i][0] for i in cm_ids)
    rings = sorted({cf_rm[i][0] for i in active_ids})
    m_vals = [cf_rm[i][1] for i in active_ids]

    prime_info = parse_prime_tangle_metrics(fdata_txt, active_ids)
    axioms = detect_live_axioms(REPO, visited, active_ids, audit_log_override)

    total_words = sum(v[0] for v in shard_stats.values())
    total_imm = sum(v[1] for v in shard_stats.values())
    total_emb = sum(v[2] for v in shard_stats.values())
    assert words_depth_zero + words_rule_dfs == total_imm, (
        f"Mismatch: {words_depth_zero} + {words_rule_dfs} != {total_imm}"
    )

    return {
        "repo_lean_files_scanned": repo_files_scanned,
        "repo_lean_lines_scanned": repo_lines_scanned,
        "cone_files_by_layer": {str(k): layer_files[k] for k in (1, 2, 3, 4)},
        "cone_loc_by_layer": {str(k): layer_loc[k] for k in (1, 2, 3, 4)},
        "cone_files_by_tier": {k: tier_files[k] for k in ("novel", "data", "bridge", "classical")},
        "cone_loc_by_tier": {k: tier_loc[k] for k in ("novel", "data", "bridge", "classical")},
        "layer4_proof_files": tier_files["novel"] + tier_files["bridge"],
        "layer4_proof_loc": tier_loc["novel"] + tier_loc["bridge"],
        "cone_files_total": sum(layer_files.values()),
        "cone_loc_total": sum(layer_loc.values()),
        "rules_schemas": len(schemas_meta),
        "rules_count": n_rules,
        "rule_nU_counts": {str(k): rule_nU_counts[k] for k in (5, 6, 7, 8)},
        "scale_M": scale_M,
        "karp_lambda": karp_lambda,
        "cp3125_max": max(cp3125),
        "cp3125_min": min(cp3125),
        "cp3125_zero_cnt": sum(1 for x in cp3125 if x == 0),
        "cp3125_1512_cnt": sum(1 for x in cp3125 if x == karp_lambda),
        "shard_stats": {str(k): list(v) for k, v in shard_stats.items()},
        "wild_stats": {str(k): list(v) for k, v in wild_stats.items()},
        "wild_hbs_total": sum(v[0] for v in wild_stats.values()),
        "wild_embs_total": sum(v[1] for v in wild_stats.values()),
        "wild_leaves_total": sum(v[2] for v in wild_stats.values()),
        "wild_shard_files": sum(v[3] for v in wild_stats.values()),
        "empirical_max_c1": {str(k): v for k, v in empirical_max_c1.items()},
        "total_words": total_words,
        "words_5_8": sum(shard_stats[d][0] for d in range(5, 9)),
        "words_9_15": sum(shard_stats[d][0] for d in range(9, 16)),
        "total_imm_nonpos": total_imm,
        "words_depth_zero": words_depth_zero,
        "words_rule_dfs": words_rule_dfs,
        "total_emb_words": total_emb,
        "active_cfgs": len(active_ids),
        "strata": {
            "D": len(d_ids),
            "CF": len(cf_ids),
            "CM": len(cm_ids),
            "linear_D": linear_d,
            "bowtie_D": bowtie_d,
            "wheel_D": wheel_d,
        },
        "prime_tangles": {
            "tables": prime_info["prime_tables"],
            "caps_l": prime_info["prime_caps_l"],
            "bimods": prime_info["prime_bimods"],
            "caps_r": prime_info["prime_caps_r"],
            "base_tables": prime_info["prime_base_tables"],
            "entries": prime_info["prime_entries"],
            "base_entries": prime_info["prime_base_entries"],
            "factor_instances": prime_info["tangle_factor_instances"],
        },
        "tangle_reuse_ranked": prime_info["tangle_reuse_ranked"],
        "ring_range": [min(rings), max(rings)],
        "m_range": [min(m_vals), max(m_vals)],
        "ring_d": {str(r): ring_d[r] for r in range(min(rings), max(rings) + 1)},
        "ring_cf": {str(r): ring_cf[r] for r in range(min(rings), max(rings) + 1)},
        "ring_cm": {str(r): ring_cm[r] for r in range(min(rings), max(rings) + 1)},
        "axioms": axioms,
    }


def fmt_int(n: int) -> str:
    return f"{n:,}".replace(",", "{,}")


def write_macros(metrics: dict) -> None:
    ax = metrics["axioms"]
    by_ns = ax["by_ns"]
    c_files = metrics["cone_files_by_layer"]
    c_loc = metrics["cone_loc_by_layer"]
    r_nu = metrics["rule_nU_counts"]
    st = metrics["strata"]
    pt = metrics["prime_tangles"]

    nd_tangle = (
        by_ns.get("FastTangleCerts633", 0)
        + by_ns.get("FastTangleCerts586", 0)
        + by_ns.get("K3SynthDict79", 0)
        + by_ns.get("K3SynthDict74", 0)
    )
    nd_vrot = by_ns.get("VerifiedRot633", 0) + by_ns.get("VerifiedRot586", 0)

    lines = [
        "% Auto-generated by build_paper_assets.py — DO NOT EDIT BY HAND",
        f"\\newcommand{{\\RepoLeanFiles}}{{{fmt_int(metrics['repo_lean_files_scanned'])}}}",
        f"\\newcommand{{\\RepoLeanLOC}}{{{fmt_int(metrics['repo_lean_lines_scanned'])}}}",
        f"\\newcommand{{\\ConeTotalFiles}}{{{fmt_int(metrics['cone_files_total'])}}}",
        f"\\newcommand{{\\ConeTotalLOC}}{{{fmt_int(metrics['cone_loc_total'])}}}",
        f"\\newcommand{{\\LayerOneFiles}}{{{fmt_int(c_files['1'])}}}",
        f"\\newcommand{{\\LayerOneLOC}}{{{fmt_int(c_loc['1'])}}}",
        f"\\newcommand{{\\LayerTwoFiles}}{{{fmt_int(c_files['2'])}}}",
        f"\\newcommand{{\\LayerTwoLOC}}{{{fmt_int(c_loc['2'])}}}",
        f"\\newcommand{{\\LayerThreeFiles}}{{{fmt_int(c_files['3'])}}}",
        f"\\newcommand{{\\LayerThreeLOC}}{{{fmt_int(c_loc['3'])}}}",
        f"\\newcommand{{\\LayerFourFiles}}{{{fmt_int(c_files['4'])}}}",
        f"\\newcommand{{\\LayerFourLOC}}{{{fmt_int(c_loc['4'])}}}",
        f"\\newcommand{{\\LayerOneTwoFiles}}{{{fmt_int(c_files['1'] + c_files['2'])}}}",
        f"\\newcommand{{\\LayerOneTwoLOC}}{{{fmt_int(c_loc['1'] + c_loc['2'])}}}",
        f"\\newcommand{{\\NovelCoreFiles}}{{{fmt_int(metrics['cone_files_by_tier']['novel'])}}}",
        f"\\newcommand{{\\NovelCoreLOC}}{{{fmt_int(metrics['cone_loc_by_tier']['novel'])}}}",
        f"\\newcommand{{\\CertDataFiles}}{{{fmt_int(metrics['cone_files_by_tier']['data'])}}}",
        f"\\newcommand{{\\CertDataLOC}}{{{fmt_int(metrics['cone_loc_by_tier']['data'])}}}",
        f"\\newcommand{{\\BridgeFiles}}{{{fmt_int(metrics['cone_files_by_tier']['bridge'])}}}",
        f"\\newcommand{{\\BridgeLOC}}{{{fmt_int(metrics['cone_loc_by_tier']['bridge'])}}}",
        f"\\newcommand{{\\LayerFourProofFiles}}{{{fmt_int(metrics['layer4_proof_files'])}}}",
        f"\\newcommand{{\\LayerFourProofLOC}}{{{fmt_int(metrics['layer4_proof_loc'])}}}",
        f"\\newcommand{{\\ClassicalFiles}}{{{fmt_int(metrics['cone_files_by_tier']['classical'])}}}",
        f"\\newcommand{{\\ClassicalLOC}}{{{fmt_int(metrics['cone_loc_by_tier']['classical'])}}}",
        f"\\newcommand{{\\NumRules}}{{{fmt_int(metrics['rules_count'])}}}",
        f"\\newcommand{{\\RulesDegFive}}{{{fmt_int(r_nu['5'])}}}",
        f"\\newcommand{{\\RulesDegSix}}{{{fmt_int(r_nu['6'])}}}",
        f"\\newcommand{{\\RulesDegSeven}}{{{fmt_int(r_nu['7'])}}}",
        f"\\newcommand{{\\RulesDegEight}}{{{fmt_int(r_nu['8'])}}}",
        f"\\newcommand{{\\ScaleM}}{{{fmt_int(metrics['scale_M'])}}}",
        f"\\newcommand{{\\KarpMax}}{{{fmt_int(metrics['karp_lambda'])}}}",
        f"\\newcommand{{\\KarpZeroCnt}}{{{fmt_int(metrics['cp3125_zero_cnt'])}}}",
        f"\\newcommand{{\\KarpCeilCnt}}{{{fmt_int(metrics['cp3125_1512_cnt'])}}}",
        f"\\newcommand{{\\TotalLinkWords}}{{{fmt_int(metrics['total_words'])}}}",
        f"\\newcommand{{\\WordsSmallDeg}}{{{fmt_int(metrics['words_5_8'])}}}",
        f"\\newcommand{{\\WordsLargeDeg}}{{{fmt_int(metrics['words_9_15'])}}}",
        f"\\newcommand{{\\TotalImmWords}}{{{fmt_int(metrics['total_imm_nonpos'])}}}",
        f"\\newcommand{{\\WordsDepthZero}}{{{fmt_int(metrics['words_depth_zero'])}}}",
        f"\\newcommand{{\\WordsRuleDFS}}{{{fmt_int(metrics['words_rule_dfs'])}}}",
        f"\\newcommand{{\\TotalEmbWords}}{{{fmt_int(metrics['total_emb_words'])}}}",
        f"\\newcommand{{\\ActiveConfigs}}{{{fmt_int(metrics['active_cfgs'])}}}",
        f"\\newcommand{{\\CountD}}{{{fmt_int(st['D'])}}}",
        f"\\newcommand{{\\CountC}}{{{fmt_int(st['CF'] + st['CM'])}}}",
        f"\\newcommand{{\\CountLinearD}}{{{fmt_int(st['linear_D'])}}}",
        f"\\newcommand{{\\CountBowtieD}}{{{fmt_int(st['bowtie_D'])}}}",
        f"\\newcommand{{\\CountWheelD}}{{{fmt_int(st['wheel_D'])}}}",
        f"\\newcommand{{\\CountCF}}{{{fmt_int(st['CF'])}}}",
        f"\\newcommand{{\\CountCM}}{{{fmt_int(st['CM'])}}}",
        f"\\newcommand{{\\MinRing}}{{{metrics['ring_range'][0]}}}",
        f"\\newcommand{{\\MaxRing}}{{{metrics['ring_range'][1]}}}",
        f"\\newcommand{{\\MinInt}}{{{metrics['m_range'][0]}}}",
        f"\\newcommand{{\\MaxInt}}{{{metrics['m_range'][1]}}}",
        f"\\newcommand{{\\PrimeTables}}{{{fmt_int(pt['tables'])}}}",
        f"\\newcommand{{\\PrimeCapsL}}{{{fmt_int(pt['caps_l'])}}}",
        f"\\newcommand{{\\PrimeBimods}}{{{fmt_int(pt['bimods'])}}}",
        f"\\newcommand{{\\PrimeCapsR}}{{{fmt_int(pt['caps_r'])}}}",
        f"\\newcommand{{\\PrimeBaseTables}}{{{fmt_int(pt['base_tables'])}}}",
        f"\\newcommand{{\\PrimeEntries}}{{{fmt_int(pt['entries'])}}}",
        f"\\newcommand{{\\PrimeBaseEntries}}{{{fmt_int(pt['base_entries'])}}}",
        f"\\newcommand{{\\TotalAxioms}}{{{fmt_int(ax['total'])}}}",
        f"\\newcommand{{\\StdAxioms}}{{{ax['std']}}}",
        f"\\newcommand{{\\NativeDecideAxioms}}{{{fmt_int(ax['native_decide'])}}}",
        f"\\newcommand{{\\NDLayerThree}}{{{fmt_int(ax['layer3_nd'])}}}",
        f"\\newcommand{{\\NDLayerFour}}{{{fmt_int(ax['layer4_nd'])}}}",
        f"\\newcommand{{\\NDTangleCerts}}{{{fmt_int(nd_tangle)}}}",
        f"\\newcommand{{\\NDDischargingPure}}{{{fmt_int(by_ns.get('DischargingPure', 0))}}}",
        f"\\newcommand{{\\NDDCheck}}{{{fmt_int(by_ns.get('DCheck', 0))}}}",
        f"\\newcommand{{\\NDDischargingSoundness}}{{{fmt_int(by_ns.get('SimpleGraph', 0))}}}",
        f"\\newcommand{{\\NDVerifiedRot}}{{{fmt_int(nd_vrot)}}}",
        f"\\newcommand{{\\WildHbsTotal}}{{{fmt_int(metrics['wild_hbs_total'])}}}",
        f"\\newcommand{{\\WildEmbsTotal}}{{{fmt_int(metrics['wild_embs_total'])}}}",
        f"\\newcommand{{\\WildLeavesTotal}}{{{fmt_int(metrics['wild_leaves_total'])}}}",
        f"\\newcommand{{\\WildShardFiles}}{{{fmt_int(metrics['wild_shard_files'])}}}",
    ]

    romans = {
        5: "Five", 6: "Six", 7: "Seven", 8: "Eight", 9: "Nine", 10: "Ten",
        11: "Eleven", 12: "Twelve", 13: "Thirteen", 14: "Fourteen", 15: "Fifteen",
    }
    for d, rname in romans.items():
        w, im, em = metrics["shard_stats"][str(d)]
        lines.append(f"\\newcommand{{\\ShardW{rname}}}{{{fmt_int(w)}}}")
        lines.append(f"\\newcommand{{\\ShardImm{rname}}}{{{fmt_int(im)}}}")
        lines.append(f"\\newcommand{{\\ShardEmb{rname}}}{{{fmt_int(em)}}}")
        wh, we, wl, wf = metrics["wild_stats"][str(d)]
        lines.append(f"\\newcommand{{\\WildHb{rname}}}{{{fmt_int(wh)}}}")
        lines.append(f"\\newcommand{{\\WildEmb{rname}}}{{{fmt_int(we)}}}")
        lines.append(f"\\newcommand{{\\WildLeaves{rname}}}{{{fmt_int(wl)}}}")
        lines.append(f"\\newcommand{{\\WildFiles{rname}}}{{{fmt_int(wf)}}}")

    (PAPER_DIR / "audit_macros.tex").write_text("\n".join(lines) + "\n", encoding="utf-8")

    # Omit bulky per-tangle array from JSON summary if not needed, or keep compact metrics
    json_metrics = {k: v for k, v in metrics.items() if k != "tangle_reuse_ranked"}
    (PAPER_DIR / "paper_metrics.json").write_text(
        json.dumps(json_metrics, indent=2) + "\n", encoding="utf-8"
    )


# ---------------------------------------------------------------------------
# Publication Styling Helpers (1:1 6.5 in scale, STIX math, clean-scientific-figures)
# ---------------------------------------------------------------------------
def configure_matplotlib() -> None:
    plt.rcParams.update({
        "font.family": "STIXGeneral",
        "mathtext.fontset": "stix",
        "font.size": 8.2,
        "axes.titlesize": 8.8,
        "axes.labelsize": 8.2,
        "xtick.labelsize": 7.6,
        "ytick.labelsize": 7.6,
        "legend.fontsize": 7.4,
        "axes.linewidth": 0.75,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def save_both(fig: plt.Figure, stem: str) -> None:
    fig.savefig(FIG_DIR / f"{stem}.pdf")
    fig.savefig(FIG_DIR / f"{stem}.png", dpi=300)
    plt.close(fig)


# ---------------------------------------------------------------------------
# Figure 1: F2 Homological Jordan Separation & 101-Module Deductive DAG
# ---------------------------------------------------------------------------
def make_fig1(metrics: dict) -> None:
    fig, (axA, axB) = plt.subplots(
        1, 2, figsize=(6.5, 3.16), dpi=300, gridspec_kw={"width_ratios": [0.90, 1.40]}
    )
    plt.subplots_adjust(left=0.012, right=0.992, top=0.89, bottom=0.03, wspace=0.06)

    # --- Panel A: Mod-2 facial coboundary parity forcing alternating_walks_intersect ---
    axA.set_title(
        "$\\mathbf{A}$   \U0001d53d$_2$ Kempe-walk parity separation",
        loc="left", pad=6, fontsize=8.6,
    )
    axA.set_xlim(-1.46, 1.44)
    axA.set_ylim(-1.38, 1.34)
    axA.set_aspect("equal", adjustable="datalim")
    axA.axis("off")

    x_pt = (0.00, 1.04)
    v0 = (-0.96, 0.42)   # colour 1 (dark-navy circle)
    v1 = (-0.32, 0.38)   # colour 2 (vermilion diamond)
    v2 = (0.36, 0.38)    # colour 3 (sky-blue square)
    v3 = (0.98, 0.42)    # colour 4 (amber triangle)

    # Alternating {1,3}-walk P: v0(1) - p1(3) - p2(1) - z(3/4!) - p3(1) - v2(3)
    p1 = (-0.92, -0.22)
    p2 = (-0.52, -0.80)
    z_pt = (0.08, -0.52)
    p3 = (0.28, -0.04)

    # Alternating {2,4}-walk Q: v1(2) - q1(4) - q2(2) - z(4/3!) - q3(2) - v3(4)
    q1 = (-0.52, 0.02)
    q2 = (-0.28, -0.34)
    q3 = (0.68, -0.38)

    # Outer triangulation perimeter vertices (all rendered with explicit vertex dots)
    b0 = (-1.28, -0.18)
    b1 = (-0.88, -1.06)
    b2 = (0.28, -1.08)
    b3 = (1.18, -0.26)

    # Exterior region (c(f) = 0)
    ext_poly = Polygon(
        [x_pt, v0, b0, b1, b2, b3, v3],
        closed=True, facecolor="#f3f4f6", edgecolor="none", zorder=1,
    )
    axA.add_patch(ext_poly)

    # Enclosed cycle C = [x_pt, v0, p1, p2, z_pt, p3, v2] (c(f) = 1)
    c1_poly = Polygon(
        [x_pt, v0, p1, p2, z_pt, p3, v2],
        closed=True, facecolor="#dbeafe", edgecolor="none", zorder=2,
    )
    axA.add_patch(c1_poly)

    # Planar triangulation edges (including ALL spokes (x, v1), (x, v3) consistently)
    tri_edges = [
        # Outer boundary rim
        (v0, b0), (b0, b1), (b1, b2), (b2, b3), (b3, v3),
        # Hub spokes not on C: (x, v1) and (x, v3)
        (x_pt, v1), (x_pt, v3),
        (v0, v1), (v1, v2), (v2, v3),
        # Interior of C (planar triangulation around v1, q1, q2)
        (v0, q1), (p1, q1), (p1, q2), (p2, q2), (q1, p3), (q2, p3), (v1, p3),
        # Exterior of C (planar triangulation around q3 and outer rim)
        (v2, q3), (p3, q3), (q3, b3), (q3, b2), (z_pt, b2), (p2, b2),
        (p2, b1), (p1, b1), (p1, b0),
    ]
    for a, b in tri_edges:
        axA.plot([a[0], b[0]], [a[1], b[1]], color="#94a3b8", linewidth=0.72, zorder=3)

    # Cycle C closing spokes (x, v0) and (x, v2)
    axA.plot([x_pt[0], v0[0]], [x_pt[1], v0[1]], color="#1d4ed8", linewidth=1.75, linestyle="--", zorder=5)
    axA.plot([x_pt[0], v2[0]], [x_pt[1], v2[1]], color="#1d4ed8", linewidth=1.75, linestyle="--", zorder=5)

    # {1,3}-Kempe walk P
    P_pts = [v0, p1, p2, z_pt, p3, v2]
    axA.plot([p[0] for p in P_pts], [p[1] for p in P_pts], color="#1d4ed8", linewidth=2.0, zorder=6)

    # {2,4}-Kempe walk Q
    Q_pts = [v1, q1, q2, z_pt, q3, v3]
    axA.plot([p[0] for p in Q_pts], [p[1] for p in Q_pts], color="#dc2626", linewidth=1.9, linestyle="-.", zorder=7)

    # Outer boundary vertex dots
    for bp in [b0, b1, b2, b3]:
        axA.plot(bp[0], bp[1], marker="o", markersize=3.4, markerfacecolor="#94a3b8",
                 markeredgecolor="#475569", markeredgewidth=0.7, zorder=8)

    # Hub x
    axA.plot(x_pt[0], x_pt[1], marker="o", markersize=6.0, markerfacecolor="#1e293b",
             markeredgecolor="#0f172a", markeredgewidth=0.9, zorder=9)

    # Alternating {1,3}-walk P markers: colour 1 (#1d4ed8 circle) & colour 3 (#38bdf8 square)
    for pt in [v0, p2, p3]:
        axA.plot(pt[0], pt[1], marker="o", markersize=5.2, markerfacecolor="#1d4ed8",
                 markeredgecolor="#0f172a", markeredgewidth=0.75, zorder=9)
    for pt in [p1, v2]:
        axA.plot(pt[0], pt[1], marker="s", markersize=4.7, markerfacecolor="#38bdf8",
                 markeredgecolor="#0f172a", markeredgewidth=0.75, zorder=9)

    # Alternating {2,4}-walk Q markers: colour 2 (#dc2626 diamond) & colour 4 (#f59e0b triangle)
    for pt in [v1, q2, q3]:
        axA.plot(pt[0], pt[1], marker="D", markersize=4.4, markerfacecolor="#dc2626",
                 markeredgecolor="#0f172a", markeredgewidth=0.75, zorder=9)
    for pt in [q1, v3]:
        axA.plot(pt[0], pt[1], marker="^", markersize=5.4, markerfacecolor="#f59e0b",
                 markeredgecolor="#0f172a", markeredgewidth=0.75, zorder=9)

    # Collision vertex z in P cap Q
    axA.plot(z_pt[0], z_pt[1], marker="*", markersize=8.8, markerfacecolor="#fde047",
             markeredgecolor="#854d0e", markeredgewidth=0.9, zorder=11)

    # Clean direct geometric labels in edge-free positions
    axA.text(x_pt[0], x_pt[1] + 0.09, r"hub $x$", ha="center", va="bottom", fontsize=7.8, fontweight="bold")
    axA.text(v0[0] - 0.06, v0[1] + 0.07, r"$v_0$", ha="right", va="bottom", fontsize=7.8, color="#1d4ed8", fontweight="bold")
    axA.text(v1[0] - 0.01, v1[1] + 0.08, r"$v_1$", ha="center", va="bottom", fontsize=7.8, color="#dc2626", fontweight="bold")
    axA.text(v2[0] + 0.03, v2[1] + 0.08, r"$v_2$", ha="center", va="bottom", fontsize=7.8, color="#0284c7", fontweight="bold")
    axA.text(v3[0] + 0.06, v3[1] + 0.06, r"$v_3$", ha="left", va="bottom", fontsize=7.8, color="#b45309", fontweight="bold")
    axA.text(z_pt[0] + 0.04, z_pt[1] - 0.14, r"$z \in P \cap Q$", ha="center", va="top", fontsize=7.4, fontweight="bold", color="#854d0e")
    axA.text(-0.21, 0.12, r"$c=1$", ha="center", va="center", fontsize=7.4, color="#1e40af", fontweight="bold")
    axA.text(0.67, 0.18, r"$c=0$", ha="center", va="center", fontsize=7.4, color="#475569", fontweight="bold")
    axA.text(-0.56, -1.16, r"$\{1,3\}$-walk $P$", ha="center", va="top", fontsize=7.4, color="#1d4ed8")
    axA.text(0.92, -0.68, r"$\{2,4\}$-walk $Q$", ha="center", va="top", fontsize=7.4, color="#dc2626")

    # --- Panel B: 101-Module Architecture DAG ---
    c_files = metrics["cone_files_by_layer"]
    c_loc = metrics["cone_loc_by_layer"]
    t_files = metrics["cone_files_by_tier"]
    t_loc = metrics["cone_loc_by_tier"]
    l12_files = c_files["1"] + c_files["2"]
    l12_loc = c_loc["1"] + c_loc["2"]
    l3_files = c_files["3"]
    l3_loc = c_loc["3"]

    axB.set_title(
        f"$\\mathbf{{B}}$   {metrics['cone_files_total']}-module deductive cone ({metrics['cone_loc_total']:,} LOC)",
        loc="left", pad=6, fontsize=8.6,
    )
    axB.axis("off")
    axB.set_xlim(0.0, 10.0)
    axB.set_ylim(0.0, 7.6)

    def add_dag_box(x, y, w, h, title, sub, fc, ec, lw=1.0, title_fs=7.05, sub_fs=6.55):
        box = FancyBboxPatch(
            (x, y), w, h,
            boxstyle="round,pad=0.06,rounding_size=0.14",
            facecolor=fc, edgecolor=ec, linewidth=lw, zorder=3,
        )
        axB.add_patch(box)
        axB.text(x + w / 2, y + h * 0.65, title, ha="center", va="center",
                 fontsize=title_fs, fontweight="bold", color="#0f172a", zorder=4)
        axB.text(x + w / 2, y + h * 0.27, sub, ha="center", va="center",
                 fontsize=sub_fs, color="#334155", zorder=4)

    def add_arrow(x1, y1, x2, y2):
        axB.add_patch(FancyArrowPatch(
            (x1, y1), (x2, y2),
            arrowstyle="-|>,head_length=4.0,head_width=2.5",
            linewidth=0.95, color="#64748b", zorder=2,
        ))

    # Row 1: Unmodified upstream Mathlib
    add_dag_box(
        0.45, 0.14, 9.10, 0.96,
        "Mathlib.Combinatorics.SimpleGraph (upstream base)",
        r"$\mathrm{Colorable}\;4$  |  propext, Classical.choice, Quot.sound",
        "#f8fafc", "#94a3b8",
    )

    # Row 2: Classical Layers 1-2 (31 modules) + Layer 3 (30 modules) = 61 modules
    add_dag_box(
        0.08, 1.50, 4.80, 1.18,
        f"SimpleGraph/ ({l12_files} modules)",
        f"{l12_loc:,} LOC  |  IsPlanar, \U0001d53d$_2$ Jordan, Euler",
        "#eff6ff", "#2563eb",
    )
    add_dag_box(
        5.12, 1.50, 4.80, 1.18,
        f"FourColor/Reducibility/ ({l3_files} modules)",
        f"{l3_loc:,} LOC  |  Sep 3/4/5, Catalan, CF/CM",
        "#eff6ff", "#2563eb",
    )

    # Row 3: Strict 1-module vertex cut (explicitly annotated as 1 of 11 Bridge modules)
    add_dag_box(
        0.55, 3.08, 8.90, 1.02,
        "ClassicalPlanarInterface.lean",
        f"(1 of {t_files['bridge']} Bridge modules — strict 1-module import cut)",
        "#fefce8", "#ca8a04", lw=1.15,
    )

    # Row 4: Certificate Data (20 modules) + Verifiers & Soundness Bridges (11 modules)
    add_dag_box(
        0.08, 4.50, 4.80, 1.18,
        f"Certificate Data ({t_files['data']} modules)",
        f"{t_loc['data']:,} LOC  |  79+200 K$_3$, 633 cfgs, 66 rules",
        "#f8fafc", "#64748b",
    )
    add_dag_box(
        5.12, 4.50, 4.80, 1.18,
        f"Verifiers & Bridges ({t_files['bridge']} modules)",
        f"{t_loc['bridge']:,} LOC  |  Soundness bridges + cut",
        "#f8fafc", "#64748b",
    )

    # Row 5: Top-Level Proof Specs & Algebra (keep clean; full per-module breakdown in Table 1)
    add_dag_box(
        0.08, 6.08, 9.84, 1.24,
        f"Top-Level Proof Specs & Algebra ({t_files['novel']} modules; breakdown in Table 2)",
        f"{t_loc['novel']:,} LOC  |  K$_3$, 2-ball rigidity & Rot633 $\\Rightarrow$ IsPlanar.colorable_four",
        "#ecfdf5", "#15803d", lw=1.2, title_fs=6.85,
    )

    add_arrow(2.60, 1.12, 2.50, 1.48)
    add_arrow(7.40, 1.12, 7.50, 1.48)
    add_arrow(2.50, 2.70, 3.80, 3.06)
    add_arrow(7.50, 2.70, 6.20, 3.06)
    add_arrow(3.60, 4.12, 2.50, 4.48)
    add_arrow(6.40, 4.12, 7.50, 4.48)
    add_arrow(2.50, 5.70, 3.60, 6.06)
    add_arrow(7.50, 5.70, 6.40, 6.06)

    save_both(fig, "fig1_homological_dag")


# ---------------------------------------------------------------------------
# Figure 2: Prime Tangle Reuse / Compression & Single-Triangle K3Prog Synthesis
# ---------------------------------------------------------------------------
def make_fig2(metrics: dict) -> None:
    fig = plt.figure(figsize=(6.5, 3.12), dpi=300)
    gs = GridSpec(1, 2, figure=fig, width_ratios=[0.95, 1.22], wspace=0.40)
    axA = fig.add_subplot(gs[0, 0])
    axB = fig.add_subplot(gs[0, 1])
    plt.subplots_adjust(left=0.082, right=0.992, top=0.88, bottom=0.145)

    # --- Panel A: Prime Tangle Reuse / Compression Chart (Data-first, NO floating bbox!) ---
    reuse = metrics["tangle_reuse_ranked"]
    if reuse:
        ranks = np.arange(1, len(reuse) + 1)
        uses = np.array([r["uses"] for r in reuse], dtype=float)
        kinds = [r["kind"] for r in reuse]
        cum_pct = 100.0 * np.cumsum(uses) / np.sum(uses)

        kind_color = {"L": "#1d4ed8", "M": "#d97706", "R": "#7c3aed"}
        bar_colors = [kind_color[k] for k in kinds]

        axA.bar(ranks, uses, width=0.82, color=bar_colors, edgecolor="none", alpha=0.88, zorder=2)
        axA.set_yscale("log")
        axA.set_xlim(0, len(reuse) + 2)
        axA.set_ylim(0.75, 2600)
        axA.set_xticks([1, 20, 40, 60, 79])
        axA.set_yticks([1, 10, 100, 1000])
        axA.set_yticklabels(["1", "10", "100", "1,000"])
        axA.minorticks_off()
        axA.spines["top"].set_visible(False)
        axA.set_xlabel("Prime tangle rank (sorted by reuse)")
        axA.set_ylabel("Gluing-word uses (log scale)")
        axA.set_title(
            r"$\mathbf{A}$   Prime tangle reuse (627 configs)",
            loc="left", pad=6, fontsize=8.6,
        )

        axA2 = axA.twinx()
        axA2.plot(ranks, cum_pct, color="#0f172a", linewidth=1.55, linestyle="-", zorder=4)
        axA2.set_ylim(0, 122)
        axA2.set_yticks([0, 25, 50, 75, 100])
        axA2.set_yticklabels(["0%", "25%", "50%", "75%", "100%"])
        axA2.spines["top"].set_visible(False)
        axA2.set_ylabel("Cumulative share", color="#0f172a", labelpad=3)

        pt = metrics["prime_tangles"]
        legend_handles = [
            Line2D([0], [0], color="#1d4ed8", lw=4.8, label=f"$\\mathrm{{Cap}}_L$ ({pt['caps_l']})"),
            Line2D([0], [0], color="#d97706", lw=4.8, label=f"$\\mathrm{{Bimod}}$ ({pt['bimods']})"),
            Line2D([0], [0], color="#7c3aed", lw=4.8, label=f"$\\mathrm{{Cap}}_R$ ({pt['caps_r']})"),
            Line2D([0], [0], color="#0f172a", lw=1.55, label="Cumul. share"),
        ]
        axA2.legend(
            handles=legend_handles, loc="center right", bbox_to_anchor=(0.99, 0.50),
            frameon=False, handlelength=1.05, handletextpad=0.4, labelspacing=0.25, fontsize=7.1,
        )
    else:
        r_min, r_max = metrics["ring_range"]
        r_vals = np.arange(r_min, r_max + 1)
        d_prog_cnts = np.array([
            metrics["ring_d"][str(r)] + metrics["ring_cf"][str(r)] + metrics["ring_cm"][str(r)]
            for r in r_vals
        ])
        c_prog_cnts = np.array([
            metrics["ring_cf"][str(r)] + metrics["ring_cm"][str(r)]
            for r in r_vals
        ])
        axA.bar(r_vals - 0.18, d_prog_cnts, width=0.36, color="#1d4ed8", label="D-patch K3Prog (633)")
        axA.bar(r_vals + 0.18, c_prog_cnts, width=0.36, color="#7c3aed", label="C-quotient K3Prog (384)")
        axA.spines["top"].set_visible(False)
        axA.spines["right"].set_visible(False)
        axA.set_xticks(r_vals)
        axA.set_xlabel(r"Ring length $r$")
        axA.set_ylabel(r"Synthesized $\mathrm{K3Prog}$ ASTs")
        axA.set_title(
            r"$\mathbf{A}$   In-kernel $\mathrm{K3Prog}$ ear-peeling (1,017 ASTs)",
            loc="left", pad=6, fontsize=8.6,
        )
        axA.legend(loc="upper left", frameon=False, fontsize=7.0)

    # --- Panel B: Birkhoff Diamond (r=6, m=4) from seedK3 & 2-Triangle spokeGadget ---
    axB.set_title(
        r"$\mathbf{B}$   $\mathrm{K3Prog}$ Birkhoff synthesis & $\mathrm{spokeGadget}$",
        loc="left", pad=6, fontsize=8.6,
    )
    axB.set_xlim(-0.20, 9.50)
    axB.set_ylim(-0.38, 5.75)
    axB.set_aspect("equal", adjustable="datalim")
    axB.axis("off")

    # Top row header
    axB.text(
        0.02, 5.45, r"1. Birkhoff diamond ($r=6,\;m=4$) from $\mathrm{seedK3}$:",
        ha="left", va="center", fontsize=7.8, fontweight="bold", color="#0f172a",
    )

    # Stage 1: seedK3(0, 1, 2) single triangle matching inner right triangle (0, 1, 2)
    s1_0 = (0.72, 4.32)
    s1_1 = (1.38, 3.90)
    s1_2 = (0.72, 3.48)
    axB.add_patch(Polygon([s1_0, s1_1, s1_2], closed=True, facecolor="#dcfce7", edgecolor="#15803d", linewidth=1.35, zorder=2))
    for pt, lbl, dx, dy in [(s1_0, "0", -0.20, 0.14), (s1_1, "1", 0.22, 0.0), (s1_2, "2", -0.20, -0.14)]:
        axB.add_patch(Circle(pt, 0.085, facecolor="#16a34a", edgecolor="#14532d", linewidth=0.9, zorder=5))
        axB.text(pt[0] + dx, pt[1] + dy, lbl, ha="center", va="center", fontsize=7.3, fontweight="bold")
    axB.text(0.95, 2.76, r"$\mathrm{seedK3}(0,1,2)$", ha="center", va="center", fontsize=7.4, color="#14532d")

    axB.add_patch(FancyArrowPatch(
        (1.80, 3.90), (2.42, 3.90),
        arrowstyle="-|>,head_length=4.2,head_width=2.5", linewidth=1.05, color="#475569",
    ))

    # Stage 2: Exact Birkhoff diamond (r=6 outer hexagon R4..R9 + m=4 interior deg-5 hubs 0..3, 12 triangles!)
    cx2, cy2 = 3.82, 3.94
    rx, ry = 1.00, 0.86
    R4 = (cx2 - 0.46 * rx, cy2 + 0.86 * ry)
    R5 = (cx2 + 0.46 * rx, cy2 + 0.86 * ry)
    R6 = (cx2 + 0.96 * rx, cy2)
    R7 = (cx2 + 0.46 * rx, cy2 - 0.86 * ry)
    R8 = (cx2 - 0.46 * rx, cy2 - 0.86 * ry)
    R9 = (cx2 - 0.96 * rx, cy2)
    ring2 = [R4, R5, R6, R7, R8, R9]

    I0 = (cx2, cy2 + 0.34 * ry)
    I1 = (cx2 + 0.38 * rx, cy2)
    I2 = (cx2, cy2 - 0.34 * ry)
    I3 = (cx2 - 0.38 * rx, cy2)

    glued_tris = [
        (I0, I2, I3),
        (I0, R4, R5), (I0, R5, I1), (I1, R5, R6), (I1, R6, R7), (I1, R7, I2),
        (I2, R7, R8), (I2, R8, I3), (I3, R8, R9), (I3, R9, R4), (I3, R4, I0),
    ]
    for ta, tb, tc in glued_tris:
        axB.add_patch(Polygon([ta, tb, tc], closed=True, facecolor="#eff6ff", edgecolor="#64748b", linewidth=0.72, zorder=2))
    axB.add_patch(Polygon([I0, I1, I2], closed=True, facecolor="#dcfce7", edgecolor="#15803d", linewidth=1.05, zorder=3))
    axB.add_patch(Polygon(ring2, closed=True, facecolor="none", edgecolor="#1d4ed8", linewidth=1.45, zorder=4))

    for pt in ring2:
        axB.add_patch(Circle(pt, 0.068, facecolor="#2563eb", edgecolor="#1e3a8a", linewidth=0.8, zorder=6))
    for pt in [I0, I1, I2, I3]:
        axB.add_patch(Circle(pt, 0.072, facecolor="#f59e0b", edgecolor="#78350f", linewidth=0.85, zorder=7))
    axB.text(cx2, 2.76, r"$\mathrm{glueK3}$ ($r=6,\;m=4$)", ha="center", va="center", fontsize=7.4, color="#1e3a8a")

    axB.add_patch(FancyArrowPatch(
        (5.04, 3.90), (5.84, 3.90),
        arrowstyle="-|>,head_length=4.2,head_width=2.5", linewidth=1.05, color="#475569",
    ))

    # Stage 3: forgetVertex(0..3) -> canonical 6-ring boundary table (|Ext| = 16)
    cx3, cy3 = 7.45, 3.94
    ring3 = [
        (cx3 - 0.46 * rx, cy3 + 0.86 * ry),
        (cx3 + 0.46 * rx, cy3 + 0.86 * ry),
        (cx3 + 0.96 * rx, cy3),
        (cx3 + 0.46 * rx, cy3 - 0.86 * ry),
        (cx3 - 0.46 * rx, cy3 - 0.86 * ry),
        (cx3 - 0.96 * rx, cy3),
    ]
    axB.add_patch(Polygon(ring3, closed=True, facecolor="#f5f3ff", edgecolor="#6d28d9", linewidth=1.55, zorder=3))
    g0, g1, g2, g3 = (cx3, cy3 + 0.34 * ry), (cx3 + 0.38 * rx, cy3), (cx3, cy3 - 0.34 * ry), (cx3 - 0.38 * rx, cy3)
    for ga, gb in [(g0, g1), (g1, g2), (g2, g3), (g3, g0), (g0, g2)]:
        axB.plot([ga[0], gb[0]], [ga[1], gb[1]], color="#cbd5e1", linestyle=":", linewidth=0.75, zorder=4)
    for gpt in [g0, g1, g2, g3]:
        axB.add_patch(Circle(gpt, 0.062, facecolor="white", edgecolor="#94a3b8", linestyle=":", linewidth=0.85, zorder=5))
    for pt in ring3:
        axB.add_patch(Circle(pt, 0.070, facecolor="#7c3aed", edgecolor="#4c1d95", linewidth=0.85, zorder=6))
    axB.text(cx3, 2.76, r"$\mathrm{forgetVertex} \to |\mathrm{Ext}|=16$", ha="center", va="center", fontsize=7.4, color="#4c1d95")

    # Divider line
    axB.plot([0.02, 9.00], [2.30, 2.30], color="#cbd5e1", linewidth=0.75)

    # Bottom row: 2-triangle spokeGadget with IDENTICAL vertex colours across equivalence
    axB.text(
        0.02, 1.98, r"2. Two-triangle $\mathrm{spokeGadget}$ for bare spoke $(a,w)$:",
        ha="left", va="center", fontsize=7.8, fontweight="bold", color="#0f172a",
    )

    col_a = "#dc2626"   # identical fill for vertex a on BOTH sides!
    col_b = "#334155"   # identical fill for vertex b on BOTH sides!
    col_w = "#2563eb"   # identical fill for vertex w on BOTH sides!
    col_z = "#f59e0b"   # fresh helper vertex z

    pa, pb, pz, pw = (0.85, 0.28), (0.85, 1.34), (2.25, 1.34), (2.82, 0.28)
    axB.add_patch(Polygon([pa, pb, pz], closed=True, facecolor="#fef3c7", edgecolor="#d97706", linewidth=1.1, zorder=2))
    axB.add_patch(Polygon([pa, pz, pw], closed=True, facecolor="#fee2e2", edgecolor="#dc2626", linewidth=1.1, zorder=2))
    for pt, fc, lbl, off in [
        (pa, col_a, r"$a$", (-0.22, -0.04)),
        (pb, col_b, r"$b$", (-0.22, 0.04)),
        (pz, col_z, r"$z$ (fresh)", (0.0, 0.25)),
        (pw, col_w, r"$w$", (0.22, -0.04)),
    ]:
        axB.add_patch(Circle(pt, 0.085, facecolor=fc, edgecolor="#0f172a", linewidth=0.85, zorder=6))
        axB.text(pt[0] + off[0], pt[1] + off[1], lbl, ha="center", va="center", fontsize=7.4, fontweight="bold")

    axB.add_patch(FancyArrowPatch(
        (3.45, 0.82), (4.85, 0.82),
        arrowstyle="<->,head_length=4.2,head_width=2.5", linewidth=1.1, color="#475569",
    ))
    axB.text(4.15, 1.06, r"$\exists\, c_z$", ha="center", va="bottom", fontsize=7.6, fontweight="bold", color="#334155")
    axB.text(4.15, 0.56, r"$\mathrm{forget}\;z$", ha="center", va="top", fontsize=7.1, color="#475569")

    qa, qb, qw = (5.65, 0.30), (5.65, 1.34), (7.85, 0.30)
    axB.plot([qa[0], qb[0]], [qa[1], qb[1]], color="#334155", linewidth=1.9, zorder=4)
    axB.plot([qa[0], qw[0]], [qa[1], qw[1]], color="#dc2626", linewidth=2.1, zorder=4)
    for pt, fc, lbl, off in [
        (qa, col_a, r"$a$", (-0.22, -0.04)),
        (qb, col_b, r"$b$", (-0.22, 0.04)),
        (qw, col_w, r"$w$", (0.22, -0.04)),
    ]:
        axB.add_patch(Circle(pt, 0.085, facecolor=fc, edgecolor="#0f172a", linewidth=0.85, zorder=6))
        axB.text(pt[0] + off[0], pt[1] + off[1], lbl, ha="center", va="center", fontsize=7.4, fontweight="bold")
    axB.text(6.82, -0.14, r"$c(a) \neq c(b) \;\wedge\; c(a) \neq c(w)$",
             ha="center", va="center", fontsize=7.5, fontweight="bold", color="#991b1b")

    save_both(fig, "fig2_k3_tangle_algebra")


# ---------------------------------------------------------------------------
# Figure 3: 2x2 Quantitative Synthesis ((C, R) Wall, 3-Gram Ceiling, Words, Strata)
# ---------------------------------------------------------------------------
def make_fig3(metrics: dict) -> None:
    fig, axes = plt.subplots(2, 2, figsize=(6.5, 4.40), dpi=300)
    plt.subplots_adjust(left=0.095, right=0.985, top=0.935, bottom=0.095, wspace=0.29, hspace=0.39)

    # --- Panel A: (C, R) Locality Frontier (Published vs. Verified Solvers vs. Searched Trajectories) ---
    ax = axes[0, 0]

    def tx(c_arr):
        return np.log10(np.asarray(c_arr, dtype=float) - 575.0)

    # Vertical dashed radius-2 threshold at C = 586
    ax.axvline(tx(586), color="#94a3b8", linestyle="--", linewidth=0.95, zorder=1)

    # 1. Published historical benchmarks (muted slate / teal)
    ax.scatter(tx([1936, 1476]), [487, 487], marker="D", s=24, color="#64748b", zorder=4,
               label="Published: Appel–Haken ('77, '89)")
    ax.scatter(tx([2822]), [42], marker="D", s=24, facecolors="white", edgecolors="#64748b", linewidths=1.0, zorder=4,
               label="Published: Steinberger ('10, D-only $r \\leq 16$)")

    # Slight horizontal visual dodge at C = 633 so RSST (71 / 32) and This work (66) do not occlude each other
    x633_rsst = tx(633) - 0.045
    x633_ours = tx(633) + 0.045
    ax.plot([x633_rsst, x633_rsst], [32, 71], color="#0d9488", linewidth=0.95, linestyle=":", zorder=3)
    ax.scatter([x633_rsst], [32], marker="^", s=26, facecolors="white", edgecolors="#0d9488", linewidths=1.05, zorder=4)
    ax.scatter([x633_rsst], [71], marker="^", s=30, color="#0d9488", zorder=5,
               label="Published: RSST ('97, 71 / 32)")

    # 2. Searched / blocked trajectories (hollow x markers & faint dotted paths)
    ax.plot(tx([579, 588]), [3200, 260], linestyle=":", linewidth=0.85, color="#94a3b8", zorder=2)
    ax.scatter(tx([579, 588, 3463]), [3200, 260, 604], marker="x", s=26, color="#94a3b8", linewidths=1.1, zorder=3,
               label="Searched trajectories (blocked)")

    # 3. Verified / verifiable solving (C, R) combos (solid filled markers, violated = 0)
    # Large-C verified AH-ridge combos: (1100, 604), (2400, 604)
    ax.scatter(tx([1100, 2400]), [604, 604], marker="v", s=24, color="#6366f1", zorder=4,
               label="Verified solvers: large-$C$ ridge")
    # Mirror-closed 2-hop corridor: (627, 94), (602, 147), (586, 281)
    pareto_c = [627, 602, 586]
    pareto_r = [94, 147, 281]
    ax.plot(tx(pareto_c), pareto_r, marker="o", markersize=3.6, linewidth=1.35, color="#2563eb", zorder=5,
            label="Verified solvers: 2-hop corridor")

    # Radius-2 locality wall below C = 586: (586, 281) -> (584, 670) -> (582, 2858)
    wall_c = [586, 584, 582]
    wall_r = [281, 670, 2858]
    ax.plot(tx(wall_c), wall_r, marker="s", markersize=3.5, linewidth=1.35, linestyle="--", color="#dc2626", zorder=5,
            label="Verified solvers: 3-ball wall ($C{<}586$)")

    # Present Lean 4 formal proof: (633, 66) star
    ax.scatter([x633_ours], [66], marker="*", s=82, color="#f59e0b", edgecolors="#78350f", linewidths=0.75, zorder=7,
               label="Lean 4 proof (633, 66 / 35)")

    ax.set_yscale("log")
    tick_c = [582, 586, 602, 633, 1476, 2822]
    ax.set_xticks(tx(tick_c))
    ax.set_xticklabels([str(c) for c in tick_c], fontsize=6.6)
    ax.minorticks_off()
    ax.set_yticks([30, 100, 300, 1000, 3000])
    ax.set_yticklabels(["30", "100", "300", "1,000", "3,000"])
    ax.set_xlim(tx(578.0), tx(4400))
    ax.set_ylim(20, 140000)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.set_xlabel(r"Unavoidable configurations $C$ (shifted log: $C - 575$)")
    ax.set_ylabel(r"Oriented rule parts $R$ (log)")
    ax.set_title(r"$\mathbf{A}$   $(C, R)$ locality frontier", loc="left", pad=5, fontsize=8.6)
    ax.legend(loc="upper right", frameon=False, handletextpad=0.30, labelspacing=0.18, fontsize=5.85)

    # --- Panel B: High-Degree 3-Gram Ceiling (6 - 0.4d ONLY on d >= 9 + empirical max c1 on 5 <= d <= 14) ---
    ax = axes[0, 1]
    degs_all = np.arange(5, 21)
    c0_vals = 6.0 - degs_all

    degs_emp = np.arange(5, 15)
    emp_vals = np.array([metrics["empirical_max_c1"][str(d)] for d in degs_emp])

    degs_ceil = np.arange(9, 21)
    karp_ceil = 6.0 - 0.4 * degs_ceil

    # Shade tail elimination region d >= 15 where 6 - 0.4d <= 0
    ax.axvspan(15.0, 20.6, facecolor="#dcfce7", alpha=0.55, zorder=0)
    ax.axhline(0.0, color="#94a3b8", linestyle="--", linewidth=0.8, zorder=1)
    ax.axvline(15.0, color="#15803d", linestyle=":", linewidth=0.95, zorder=1)

    ax.plot(degs_all, c0_vals, marker="o", markersize=3.1, linewidth=1.25, color="#64748b",
            label=r"Initial charge $6 - d$", zorder=2)
    ax.plot(degs_emp, emp_vals, marker="D", markersize=3.3, linewidth=1.35, linestyle="-.", color="#d97706",
            label=r"Empirical max $c_1$ ($5 \leq d \leq 14$)", zorder=4)
    ax.plot(degs_ceil, karp_ceil, marker="s", markersize=3.2, linewidth=1.55, color="#1d4ed8",
            label=r"3-gram ceiling $6 - 0.4d$ ($d \geq 9$)", zorder=5)

    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.set_xlim(4.4, 20.6)
    ax.set_ylim(-15.0, 11.4)
    ax.set_xticks([5, 7, 9, 11, 13, 15, 18, 20])
    ax.set_yticks([-12, -8, -4, 0, 4])
    ax.set_xlabel(r"Center vertex degree $d$")
    ax.set_ylabel(r"Charge (Euler units, $M = 10$)")
    ax.set_title(r"$\mathbf{B}$   3-gram tail ceiling ($d \geq 9$)", loc="left", pad=5, fontsize=8.6)
    ax.legend(loc="upper right", frameon=False, handletextpad=0.38, labelspacing=0.22, fontsize=6.75)

    # --- Panel C: 39,235 Canonical Link-Word Census (symlog linthresh=10 so d=12..14 are crisp!) ---
    ax = axes[1, 0]
    degs_b = np.arange(5, 16)
    sh = metrics["shard_stats"]
    imm_arr = np.array([sh[str(d)][1] for d in degs_b], dtype=float)
    emb_arr = np.array([sh[str(d)][2] for d in degs_b], dtype=float)

    ax.bar(degs_b, imm_arr, width=0.64, color="#2563eb", label="Rule-only (0 witnesses)", zorder=2)
    ax.bar(degs_b, emb_arr, width=0.64, bottom=imm_arr, color="#ea580c", label="2-ball witness B&B", zorder=3)

    ax.set_yscale("symlog", linthresh=10.0, linscale=0.80)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.set_xticks(degs_b)
    ax.set_ylim(0, 280000)
    ax.set_yticks([0, 10, 100, 1000, 10000])
    ax.set_yticklabels(["0", "10", "100", "1,000", "10,000"])
    ax.minorticks_off()
    ax.set_xlabel(r"Center vertex degree $d$")
    ax.set_ylabel(r"Canonical link words (symlog)")
    ax.set_title(
        f"$\\mathbf{{C}}$   Link-word census ($N = {metrics['total_words']:,}$)",
        loc="left", pad=5, fontsize=8.6,
    )
    ax.legend(loc="upper right", frameon=False, handletextpad=0.4, labelspacing=0.24, fontsize=6.9)

    # --- Panel D: 633 RSST Configurations Across Ring Sizes ---
    ax = axes[1, 1]
    r_min, r_max = metrics["ring_range"]
    r_vals = np.arange(r_min, r_max + 1)
    d_cnts = np.array([metrics["ring_d"][str(r)] for r in r_vals])
    cf_cnts = np.array([metrics["ring_cf"][str(r)] for r in r_vals])
    cm_cnts = np.array([metrics["ring_cm"][str(r)] for r in r_vals])
    st = metrics["strata"]

    ax.bar(r_vals, d_cnts, width=0.64, color="#15803d", label=f"D-reducible ($n = {st['D']}$)")
    ax.bar(r_vals, cf_cnts, width=0.64, bottom=d_cnts, color="#2563eb", label=f"Fold-safe CF ($n = {st['CF']}$)")
    ax.bar(r_vals, cm_cnts, width=0.64, bottom=d_cnts + cf_cnts, color="#7c3aed", label=f"Merged-ring CM ($n = {st['CM']}$)")

    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.set_xticks(r_vals)
    ax.set_ylim(0, max(d_cnts + cf_cnts + cm_cnts) * 1.38)
    ax.set_yticks([0, 50, 100, 150, 200])
    ax.set_xlabel(r"Configuration ring length $r$")
    ax.set_ylabel(r"Reducible configurations")
    ax.set_title(
        f"$\\mathbf{{D}}$   Configuration strata ($C = {metrics['active_cfgs']}$)",
        loc="left", pad=5, fontsize=8.6,
    )
    ax.legend(loc="upper left", frameon=False, handletextpad=0.4, labelspacing=0.24, fontsize=6.9)

    save_both(fig, "fig3_locality_karp_census")


# ---------------------------------------------------------------------------
# Figure 4: 2-Ball Rigidity + B2->B3 Hat Pinch & Exact Loop-Free CM Contraction
# ---------------------------------------------------------------------------
def make_fig4() -> None:
    fig, (axA, axB) = plt.subplots(
        1, 2, figsize=(6.5, 3.16), dpi=300, gridspec_kw={"width_ratios": [1.02, 1.18]}
    )
    plt.subplots_adjust(left=0.012, right=0.992, top=0.885, bottom=0.04, wspace=0.07)

    # --- Panel A: 2-Ball Rigidity & B2 -> B3 Degree-5 Shared Hat Pinch (walkRightPure) ---
    axA.set_title(
        r"$\mathbf{A}$   2-ball rigidity & $B_2 \to B_3$ hat pinch",
        loc="left", pad=6, fontsize=8.6,
    )
    axA.set_xlim(-1.60, 1.76)
    axA.set_ylim(-1.62, 1.78)
    axA.set_aspect("equal", adjustable="datalim")
    axA.axis("off")

    v0 = (0.0, -0.26)
    r1 = 0.54
    # 6 counter-clockwise 1-ring spokes w0..w5 around v0:
    # - w0 (22 deg): deg(w0) = 5 -> direct 2-ring bridge (a5, a0), shaded triangle (w0, a5, a0)!
    # - w1 (68 deg), w2 (116 deg): deg = 6 -> private fans f1 = Z[t-1] and f2 = Z[t+1] flanking hat a1!
    w_angles = [22, 68, 116, 178, 244, 312]
    w_pts = [
        (v0[0] + r1 * math.cos(math.radians(th)), v0[1] + r1 * math.sin(math.radians(th)))
        for th in w_angles
    ]

    # Shared 2-ring facial hats a0..a5 (a_i between w_i and w_{i+1})
    ap_specs = [
        (44, 0.96),   # a0
        (92, 0.98),   # a1 = Z[t] (deg 5 shared hat in im iota!)
        (146, 0.96),  # a2
        (211, 0.96),  # a3
        (278, 0.96),  # a4
        (348, 0.96),  # a5
    ]
    ap_pts = [
        (v0[0] + rad * math.cos(math.radians(th)), v0[1] + rad * math.sin(math.radians(th)))
        for th, rad in ap_specs
    ]

    # Private 2-ring fan vertices on deg-6 spokes w1..w5 (w0 has deg 5 -> 0 private fans!)
    fan_pts = {
        1: (v0[0] + 1.04 * math.cos(math.radians(68)), v0[1] + 1.04 * math.sin(math.radians(68))),   # f1 = Z[t-1]
        2: (v0[0] + 1.04 * math.cos(math.radians(116)), v0[1] + 1.04 * math.sin(math.radians(116))), # f2 = Z[t+1]
        3: (v0[0] + 1.06 * math.cos(math.radians(178)), v0[1] + 1.06 * math.sin(math.radians(178))),
        4: (v0[0] + 1.06 * math.cos(math.radians(244)), v0[1] + 1.06 * math.sin(math.radians(244))),
        5: (v0[0] + 1.06 * math.cos(math.radians(312)), v0[1] + 1.06 * math.sin(math.radians(312))),
    }

    # Shared 3-ring outer apex u* in S3(v0) pinched by deg(a1) = 5!
    u_star = (v0[0] + 1.50 * math.cos(math.radians(92)), v0[1] + 1.50 * math.sin(math.radians(92)))

    # 1. Shade 1-ring triangles (v0, w_i, w_{i+1}) and shared-hat triangles (w_i, a_i, w_{i+1})
    for i in range(6):
        axA.add_patch(Polygon(
            [v0, w_pts[i], w_pts[(i + 1) % 6]],
            closed=True, facecolor="#e0f2fe", edgecolor="#7dd3fc", linewidth=0.65, zorder=1,
        ))
        hat_fc = "#fef3c7" if i == 1 else "#f8fafc"
        axA.add_patch(Polygon(
            [w_pts[i], ap_pts[i], w_pts[(i + 1) % 6]],
            closed=True, facecolor=hat_fc, edgecolor="#cbd5e1", linewidth=0.65, zorder=1,
        ))

    # 2. Shade private fan sector triangles on w1..w5
    for idx, fp in fan_pts.items():
        a_prev = ap_pts[(idx - 1) % 6]
        a_cur = ap_pts[idx]
        axA.add_patch(Polygon([w_pts[idx], a_prev, fp], closed=True, facecolor="#f1f5f9", edgecolor="#cbd5e1", linewidth=0.6, zorder=1))
        axA.add_patch(Polygon([w_pts[idx], fp, a_cur], closed=True, facecolor="#f1f5f9", edgecolor="#cbd5e1", linewidth=0.6, zorder=1))

    # 3. Shade (i) the deg(w0)=5 1-ring spoke bridge triangle (w0, a5, a0)!
    axA.add_patch(Polygon(
        [w_pts[0], ap_pts[5], ap_pts[0]],
        closed=True, facecolor="#ffedd5", edgecolor="#ea580c", linewidth=1.15, zorder=2,
    ))

    # 4. Shade (ii) the two 3-ring outer triangles meeting at u* across deg(a1)=5 hat pinch!
    axA.add_patch(Polygon(
        [fan_pts[1], ap_pts[1], u_star],
        closed=True, facecolor="#fce7f3", edgecolor="#db2777", linewidth=0.85, linestyle="--", zorder=2,
    ))
    axA.add_patch(Polygon(
        [ap_pts[1], fan_pts[2], u_star],
        closed=True, facecolor="#fce7f3", edgecolor="#db2777", linewidth=0.85, linestyle="--", zorder=2,
    ))

    # Draw 1-ring spokes and 1-ring cycle
    for i in range(6):
        a, b = w_pts[i], w_pts[(i + 1) % 6]
        axA.plot([v0[0], a[0]], [v0[1], a[1]], color="#2563eb", linewidth=0.95, zorder=3)
        axA.plot([a[0], b[0]], [a[1], b[1]], color="#1e40af", linewidth=1.50, zorder=4)

    # Draw 2-ring boundary walk Z
    z_walk = [
        ap_pts[0], fan_pts[1], ap_pts[1], fan_pts[2], ap_pts[2],
        fan_pts[3], ap_pts[3], fan_pts[4], ap_pts[4], fan_pts[5], ap_pts[5],
    ]
    for i in range(len(z_walk) - 1):
        p, q = z_walk[i], z_walk[i + 1]
        axA.plot([p[0], q[0]], [p[1], q[1]], color="#16a34a", linewidth=1.45, zorder=5)
    # Direct deg(w0)=5 2-ring bridge edge (a5, a0)
    axA.plot([ap_pts[5][0], ap_pts[0][0]], [ap_pts[5][1], ap_pts[0][1]], color="#ea580c", linewidth=1.9, zorder=5)

    # Unique 5th dart from deg-5 shared hat a1 into S3(v0) -> u*
    axA.plot([ap_pts[1][0], u_star[0]], [ap_pts[1][1], u_star[1]], color="#dc2626", linewidth=2.1, zorder=6)

    # Curved walkRightPure arrow arcing cleanly ABOVE u* without crossing 3-ring dashed edges
    axA.add_patch(FancyArrowPatch(
        (u_star[0] + 0.28, u_star[1] + 0.02),
        (u_star[0] - 0.28, u_star[1] + 0.02),
        connectionstyle="arc3,rad=0.52",
        arrowstyle="-|>,head_length=4.0,head_width=2.4",
        color="#be123c", linewidth=1.1, zorder=8,
    ))

    # Vertex circles
    axA.add_patch(Circle(v0, 0.060, facecolor="#0f172a", edgecolor="black", linewidth=0.8, zorder=7))
    for i, pt in enumerate(w_pts):
        fc = "#ea580c" if i == 0 else "#2563eb"
        axA.add_patch(Circle(pt, 0.055, facecolor=fc, edgecolor="#0f172a", linewidth=0.75, zorder=7))
    for i, pt in enumerate(ap_pts):
        fc = "#dc2626" if i == 1 else "#f59e0b"
        r_c = 0.060 if i == 1 else 0.048
        axA.add_patch(Circle(pt, r_c, facecolor=fc, edgecolor="#0f172a", linewidth=0.8, zorder=8))
    for fp in fan_pts.values():
        axA.add_patch(Circle(fp, 0.045, facecolor="#22c55e", edgecolor="#14532d", linewidth=0.75, zorder=7))
    axA.add_patch(Circle(u_star, 0.060, facecolor="#db2777", edgecolor="#4c0519", linewidth=0.9, zorder=9))

    # Clean labels centered inside edge-free triangular interiors!
    # v0 label inside triangle (v0, w3, w4)
    axA.text(v0[0] - 0.16, v0[1] - 0.13, r"$v_0$", ha="center", va="center", fontsize=7.6, fontweight="bold")
    # w0 label inside triangle (v0, w5, w0)
    axA.text(v0[0] + 0.30, v0[1] - 0.06, r"$w_0$", ha="center", va="center", fontsize=7.2, fontweight="bold", color="#9a3412")
    # w1 label inside triangle (v0, w0, w1)
    axA.text(v0[0] + 0.24, v0[1] + 0.24, r"$w_1$", ha="center", va="center", fontsize=7.2, fontweight="bold", color="#1e40af")
    # w2 label inside triangle (v0, w2, w3)
    axA.text(v0[0] - 0.27, v0[1] + 0.16, r"$w_2$", ha="center", va="center", fontsize=7.2, fontweight="bold", color="#1e40af")

    axA.text(ap_pts[0][0] + 0.08, ap_pts[0][1] + 0.02, r"$a_0$", ha="left", va="center", fontsize=7.4, fontweight="bold", color="#92400e")
    axA.text(ap_pts[5][0] + 0.08, ap_pts[5][1] - 0.02, r"$a_5$", ha="left", va="center", fontsize=7.4, fontweight="bold", color="#92400e")
    axA.text(1.04, -0.02, r"$\deg(w_0)=5$" + "\nbridge", ha="left", va="center", fontsize=6.8, color="#9a3412")

    # a1 label centered inside yellow hat triangle (w1, a1, w2)
    axA.text(ap_pts[1][0], ap_pts[1][1] - 0.25, r"$a_1$", ha="center", va="center", fontsize=7.3, fontweight="bold", color="#991b1b")
    axA.text(fan_pts[1][0] + 0.08, fan_pts[1][1] + 0.04, r"$Z[t\!-\!1]$", ha="left", va="bottom", fontsize=6.8, color="#166534")
    axA.text(fan_pts[2][0] - 0.08, fan_pts[2][1] + 0.04, r"$Z[t\!+\!1]$", ha="right", va="bottom", fontsize=6.8, color="#166534")
    axA.text(ap_pts[2][0] - 0.08, ap_pts[2][1] + 0.03, r"$a_2$", ha="right", va="bottom", fontsize=7.4, fontweight="bold", color="#92400e")

    axA.text(
        u_star[0] + 0.02, u_star[1] + 0.22,
        r"$u^* \in S_3(v_0)$: $\mathrm{walkRightPure}$ ($\deg a_1 = 5$)",
        ha="center", va="bottom", fontsize=7.1, fontweight="bold", color="#9f1239",
    )
    axA.text(0.06, -1.52, r"Chordless 1-ring  |  Walk $Z$ ($a_1\!=\!Z[t]$)  |  $2000+(t\!-\!1) \equiv 2000+t$",
             ha="center", va="top", fontsize=6.9, color="#334155")

    # --- Panel B: Exact Loop-Free CM Spoke-Path Contraction T -> T/X ---
    axB.set_title(
        r"$\mathbf{B}$   Loop-free $\mathrm{CM}$ contraction ($T \to T/X$)",
        loc="left", pad=6, fontsize=8.6,
    )
    axB.set_xlim(-0.88, 7.62)
    axB.set_ylim(-1.82, 1.82)
    axB.set_aspect("equal", adjustable="datalim")
    axB.axis("off")

    # Left (T): 8-ring (rho_0 top .. rho_4 bottom .. rho_7) + 3 interior vertices:
    #   u (central, deg 6: rho_0, rho_1, v_R, rho_4, rho_5, v_L)
    #   v_L (left, deg 5: u, rho_5, rho_6, rho_7, rho_0)
    #   v_R (right, deg 5: u, rho_1, rho_2, rho_3, rho_4)
    cL = (1.64, 0.04)
    rL = 1.02
    ptsL = [
        (cL[0] + rL * math.cos(math.radians(90 - 45 * k)),
         cL[1] + rL * math.sin(math.radians(90 - 45 * k)))
        for k in range(8)
    ]
    u_int = (cL[0], cL[1])
    v_L = (cL[0] - 0.48 * rL, cL[1] + 0.08 * rL)
    v_R = (cL[0] + 0.48 * rL, cL[1] - 0.08 * rL)

    axB.add_patch(Polygon(ptsL, closed=True, facecolor="#f5f3ff", edgecolor="#6d28d9", linewidth=1.55, zorder=2))

    # All 12 triangles in T: draw every uncontracted interior edge explicitly!
    kept_edges_T = [
        (u_int, ptsL[1]), (u_int, v_R), (u_int, ptsL[5]), (u_int, v_L),
        (v_R, ptsL[1]), (v_R, ptsL[2]), (v_R, ptsL[3]), (v_R, ptsL[4]),
        (v_L, ptsL[5]), (v_L, ptsL[6]), (v_L, ptsL[7]), (v_L, ptsL[0]),
    ]
    for pa, pb in kept_edges_T:
        axB.plot([pa[0], pb[0]], [pa[1], pb[1]], color="#64748b", linewidth=0.85, zorder=3)

    # Highlight 2-edge contracted spoke path X = {rho_0 u, u rho_4} in bold red
    axB.plot([ptsL[0][0], u_int[0], ptsL[4][0]], [ptsL[0][1], u_int[1], ptsL[4][1]],
             color="#dc2626", linewidth=2.5, zorder=5)

    # Forbidden exterior chord {rho_0, rho_4} curving generously outside left boundary so rho_6 is clear
    t_arc = np.linspace(0.0, 1.0, 80)
    p0, ctrl, p4 = ptsL[0], (-1.42, cL[1]), ptsL[4]
    arc_x = (1 - t_arc) ** 2 * p0[0] + 2 * (1 - t_arc) * t_arc * ctrl[0] + t_arc ** 2 * p4[0]
    arc_y = (1 - t_arc) ** 2 * p0[1] + 2 * (1 - t_arc) * t_arc * ctrl[1] + t_arc ** 2 * p4[1]
    axB.plot(arc_x, arc_y, linestyle="--", linewidth=1.15, color="#ef4444", zorder=4)
    mid_x = 0.25 * p0[0] + 0.5 * ctrl[0] + 0.25 * p4[0]
    axB.text(mid_x, cL[1], r"$\times$", ha="center", va="center", fontsize=11, fontweight="bold", color="#b91c1c", zorder=8)
    axB.text(0.10, 1.32, r"No exterior chord ($\mathrm{NoSep}$)", ha="center", va="bottom", fontsize=7.0, color="#991b1b")

    for k, pt in enumerate(ptsL):
        fc = "#dc2626" if k in (0, 4) else "#6d28d9"
        axB.add_patch(Circle(pt, 0.062, facecolor=fc, edgecolor="#0f172a", linewidth=0.8, zorder=6))
    axB.add_patch(Circle(u_int, 0.066, facecolor="#dc2626", edgecolor="#0f172a", linewidth=0.8, zorder=7))
    for pt in [v_L, v_R]:
        axB.add_patch(Circle(pt, 0.058, facecolor="#0d9488", edgecolor="#0f172a", linewidth=0.8, zorder=7))

    # Labels on T placed in edge-free interiors
    axB.text(ptsL[0][0] + 0.09, ptsL[0][1] + 0.06, r"$\rho_0$", ha="left", va="bottom", fontsize=7.5, fontweight="bold", color="#991b1b")
    axB.text(ptsL[1][0] + 0.08, ptsL[1][1] + 0.04, r"$\rho_1$", ha="left", va="bottom", fontsize=7.0, color="#4c1d95")
    axB.text(ptsL[2][0] + 0.09, ptsL[2][1], r"$\rho_2$", ha="left", va="center", fontsize=7.0, color="#4c1d95")
    axB.text(ptsL[3][0] + 0.08, ptsL[3][1] - 0.04, r"$\rho_3$", ha="left", va="top", fontsize=7.0, color="#4c1d95")
    axB.text(ptsL[4][0] + 0.09, ptsL[4][1] - 0.06, r"$\rho_4$", ha="left", va="top", fontsize=7.5, fontweight="bold", color="#991b1b")
    axB.text(ptsL[5][0] - 0.08, ptsL[5][1] - 0.06, r"$\rho_5$", ha="right", va="top", fontsize=7.0, color="#4c1d95")
    axB.text(ptsL[6][0] - 0.09, ptsL[6][1], r"$\rho_6$", ha="right", va="center", fontsize=7.0, color="#4c1d95")
    axB.text(ptsL[7][0] - 0.08, ptsL[7][1] + 0.06, r"$\rho_7$", ha="right", va="bottom", fontsize=7.0, color="#4c1d95")

    # u centered inside (u, rho_1, v_R), v_L inside (v_L, rho_6, rho_7), v_R inside (v_R, rho_2, rho_3)
    axB.text(u_int[0] + 0.25, u_int[1] + 0.09, r"$u$", ha="center", va="center", fontsize=7.4, fontweight="bold", color="#991b1b")
    axB.text(v_L[0] - 0.22, v_L[1] + 0.18, r"$v_L$", ha="center", va="center", fontsize=7.1, fontweight="bold", color="#0f766e")
    axB.text(v_R[0] + 0.22, v_R[1] - 0.16, r"$v_R$", ha="center", va="center", fontsize=7.1, fontweight="bold", color="#0f766e")
    axB.text(cL[0], -1.44, r"Patch in $T$ ($\deg = 6,5,5;\; |X|=2$)", ha="center", va="top", fontsize=7.2, color="#334155")

    # Arrow T -> T / X
    axB.add_patch(FancyArrowPatch(
        (3.10, 0.04), (3.98, 0.04),
        arrowstyle="-|>,head_length=4.5,head_width=2.7", linewidth=1.2, color="#334155",
    ))
    axB.text(3.54, 0.18, r"$\pi_X$", ha="center", va="bottom", fontsize=7.8, fontweight="bold")
    axB.text(3.54, -0.14, "flips", ha="center", va="top", fontsize=6.9, color="#475569")

    # Right (T / X): Exact figure-eight quotient of 7 ring vertices + 2 kept interior vertices (v_L, v_R)!
    p_merge = (5.78, 0.04)
    q_r1 = (6.52, 0.78)
    q_r2 = (7.28, 0.04)
    q_r3 = (6.52, -0.70)
    q_vR = (6.52, 0.04)

    q_r7 = (5.04, 0.78)
    q_r6 = (4.28, 0.04)
    q_r5 = (5.04, -0.70)
    q_vL = (5.04, 0.04)

    axB.add_patch(Polygon([p_merge, q_r1, q_r2, q_r3], closed=True, facecolor="#ecfdf5", edgecolor="#0d9488", linewidth=1.55, zorder=2))
    axB.add_patch(Polygon([p_merge, q_r5, q_r6, q_r7], closed=True, facecolor="#ecfdf5", edgecolor="#0d9488", linewidth=1.55, zorder=2))

    for nb in [p_merge, q_r1, q_r2, q_r3]:
        axB.plot([q_vR[0], nb[0]], [q_vR[1], nb[1]], color="#64748b", linewidth=0.85, zorder=3)
    for nb in [p_merge, q_r5, q_r6, q_r7]:
        axB.plot([q_vL[0], nb[0]], [q_vL[1], nb[1]], color="#64748b", linewidth=0.85, zorder=3)

    for pt in [q_r1, q_r2, q_r3, q_r5, q_r6, q_r7]:
        axB.add_patch(Circle(pt, 0.058, facecolor="#6d28d9", edgecolor="#0f172a", linewidth=0.8, zorder=6))
    for pt in [q_vL, q_vR]:
        axB.add_patch(Circle(pt, 0.058, facecolor="#0d9488", edgecolor="#0f172a", linewidth=0.8, zorder=7))
    axB.add_patch(Circle(p_merge, 0.082, facecolor="#facc15", edgecolor="#854d0e", linewidth=1.0, zorder=8))

    axB.text(p_merge[0], p_merge[1] + 1.02, r"$[\rho_0] = [\rho_4]$", ha="center", va="bottom",
             fontsize=7.5, fontweight="bold", color="#854d0e")
    axB.add_patch(FancyArrowPatch(
        (p_merge[0], p_merge[1] + 0.96), (p_merge[0], p_merge[1] + 0.14),
        arrowstyle="-|>,head_length=3.8,head_width=2.3", linewidth=0.9, color="#854d0e",
    ))

    axB.text(q_r1[0] + 0.06, q_r1[1] + 0.06, r"$\rho_1$", ha="left", va="bottom", fontsize=7.0, color="#4c1d95")
    axB.text(q_r2[0] + 0.08, q_r2[1], r"$\rho_2$", ha="left", va="center", fontsize=7.0, color="#4c1d95")
    axB.text(q_r3[0] + 0.06, q_r3[1] - 0.06, r"$\rho_3$", ha="left", va="top", fontsize=7.0, color="#4c1d95")

    axB.text(q_r7[0] - 0.06, q_r7[1] + 0.06, r"$\rho_7$", ha="right", va="bottom", fontsize=7.0, color="#4c1d95")
    axB.text(q_r6[0] - 0.08, q_r6[1], r"$\rho_6$", ha="right", va="center", fontsize=7.0, color="#4c1d95")
    axB.text(q_r5[0] - 0.06, q_r5[1] - 0.06, r"$\rho_5$", ha="right", va="top", fontsize=7.0, color="#4c1d95")

    axB.text(q_vL[0] - 0.10, q_vL[1] + 0.13, r"$v_L$", ha="right", va="bottom", fontsize=7.1, fontweight="bold", color="#0f766e")
    axB.text(q_vR[0] + 0.10, q_vR[1] + 0.13, r"$v_R$", ha="left", va="bottom", fontsize=7.1, fontweight="bold", color="#0f766e")
    axB.text(5.78, -1.44, r"Loop-free $T / X$ ($7$ ring + $2$ int., $8$ tris)", ha="center", va="top", fontsize=7.2, color="#0f766e")

    save_both(fig, "fig4_immersion_rigidity")


def main() -> None:
    parser = argparse.ArgumentParser(description="Build macros and vector figures for four_colour_formal_2026.")
    parser.add_argument("--audit-log", type=Path, default=None, help="Optional path to #print axioms output log.")
    args = parser.parse_args()

    PAPER_DIR.mkdir(parents=True, exist_ok=True)
    FIG_DIR.mkdir(parents=True, exist_ok=True)

    configure_matplotlib()
    metrics = collect_metrics(args.audit_log)
    write_macros(metrics)

    make_fig1(metrics)
    make_fig2(metrics)
    make_fig3(metrics)
    make_fig4()

    print(
        f"[build_paper_assets] Generated audit_macros.tex + paper_metrics.json + fig1..fig4.pdf/.png "
        f"(cone={metrics['cone_files_total']} modules / {metrics['cone_loc_total']:,} LOC, "
        f"words={metrics['words_depth_zero']:,} depth0 + {metrics['words_rule_dfs']:,} ruleDFS + "
        f"{metrics['total_emb_words']:,} emb = {metrics['total_words']:,}, "
        f"axioms={metrics['axioms']['std']} std + {metrics['axioms']['native_decide']} native_decide)"
    )


if __name__ == "__main__":
    main()
