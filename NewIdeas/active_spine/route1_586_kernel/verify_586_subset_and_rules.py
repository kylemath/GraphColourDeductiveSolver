#!/usr/bin/env python3
"""
Step 1 & 2 Verification Script:
1. Extracts activeCfgs586Hex, rules281Hex, cp3125Hex, phi625Hex, and CertD05..15 from commit 4ca57d306.
2. Compares all 586 active configs bit-for-bit against HEAD's FourColor/Discharging/DischargingData633.lean.
3. Audits rules281 (divisibility by 126, mirror closure, R2/3-ring variable usage, signed weight distribution).
4. Independently computes exact signed maxsat cpVal across all 3,125 5-grams at SCALE=20 and compares against 4ca57d306's cp3125Data.
5. Generates canonical positive-charge link words (both > 0 and >= 0) across d=5..15 and audits every word & embedding in CertD05..15.
"""

from __future__ import annotations
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
COMMIT = "4ca57d306"
BASE_4CA = "GCOct26/metaproof_experiments/single_rule_k3_compiler/discharging"
OUT_DIR = REPO_ROOT / "NewIdeas/active_spine/route1_586_kernel"


def git_show(rel_path: str) -> str:
    res = subprocess.run(
        ["git", "show", f"{COMMIT}:{rel_path}"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    return res.stdout


def extract_lean_string(src: str, def_name: str) -> str:
    m = re.search(rf'def\s+{re.escape(def_name)}\s*:\s*String\s*:=\s*"([^"]*)"', src)
    if not m:
        raise ValueError(f"Could not find string def {def_name}")
    return m.group(1)


def read_hex3(s: str, pos: int) -> Tuple[int, int]:
    return int(s[pos : pos + 3], 16), pos + 3


def read_hex6(s: str, pos: int) -> Tuple[int, int]:
    return int(s[pos : pos + 6], 16), pos + 6


@dataclass(frozen=True, order=True)
class Range:
    lo: int
    hi: int

    def is_full(self) -> bool:
        return self.lo == 5 and self.hi == 9

    def contains(self, v: int) -> bool:
        return self.lo <= v <= self.hi


@dataclass(frozen=True, order=True)
class Sub:
    sp: Range
    hat: Range
    fans: Tuple[Range, ...]


@dataclass(frozen=True, order=True)
class Part3B:
    nU: int
    nV: int
    weight: int
    subsU: Tuple[Sub, ...]
    subsV: Tuple[Sub, ...]


@dataclass(frozen=True)
class ConfigSpec:
    id: int
    ring: int
    m: int
    deg: Tuple[int, ...]
    rot: Tuple[Tuple[Tuple[bool, int], ...], ...]


def decode_subs(s: str, pos: int, n: int) -> Tuple[Tuple[Sub, ...], int]:
    subs = []
    for _ in range(n):
        slo, pos = read_hex3(s, pos)
        shi, pos = read_hex3(s, pos)
        hlo, pos = read_hex3(s, pos)
        hhi, pos = read_hex3(s, pos)
        nf, pos = read_hex3(s, pos)
        fans = []
        for _ in range(nf):
            flo, pos = read_hex3(s, pos)
            fhi, pos = read_hex3(s, pos)
            fans.append(Range(flo, fhi))
        subs.append(Sub(Range(slo, shi), Range(hlo, hhi), tuple(fans)))
    return tuple(subs), pos


def decode_rules_hex(s: str) -> List[Part3B]:
    n_parts, pos = read_hex3(s, 0)
    out = []
    for _ in range(n_parts):
        nU, pos = read_hex3(s, pos)
        nV, pos = read_hex3(s, pos)
        w_code, pos = read_hex6(s, pos)
        weight = w_code - 1000000
        su, pos = decode_subs(s, pos, nU)
        sv, pos = decode_subs(s, pos, nV) if nV > 0 else ((), pos)
        out.append(Part3B(nU, nV, weight, su, sv))
    assert pos == len(s), f"Trailing bytes in rules hex: {pos} != {len(s)}"
    return out


def decode_cfgs_hex(s: str) -> List[Optional[ConfigSpec]]:
    n_slots, pos = read_hex3(s, 0)
    out: List[Optional[ConfigSpec]] = []
    for cid in range(n_slots):
        flag, pos = read_hex3(s, pos)
        if flag == 0:
            out.append(None)
        else:
            assert flag == 1, f"Unexpected flag {flag} at cid {cid}"
            ring, pos = read_hex3(s, pos)
            m, pos = read_hex3(s, pos)
            deg = []
            for _ in range(m):
                dg, pos = read_hex3(s, pos)
                deg.append(dg)
            rot = []
            for a in range(m):
                row = []
                for _ in range(deg[a]):
                    rk, pos = read_hex3(s, pos)
                    rv, pos = read_hex3(s, pos)
                    assert rk in (0, 1), f"Unexpected rk {rk}"
                    row.append((rk == 1, rv))
                rot.append(tuple(row))
            out.append(ConfigSpec(cid, ring, m, tuple(deg), tuple(rot)))
    assert pos == len(s), f"Trailing bytes in cfgs hex: {pos} != {len(s)}"
    return out


def decode_signed_hex6_array(s: str) -> List[int]:
    n, pos = read_hex6(s, 0)
    out = []
    for _ in range(n):
        code, pos = read_hex6(s, pos)
        out.append(code - 1000000)
    assert pos == len(s), f"Trailing bytes in signed hex6 array: {pos} != {len(s)}"
    return out


def parse_head_rsst633() -> List[ConfigSpec]:
    text = (REPO_ROOT / "FourColor/Discharging/DischargingData633.lean").read_text()
    cfgs: Dict[int, ConfigSpec] = {}
    # Each line looks like: mkCfg <id> <ring> #[#[R 1, I 1, ...], ...]
    pattern = re.compile(r"mkCfg\s+(\d+)\s+(\d+)\s+#\[(.*)\]\s*,?\s*$")
    for line in text.splitlines():
        m = pattern.search(line.strip())
        if not m:
            continue
        cid = int(m.group(1))
        ring = int(m.group(2))
        body = m.group(3)
        # Parse inner #[...] rows
        rows_raw = re.findall(r"#\[([^\]]*)\]", body)
        rot = []
        deg = []
        for rr in rows_raw:
            items = re.findall(r"([IR])\s+(\d+)", rr)
            row = tuple((tok == "R", int(val)) for tok, val in items)
            rot.append(row)
            deg.append(len(row))
        cfgs[cid] = ConfigSpec(cid, ring, len(rot), tuple(deg), tuple(rot))
    assert len(cfgs) == 633, f"Expected 633 configs in HEAD, parsed {len(cfgs)}"
    return [cfgs[i] for i in range(633)]


def mirror_subs_u(subs: Tuple[Sub, ...]) -> Tuple[Sub, ...]:
    n = len(subs)
    if n == 0:
        return ()
    out = []
    for k in range(n):
        idx_sp = (4 + 2 * n - k) % n
        idx_hat = (5 + 2 * n - k) % n
        out.append(Sub(subs[idx_sp].sp, subs[idx_hat].hat, tuple(reversed(subs[idx_sp].fans))))
    return tuple(out)


def mirror_subs_v(subs: Tuple[Sub, ...]) -> Tuple[Sub, ...]:
    n = len(subs)
    if n == 0:
        return ()
    out = []
    for k in range(n):
        idx_sp = (2 * n - k) % n
        idx_hat = (1 + 2 * n - k) % n
        out.append(Sub(subs[idx_sp].sp, subs[idx_hat].hat, tuple(reversed(subs[idx_sp].fans))))
    return tuple(out)


def mirror_part3b(p: Part3B) -> Part3B:
    return Part3B(p.nU, p.nV, p.weight, mirror_subs_u(p.subsU), mirror_subs_v(p.subsV))


def npriv(L: int) -> int:
    if L == 5:
        return 0
    if L >= 9:
        return 3
    return L - 5


def r2_base_at(link: List[int], u: int) -> int:
    s = 0
    for k in range(u):
        s += npriv(link[k]) + 1
    return s


def sym_spoke(d: int, link: List[int], is_out: bool, i: int, sj: int) -> Tuple[str, int]:
    if is_out:
        return ("const", link[(i + sj) % d])
    L = link[i]
    im1 = (i + d - 1) % d
    ip1 = (i + 1) % d
    if sj == 0:
        return ("const", min(d, 9))
    if sj == 1:
        return ("const", link[im1])
    if sj == L - 1:
        return ("const", link[ip1])
    if sj == 2:
        return ("var", 100 + im1)
    if sj == L - 2:
        return ("var", 100 + i)
    return ("var", 200 + 3 * i + (sj - 3))


def sym_hat(d: int, link: List[int], is_out: bool, i: int, sj: int) -> Tuple[str, int]:
    if is_out:
        k = (i + sj) % d
        return ("var", 100 + (k + d - 1) % d)
    L = link[i]
    im1 = (i + d - 1) % d
    im2 = (i + d - 2) % d
    ip1 = (i + 1) % d
    ip2 = (i + 2) % d
    if sj == 0:
        return ("const", link[ip2])
    if sj == 1:
        return ("const", link[im2])
    if sj == L - 1:
        Lp1 = link[ip1]
        return ("var", 100 + ip1) if Lp1 == 5 else ("var", 200 + 3 * ip1)
    if sj == 2:
        Lm1 = link[im1]
        return ("var", 100 + im2) if Lm1 == 5 else ("var", 200 + 3 * im1 + (npriv(Lm1) - 1))
    return ("var", 300 + r2_base_at(link, i) + (sj - 3))


def sym_fan(d: int, link: List[int], is_out: bool, i: int, sj: int, nf: int, fi: int) -> Tuple[str, int]:
    if is_out:
        k = (i + sj) % d
        Lk = link[k]
        if 6 <= Lk <= 8 and fi < Lk - 5:
            return ("var", 200 + 3 * k + fi)
        return ("invalid", 0)
    L = link[i]
    im1 = (i + d - 1) % d
    im2 = (i + d - 2) % d
    ip1 = (i + 1) % d
    mR2 = r2_base_at(link, d)
    if sj == 0:
        if 6 <= d <= 8 and fi < d - 5:
            return ("const", link[(i + 3 + fi) % d])
        return ("invalid", 0)
    if sj == 1:
        Lm1 = link[im1]
        if 6 <= Lm1 <= 8 and fi < Lm1 - 5:
            return ("var", 100 + im2) if fi == 0 else ("var", 200 + 3 * im1 + (fi - 1))
        return ("invalid", 0)
    if sj == L - 1:
        Lp1 = link[ip1]
        if 6 <= Lp1 <= 8 and fi < Lp1 - 5:
            return ("var", 200 + 3 * ip1 + (fi + 1)) if fi + 1 < Lp1 - 5 else ("var", 100 + ip1)
        return ("invalid", 0)
    if sj == 2:
        mCur = r2_base_at(link, i)
        mPrev = (mCur + mR2 - 1) % mR2
        return ("var", 300 + mPrev) if fi == 0 else ("var", 400 + 3 * mCur + (fi - 1))
    if sj == L - 2:
        mCur = r2_base_at(link, ip1)
        return ("var", 400 + 3 * mCur + fi) if fi + 1 < nf else ("var", 300 + mCur)
    mCur = r2_base_at(link, i) + (sj - 2)
    return ("var", 400 + 3 * mCur + fi)


def test_sym(sd: Tuple[str, int], r: Range) -> Optional[List[Tuple[int, int, int]]]:
    if r.is_full():
        return []
    kind, val = sd
    if kind == "const":
        return [] if r.contains(val) else None
    if kind == "var":
        return [(val, r.lo, r.hi)]
    return None


def fit_rule_pure(d: int, link: List[int], is_out: bool, i: int, p: Part3B) -> Optional[Tuple[Tuple[int, int, int], ...]]:
    if p.nV != 0 or p.weight == 0 or len(p.subsU) != p.nU:
        return None
    if is_out:
        if not (5 <= d <= 8 and p.nU == d):
            return None
        n = d
    else:
        L = link[i]
        if not (L <= 8 and p.nU == L):
            return None
        n = L
    raw: List[Tuple[int, int, int]] = []
    for j, sb in enumerate(p.subsU):
        sj = (n - 2 + j) % n
        c1 = test_sym(sym_spoke(d, link, is_out, i, sj), sb.sp)
        if c1 is None:
            return None
        raw.extend(c1)
        if not sb.hat.is_full():
            c2 = test_sym(sym_hat(d, link, is_out, i, sj), sb.hat)
            if c2 is None:
                return None
            raw.extend(c2)
        if not all(f.is_full() for f in sb.fans):
            if sb.sp.lo == sb.sp.hi and 6 <= sb.sp.lo <= 8 and len(sb.fans) == sb.sp.lo - 5:
                nf = sb.sp.lo - 5
                for fi, rf in enumerate(sb.fans):
                    c3 = test_sym(sym_fan(d, link, is_out, i, sj, nf, fi), rf)
                    if c3 is None:
                        return None
                    raw.extend(c3)
            else:
                return None
    # Merge conditions
    by_var: Dict[int, Tuple[int, int]] = {}
    for vc, lo, hi in raw:
        if vc in by_var:
            lo = max(lo, by_var[vc][0])
            hi = min(hi, by_var[vc][1])
        if lo > hi:
            return None
        by_var[vc] = (lo, hi)
    return tuple((vc, lo, hi) for vc, (lo, hi) in sorted(by_var.items()))


def build_in_sector(d: int, link: List[int], i: int, rules: List[Part3B]):
    plus_list = []
    minus_list = []
    for p in rules:
        cs = fit_rule_pure(d, link, False, i, p)
        if cs is not None:
            if p.weight > 0:
                plus_list.append((p.weight, cs))
            else:
                minus_list.append((-p.weight, cs))
    return plus_list, minus_list


def eval_maxsat_exact(plus_list, minus_list) -> int:
    # Exact DFS branch-and-bound over all variables appearing in plus_list + minus_list
    vars_set = sorted({vc for _, cs in plus_list + minus_list for vc, _, _ in cs})
    if not vars_set:
        return sum(w for w, _ in plus_list) - sum(w for w, _ in minus_list)
    vidx = {vc: idx for idx, vc in enumerate(vars_set)}
    nv = len(vars_set)

    # Convert to bitmasks over values 5..9
    def iv_mask(lo: int, hi: int) -> int:
        m = 0
        for v in range(5, 10):
            if lo <= v <= hi:
                m |= 1 << (v - 5)
        return m

    p_terms = [(w, [(vidx[vc], iv_mask(lo, hi)) for vc, lo, hi in cs]) for w, cs in plus_list]
    m_terms = [(w, [(vidx[vc], iv_mask(lo, hi)) for vc, lo, hi in cs]) for w, cs in minus_list]

    # Precompute equivalence classes of values 5..9 per variable
    classes = []
    for k in range(nv):
        sigs: Dict[Tuple[bool, ...], List[int]] = defaultdict(list)
        relevant = []
        for _, conds in p_terms + m_terms:
            for ck, cm in conds:
                if ck == k:
                    relevant.append(cm)
        for vi in range(5):
            bit = 1 << vi
            sig = tuple((cm & bit) != 0 for cm in relevant)
            sigs[sig].append(vi)
        classes.append([vs[0] for vs in sigs.values()])

    # Split into connected components of variables for instant exactness
    adj = [set() for _ in range(nv)]
    for _, conds in p_terms + m_terms:
        ks = [ck for ck, _ in conds]
        for a in ks:
            for b in ks:
                if a != b:
                    adj[a].add(b)
    vis = [False] * nv
    const_val = sum(w for w, cs in p_terms if not cs) - sum(w for w, cs in m_terms if not cs)
    total = const_val
    for s in range(nv):
        if vis[s]:
            continue
        comp = []
        stack = [s]
        vis[s] = True
        while stack:
            u = stack.pop()
            comp.append(u)
            for nb in adj[u]:
                if not vis[nb]:
                    vis[nb] = True
                    stack.append(nb)
        comp_set = set(comp)
        loc_idx = {u: idx for idx, u in enumerate(comp)}
        loc_p = [(w, [(loc_idx[ck], cm) for ck, cm in cs]) for w, cs in p_terms if cs and cs[0][0] in comp_set]
        loc_m = [(w, [(loc_idx[ck], cm) for ck, cm in cs]) for w, cs in m_terms if cs and cs[0][0] in comp_set]
        # Branch and bound over comp
        nc = len(comp)
        best = -10**9
        # Precompute max_k for each minus term
        m_finish = [[] for _ in range(nc)]
        for ti, (w, cs) in enumerate(loc_m):
            mk = max(ck for ck, _ in cs)
            m_finish[mk].append((ti, w))
        # For each k and vi, which p/m terms die?
        p_kill = [[0] * 5 for _ in range(nc)]
        for ti, (w, cs) in enumerate(loc_p):
            for ck, cm in cs:
                for vi in range(5):
                    if not (cm & (1 << vi)):
                        p_kill[ck][vi] |= 1 << ti
        m_kill = [[0] * 5 for _ in range(nc)]
        for ti, (w, cs) in enumerate(loc_m):
            for ck, cm in cs:
                for vi in range(5):
                    if not (cm & (1 << vi)):
                        m_kill[ck][vi] |= 1 << ti
        p_ws = [w for w, _ in loc_p]

        def dfs(k: int, cur_p: int, cur_m: int, alive_p: int, alive_m: int):
            nonlocal best
            if cur_p - cur_m <= best:
                return
            if k == nc:
                if cur_p - cur_m > best:
                    best = cur_p - cur_m
                return
            orig_u = comp[k]
            for vi in classes[orig_u]:
                dead_p = alive_p & p_kill[k][vi]
                np = cur_p
                tmp = dead_p
                while tmp:
                    lsb = tmp & -tmp
                    np -= p_ws[lsb.bit_length() - 1]
                    tmp ^= lsb
                nalive_m = alive_m & ~m_kill[k][vi]
                nm = cur_m
                for ti, mw in m_finish[k]:
                    if (nalive_m >> ti) & 1:
                        nm += mw
                dfs(k + 1, np, nm, alive_p & ~dead_p, nalive_m)

        init_p = sum(p_ws)
        dfs(0, init_p, 0, (1 << len(loc_p)) - 1, (1 << len(loc_m)) - 1)
        total += best
    return total


def is_canon_link(w: Tuple[int, ...]) -> bool:
    d = len(w)
    for r in range(d):
        rot = tuple(w[(i + r) % d] for i in range(d))
        rev = tuple(w[(r + d - i) % d] for i in range(d))
        if rot < w or rev < w:
            return False
    return True


def gen_canon_links(d: int) -> List[Tuple[int, ...]]:
    out = []

    def rec(pref: List[int]):
        if len(pref) == d:
            t = tuple(pref)
            if is_canon_link(t):
                out.append(t)
            return
        lo = 5 if not pref else pref[0]
        for v in range(lo, 10):
            pref.append(v)
            rec(pref)
            pref.pop()

    rec([])
    return out


def gen_cplus_words(d: int, scale: int, cp3125: List[int], strict: bool) -> List[Tuple[int, ...]]:
    emax_c = [0] * 10
    for c in range(5, 10):
        emax_c[c] = max(
            cp3125[a * 625 + b * 125 + (c - 5) * 25 + dd * 5 + e]
            for a in range(5)
            for b in range(5)
            for dd in range(5)
            for e in range(5)
        )
    emax_all = max(emax_c[5:10])
    base_q = scale * (6 - d)

    def partial_bound(pref: List[int]) -> int:
        k = len(pref)
        s = base_q
        for i in range(d):
            if 2 <= i and i + 2 < k:
                idx = (
                    (pref[i - 2] - 5) * 625
                    + (pref[i - 1] - 5) * 125
                    + (pref[i] - 5) * 25
                    + (pref[i + 1] - 5) * 5
                    + (pref[i + 2] - 5)
                )
                s += cp3125[idx]
            elif i < k:
                s += emax_c[pref[i]]
            else:
                s += emax_all
        return s

    def cyc_sum(w: Tuple[int, ...]) -> int:
        s = base_q
        for i in range(d):
            idx = (
                (w[(i - 2) % d] - 5) * 625
                + (w[(i - 1) % d] - 5) * 125
                + (w[i] - 5) * 25
                + (w[(i + 1) % d] - 5) * 5
                + (w[(i + 2) % d] - 5)
            )
            s += cp3125[idx]
        return s

    out = []

    def rec(pref: List[int]):
        if len(pref) == d:
            t = tuple(pref)
            if is_canon_link(t):
                cs = cyc_sum(t)
                if (cs > 0) if strict else (cs >= 0):
                    out.append(t)
            return
        lo = 5 if not pref else pref[0]
        for v in range(lo, 10):
            pref.append(v)
            pb = partial_bound(pref)
            if (pb > 0) if strict else (pb >= 0):
                rec(pref)
            pref.pop()

    rec([])
    return out


def parse_cert_shard(d: int, hex_str: str):
    n_words, pos = read_hex6(hex_str, 0)
    words = []
    for _ in range(n_words):
        link = []
        for _ in range(d):
            v, pos = read_hex3(hex_str, pos)
            link.append(v)
        n_embs, pos = read_hex3(hex_str, pos)
        embs = []
        for _ in range(n_embs):
            cfg_id, pos = read_hex3(hex_str, pos)
            m, pos = read_hex3(hex_str, pos)
            phi = []
            for _ in range(m):
                pv, pos = read_hex3(hex_str, pos)
                phi.append(pv)
            sig_code, pos = read_hex3(hex_str, pos)
            sigma = 1 if sig_code == 2 else (-1 if sig_code == 0 else 0)
            assert sigma != 0, f"Bad sigma code {sig_code}"
            shifts = []
            for _ in range(m):
                sv, pos = read_hex3(hex_str, pos)
                shifts.append(sv)
            embs.append((cfg_id, m, tuple(phi), sigma, tuple(shifts)))
        words.append((tuple(link), embs))
    assert pos == len(hex_str), f"Trailing hex bytes in CertD{d:02d}: {pos} != {len(hex_str)}"
    return words


def main():
    print("=== 1. Extracting DischargingData586.lean from 4ca57d306 ===")
    data586_src = git_show(f"{BASE_4CA}/DischargingData586.lean")
    rules281_hex = extract_lean_string(data586_src, "rules281Hex")
    cfgs586_hex = extract_lean_string(data586_src, "activeCfgs586Hex")
    phi625_hex = extract_lean_string(data586_src, "phi625Hex")
    cp3125_hex = extract_lean_string(data586_src, "cp3125Hex")

    rules281 = decode_rules_hex(rules281_hex)
    cfgs586 = decode_cfgs_hex(cfgs586_hex)
    phi625 = decode_signed_hex6_array(phi625_hex)
    cp3125_4ca = decode_signed_hex6_array(cp3125_hex)

    print(f"Decoded rules281: {len(rules281)} rules")
    print(f"Decoded activeCfgs586: {len(cfgs586)} slots, {sum(x is not None for x in cfgs586)} active, {sum(x is None for x in cfgs586)} dropped")
    print(f"Decoded phi625: len={len(phi625)}, all_zero={all(x == 0 for x in phi625)}")
    print(f"Decoded cp3125_4ca: len={len(cp3125_4ca)}, min={min(cp3125_4ca)}, max={max(cp3125_4ca)}")

    print("\n=== 2. Bit-for-Bit Subset Comparison: activeCfgs586 vs HEAD rsst633Configs ===")
    head633 = parse_head_rsst633()
    assert len(cfgs586) == 633, f"Expected 633 slots, got {len(cfgs586)}"
    active_ids = []
    dropped_ids = []
    mismatches = []
    for cid in range(633):
        c586 = cfgs586[cid]
        if c586 is None:
            dropped_ids.append(cid)
        else:
            active_ids.append(cid)
            c633 = head633[cid]
            if c586 != c633:
                mismatches.append((cid, c586, c633))
    print(f"Active count: {len(active_ids)} / 633")
    print(f"Dropped count: {len(dropped_ids)} / 633")
    print(f"Exact bit-for-bit (id, ring, m, deg, rot) matches: {len(active_ids) - len(mismatches)} / {len(active_ids)}")
    print(f"Discrepancies: {len(mismatches)}")
    assert len(active_ids) == 586 and len(mismatches) == 0
    print(f"Dropped 47 config IDs: {dropped_ids}")

    print("\n=== 3. Rules281 Audit (SCALE=2520 -> SCALE=20 via /126, Mirror Closure, R2 usage) ===")
    assert len(rules281) == 281
    assert all(p.nV == 0 and len(p.subsV) == 0 for p in rules281)
    assert all(5 <= p.nU <= 8 and len(p.subsU) == p.nU and p.weight != 0 for p in rules281)
    assert all(p.weight % 126 == 0 for p in rules281), "Not all weights divisible by 126!"

    w_hist_2520 = Counter(p.weight for p in rules281)
    rules281_s20 = [Part3B(p.nU, p.nV, p.weight // 126, p.subsU, p.subsV) for p in rules281]
    w_hist_20 = Counter(p.weight for p in rules281_s20)
    nu_hist = Counter(p.nU for p in rules281_s20)
    nu_sign_hist = Counter((p.nU, "pos" if p.weight > 0 else "neg") for p in rules281_s20)
    print(f"Weight histogram (SCALE=2520): {dict(sorted(w_hist_2520.items()))}")
    print(f"Weight histogram (SCALE=20):   {dict(sorted(w_hist_20.items()))}")
    print(f"Positive rules: {sum(1 for p in rules281_s20 if p.weight > 0)}, Negative rules: {sum(1 for p in rules281_s20 if p.weight < 0)}")
    print(f"nU histogram: {dict(sorted(nu_hist.items()))}")
    print(f"(nU, sign) histogram: {dict(sorted(nu_sign_hist.items()))}")

    # Mirror closure check
    orig_sorted = sorted(rules281_s20)
    mirr_sorted = sorted(mirror_part3b(p) for p in rules281_s20)
    mirror_closed = orig_sorted == mirr_sorted
    achiral = [i for i, p in enumerate(rules281_s20) if mirror_part3b(p) == p]
    # Also check exact pairing with DischargingPure.mirrorPerm281
    pure_src = git_show(f"{BASE_4CA}/DischargingPure.lean")
    m_perm = re.search(r"def\s+mirrorPerm281\s*:\s*Array\s+Nat\s*:=\s*#\[([^\]]+)\]", pure_src)
    perm = [int(x.strip()) for x in m_perm.group(1).split(",")]
    assert len(perm) == 281
    perm_ok = all(perm[perm[i]] == i and mirror_part3b(rules281_s20[i]) == rules281_s20[perm[i]] for i in range(281))
    print(f"Mirror closed (multiset equality at SCALE=20): {mirror_closed}")
    print(f"mirrorPerm281 involution matches SCALE=20 rules: {perm_ok}")
    print(f"Achiral rules: {len(achiral)} (indices {achiral}); Chiral pairs: {(281 - len(achiral)) // 2}")

    # Check R2 / 3-ring variable usage (exact ruleNoR2 condition from DampedB2Core)
    r2_rules = []
    for idx, p in enumerate(rules281_s20):
        uses_r2_hat = []
        uses_r2_fan = []
        for j, sb in enumerate(p.subsU):
            sj = (p.nU - 2 + j) % p.nU
            if 3 <= sj <= p.nU - 2 and not sb.hat.is_full():
                uses_r2_hat.append((j, sj, sb.hat))
            if 2 <= sj <= p.nU - 2 and not all(f.is_full() for f in sb.fans):
                uses_r2_fan.append((j, sj, sb.fans))
        if uses_r2_hat or uses_r2_fan:
            r2_rules.append((idx, p.nU, p.weight, uses_r2_hat, uses_r2_fan))
    print(f"Rules touching R2/3-ring variables (300+/400+ when incoming): {len(r2_rules)} / 281")
    for item in r2_rules[:10]:
        print("  R2 rule sample:", item)

    # Also check which spoke slots/hats/fans are constrained across rules281
    fan_rules = [i for i, p in enumerate(rules281_s20) if any(not all(f.is_full() for f in sb.fans) for sb in p.subsU)]
    hat_rules = [i for i, p in enumerate(rules281_s20) if any(not sb.hat.is_full() for sb in p.subsU)]
    print(f"Rules with non-full fans: {len(fan_rules)}; Rules with non-full hats: {len(hat_rules)}")

    print("\n=== 4. Exact Signed MaxSAT cpVal over all 3,125 5-grams at SCALE=20 ===")
    cp3125_s20 = []
    mismatches_cp = 0
    for a in range(5):
        for b in range(5):
            for c in range(5):
                for dd in range(5):
                    for e in range(5):
                        idx = a * 625 + b * 125 + c * 25 + dd * 5 + e
                        if c + 5 <= 8:
                            link10 = [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5]
                            p_all, m_all = build_in_sector(10, link10, 2, rules281_s20)
                            val = eval_maxsat_exact(p_all, m_all)
                        else:
                            val = 0
                        cp3125_s20.append(val)
                        if val * 126 != cp3125_4ca[idx]:
                            mismatches_cp += 1
                            if mismatches_cp <= 5:
                                print(f"  cp mismatch at {(a,b,c,dd,e)}: computed {val*126} vs 4ca {cp3125_4ca[idx]}")
    print(f"Computed all 3,125 exact signed maxsat cpVal at SCALE=20.")
    print(f"Exact match (cp_s20 * 126 == cp3125_4ca): {3125 - mismatches_cp} / 3125 (mismatches={mismatches_cp})")
    print(f"cp_s20 min={min(cp3125_s20)}, max={max(cp3125_s20)}")
    print(f"cp_s20 distribution: {dict(sorted(Counter(cp3125_s20).items()))}")
    # Check 3-gram vs 5-gram dependence
    by_3gram = defaultdict(set)
    for a in range(5):
        for b in range(5):
            for c in range(5):
                for dd in range(5):
                    for e in range(5):
                        idx = a * 625 + b * 125 + c * 25 + dd * 5 + e
                        by_3gram[(b, c, dd)].add(cp3125_s20[idx])
    non_3gram = [(k, sorted(v)) for k, v in sorted(by_3gram.items()) if len(v) > 1]
    print(f"3-grams (b,c,d) where cpVal varies with outer (a,e): {len(non_3gram)} / 125")
    for k, v in non_3gram[:10]:
        print(f"  (b,c,d)={tuple(x+5 for x in k)}: vals={v}")
    # Check max cpVal by center c
    for c in range(5):
        mx = max(cp3125_s20[a*625+b*125+c*25+dd*5+e] for a in range(5) for b in range(5) for dd in range(5) for e in range(5))
        mn = min(cp3125_s20[a*625+b*125+c*25+dd*5+e] for a in range(5) for b in range(5) for dd in range(5) for e in range(5))
        print(f"  center deg {c+5}: cpVal in [{mn}, {mx}]")
    assert max(cp3125_s20) <= 12, f"Expected max cpVal <= 12, got {max(cp3125_s20)}"
    print(f"Tail bound check: 20*(6-d) + 12*d = 120 - 8*d: d=14 -> +8, d=15 -> 0 (eliminated by strict >0!), d=16 -> -8 < 0.")

    print("\n=== 5. Canonical Word Counts & Full Audit of 4ca57d306 CertD05..15 ===")
    active_set = set(active_ids)
    all_used_cids = Counter()
    shard_stats = {}
    for d in range(5, 16):
        cert_src = git_show(f"{BASE_4CA}/CertD{d:02d}.lean")
        cert_hex = extract_lean_string(cert_src, f"certHexD{d:02d}")
        parsed = parse_cert_shard(d, cert_hex)
        cert_links = [w for w, _ in parsed]
        if d <= 8:
            exp_ge0 = gen_canon_links(d)
            exp_gt0 = exp_ge0
        else:
            exp_ge0 = gen_cplus_words(d, 20, cp3125_s20, strict=False)
            exp_gt0 = gen_cplus_words(d, 20, cp3125_s20, strict=True)
        exact_match_ge0 = (cert_links == exp_ge0)
        ub0_closed = sum(1 for _, embs in parsed if len(embs) == 0)
        need_embs = sum(1 for _, embs in parsed if len(embs) > 0)
        total_embs = sum(len(embs) for _, embs in parsed)
        cids_d = Counter()
        forbidden_hits = []
        for w, embs in parsed:
            for cid, m, phi, sigma, shifts in embs:
                cids_d[cid] += 1
                all_used_cids[cid] += 1
                if cid not in active_set:
                    forbidden_hits.append((w, cid))
        assert len(forbidden_hits) == 0, f"FORBIDDEN CID USED at d={d}: {forbidden_hits[:5]}"
        shard_stats[d] = {
            "cert_words": len(parsed),
            "exp_ge0": len(exp_ge0),
            "exp_gt0": len(exp_gt0),
            "exact_match_ge0": exact_match_ge0,
            "ub0_closed": ub0_closed,
            "need_embs": need_embs,
            "total_embs": total_embs,
            "distinct_cids": len(cids_d),
            "forbidden_hits": len(forbidden_hits),
        }
        print(
            f"d={d:2d}: cert={len(parsed):5d}, exp(>=0)={len(exp_ge0):5d} (match={exact_match_ge0}), "
            f"exp(>0)={len(exp_gt0):5d} | ub0={ub0_closed:5d}, needEmbs={need_embs:5d}, "
            f"totalEmbs={total_embs:6d}, distinctCids={len(cids_d):3d}, forbidden={len(forbidden_hits)}"
        )

    print(f"\nTotal distinct active cfgIds actually used across CertD05..15: {len(all_used_cids)} / 586")
    unused_in_certs = sorted(active_set - set(all_used_cids.keys()))
    print(f"Active 586 configs unused in CertD05..15: {len(unused_in_certs)} -> {unused_in_certs[:20]}{'...' if len(unused_in_certs) > 20 else ''}")
    # Also check d=15 words specifically
    cert15_src = git_show(f"{BASE_4CA}/CertD15.lean")
    parsed15 = parse_cert_shard(15, extract_lean_string(cert15_src, "certHexD15"))
    print(f"CertD15 sample words ({len(parsed15)} total): {[w for w, _ in parsed15[:5]]}, embs={[len(e) for _, e in parsed15[:5]]}")

    # Save structured summary for downstream scripts
    summary = {
        "active_ids": active_ids,
        "dropped_ids": dropped_ids,
        "weight_hist_2520": {str(k): v for k, v in sorted(w_hist_2520.items())},
        "weight_hist_20": {str(k): v for k, v in sorted(w_hist_20.items())},
        "mirror_closed": mirror_closed,
        "perm_ok": perm_ok,
        "achiral_indices": achiral,
        "r2_rule_count": len(r2_rules),
        "r2_rule_indices": [x[0] for x in r2_rules],
        "cp3125_s20_min": min(cp3125_s20),
        "cp3125_s20_max": max(cp3125_s20),
        "cp3125_mismatches": mismatches_cp,
        "non_3gram_count": len(non_3gram),
        "shard_stats": shard_stats,
        "total_distinct_cids_used": len(all_used_cids),
        "unused_active_cids": unused_in_certs,
    }
    (OUT_DIR / "audit_586_summary.json").write_text(json.dumps(summary, indent=2))
    print(f"\nSaved structured summary to {OUT_DIR / 'audit_586_summary.json'}")


if __name__ == "__main__":
    main()
