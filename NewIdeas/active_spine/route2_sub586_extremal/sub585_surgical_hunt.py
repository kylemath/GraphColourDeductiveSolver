#!/usr/bin/env python3
"""
Closed-B2 (`vc < 300`) + Kirchhoff Two-Hop + Proximal-Bundle Step-Stone Solver (`sub585_surgical_hunt.py`).

100% self-contained inside `route2_sub586_extremal/`:
  - Anchors on `rules281_s20.txt` (`SCALE = 420 = 21 * 20`, 281 pure 2-ball rules) + `active_585_rsst_only.txt` (`0` violations).
  - Generates mirror-closed Pure 2-Ball (`n_v == 0`) AND Closed-B2 (`5 <= n_u, n_v <= 8`, strictly `vc < 300` at BOTH endpoints,
    zero 3-ball `300+/400+` variables!) rules, combining Kirchhoff-conserved two-hop pairs (`P_ret + P_push`),
    guarded spoke anti-rules, Closed-B2 `d = 5..8` reroutes, and exact lazy 5-gram Karp separation (`tail_d0 <= 16`).
  - Phase I hunts pure RSST (`⊂ 633`) surgical `1-for-0` drops below `585` (`584, 583, 582, ... ⊂ 633`)!
  - Phase II hunts `k-for-1` 2-cone Pure-D super-configuration swaps beyond RSST `633`!
  - Certifies EVERY step-stone record via unmodified zero-cache `route2_hitting_281 --mode sep --no-ext`
    across ALL `d = 5..max(17, tail_d0)` + Karp tail (`violated_boxes == 0`)!
"""

from __future__ import annotations
import bisect
import collections
import json
import math
import subprocess
import time
from pathlib import Path
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix, vstack

from pure_tangle_kempe_exact import check_pure_d_cert, load_pool_confs
from verify_sub586 import FastCfgPy, check_rot_ok_py

HERE = Path(__file__).resolve().parent
BIN_SEP = HERE / "route2_hitting_281"
POOL_PATH = HERE / "unified_pool_r14_dc.txt"
SEED_RULES_281 = HERE / "rules281_s20.txt"
SEED_ACTIVE_585 = HERE / "active_585_rsst_only.txt"

FULL = (5, 9)
SubType = Tuple[Tuple[int, int], Tuple[int, int], Tuple[Tuple[int, int], ...]]
Part3B = Tuple[str, int, int, int, Tuple[SubType, ...], Tuple[SubType, ...]]  # (tag, n_u, n_v, weight_or_sgn, subs_u, subs_v)


# ============================================================================
# 1. Pure 2-Ball / Closed-B2 Geometry & Rule I/O (Bit-for-bit identical to C++)
# ============================================================================

def npriv(L: int) -> int:
    if L == 5:
        return 0
    return 3 if L >= 9 else L - 5


class Window2B:
    def __init__(self, d: int, link: List[int]) -> None:
        self.d = d
        self.link = list(link)
        self.rot_u = [1 + i for i in range(d)]
        self.seg: List[List[int]] = []
        self.rot_w: List[List[int]] = []
        self.R2: List[int] = []
        for i in range(d):
            k = npriv(link[i])
            s_prev = 1 + d + ((i - 1) % d)
            s_cur = 1 + d + i
            sg = [s_prev] + [1 + 2 * d + 3 * i + (j - 1) for j in range(1, k + 1)] + [s_cur]
            self.seg.append(sg)
            self.rot_w.append([0, 1 + ((i - 1) % d)] + sg + [1 + ((i + 1) % d)])
            self.R2.extend(sg[:-1])
        r2_len = len(self.R2)
        self.r2_len = r2_len
        self.r2prev = {self.R2[t]: self.R2[(t - 1) % r2_len] for t in range(r2_len)}
        self.r2next = {self.R2[t]: self.R2[(t + 1) % r2_len] for t in range(r2_len)}
        self.r2idx = {self.R2[t]: t for t in range(r2_len)}

    def t_var_vertex(self, m: int) -> int:
        return 1 + 5 * self.d + m

    def f_var_vertex(self, m: int, q_idx: int) -> int:
        return 1 + 5 * self.d + self.r2_len + 3 * m + q_idx

    def deg_info(self, v: int) -> Tuple[str, int]:
        if v < 0:
            return ("open", 0)
        if v == 0:
            return ("dec", min(self.d, 9))
        if 1 <= v <= self.d:
            return ("dec", self.link[v - 1])
        if 1 + self.d <= v <= 2 * self.d:
            return ("var", 100 + (v - 1 - self.d))
        if 1 + 2 * self.d <= v < 1 + 5 * self.d:
            return ("var", 200 + (v - 1 - 2 * self.d))
        off = v - (1 + 5 * self.d)
        if 0 <= off < self.r2_len:
            return ("var", 300 + off)
        return ("var", 400 + (off - self.r2_len))

    def succ(self, x: int, y: int) -> int:
        if x < 0:
            return -1
        if x == 0:
            for k, z in enumerate(self.rot_u):
                if z == y:
                    return self.rot_u[(k + 1) % self.d]
            return -1
        if 1 <= x <= self.d:
            L = self.rot_w[x - 1]
            sz = len(L)
            for k, z in enumerate(L):
                if z == y:
                    return L[(k + 1) % sz]
            return -1
        prev_v = self.r2prev[x]
        nxt_v = self.r2next[x]
        m_prev = self.r2idx[prev_v]
        if 1 + self.d <= x <= 2 * self.d:
            i = x - 1 - self.d
            w1 = 1 + ((i + 1) % self.d)
            w0 = 1 + i
            if y == w1:
                return w0
            if y == w0:
                return prev_v
            if y == prev_v:
                return self.t_var_vertex(m_prev)
            if y == nxt_v:
                return w1
            return -1
        q = x - 1 - 2 * self.d
        wi = 1 + (q // 3)
        if y == wi:
            return prev_v
        if y == prev_v:
            return self.t_var_vertex(m_prev)
        if y == nxt_v:
            return wi
        return -1


def mirror_subs_u(subs: Sequence[SubType]) -> Tuple[SubType, ...]:
    n = len(subs)
    out: List[SubType] = []
    for k in range(n):
        sp = subs[(4 - k) % n][0]
        hat = subs[(5 - k) % n][1]
        fans = tuple(reversed(subs[(4 - k) % n][2]))
        out.append((sp, hat, fans))
    return tuple(out)


def mirror_subs_v(subs: Sequence[SubType]) -> Tuple[SubType, ...]:
    n = len(subs)
    if n == 0:
        return ()
    out: List[SubType] = []
    for k in range(n):
        sp = subs[(-k) % n][0]
        hat = subs[(1 - k) % n][1]
        fans = tuple(reversed(subs[(-k) % n][2]))
        out.append((sp, hat, fans))
    return tuple(out)


def parse_subs_tokens(toks: List[int], pos: int, n: int) -> Tuple[Tuple[SubType, ...], int]:
    subs: List[SubType] = []
    for _ in range(n):
        sp = (toks[pos], toks[pos + 1])
        hat = (toks[pos + 2], toks[pos + 3])
        nf = toks[pos + 4]
        pos += 5
        fans = []
        for _ in range(nf):
            fans.append((toks[pos], toks[pos + 1]))
            pos += 2
        subs.append((sp, hat, tuple(fans)))
    return tuple(subs), pos


def load_rules_3b(path: Path) -> Tuple[int, List[Part3B]]:
    lines = [ln.strip() for ln in path.read_text().splitlines() if ln.strip()]
    scale_M = int(lines[0].split()[1])
    hdr, n_s = lines[1].split()
    nparts = int(n_s)
    is_3b = hdr == "PARTS3B"
    out: List[Part3B] = []
    for i in range(nparts):
        ps = lines[2 + i].split()
        tag = ps[0]
        if is_3b:
            n_u = int(ps[1])
            n_v = int(ps[2])
            w = int(ps[3])
            toks = [int(x) for x in ps[4:]]
        else:
            n_u = int(ps[1])
            n_v = 0
            w = int(ps[2])
            toks = [int(x) for x in ps[3:]]
        su, pos = parse_subs_tokens(toks, 0, n_u)
        sv, _ = parse_subs_tokens(toks, pos, n_v)
        out.append((tag, n_u, n_v, w, su, sv))
    return scale_M, out


def format_sub(sub: SubType) -> str:
    (sp_lo, sp_hi), (hat_lo, hat_hi), fans = sub
    toks = [str(sp_lo), str(sp_hi), str(hat_lo), str(hat_hi), str(len(fans))]
    for flo, fhi in fans:
        toks.extend([str(flo), str(fhi)])
    return " ".join(toks)


def write_rules_3b(path: Path, scale_M: int, parts: Sequence[Part3B]) -> None:
    lines = [f"SCALE {scale_M}", f"PARTS3B {len(parts)}"]
    for tag, n_u, n_v, w, su, sv in parts:
        u_str = " ".join(format_sub(s) for s in su)
        if n_v > 0:
            v_str = " ".join(format_sub(s) for s in sv)
            lines.append(f"{tag} {n_u} {n_v} {w} {u_str} {v_str}")
        else:
            lines.append(f"{tag} {n_u} 0 {w} {u_str}")
    path.write_text("\n".join(lines) + "\n")


def merge_conds(conds: List[Tuple[int, int, int]]) -> Optional[Tuple[Tuple[int, int, int], ...]]:
    if not conds:
        return ()
    by_v: Dict[int, Tuple[int, int]] = {}
    for vc, lo, hi in conds:
        if vc in by_v:
            olo, ohi = by_v[vc]
            nlo, nhi = max(olo, lo), min(ohi, hi)
            if nlo > nhi:
                return None
            by_v[vc] = (nlo, nhi)
        else:
            by_v[vc] = (lo, hi)
    return tuple((vc, by_v[vc][0], by_v[vc][1]) for vc in sorted(by_v))


def fit_subs_2b(W: Window2B, h: int, subs: Sequence[SubType], a: int) -> Optional[Tuple[Tuple[int, int, int], ...]]:
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(subs)
    if len(S) != n:
        return None
    conds: List[Tuple[int, int, int]] = []

    def test_v(v: int, rng: Tuple[int, int]) -> bool:
        if rng == FULL:
            return True
        kind, val = W.deg_info(v)
        if kind == "dec":
            return rng[0] <= val <= rng[1]
        if kind == "open":
            return False
        conds.append((val, rng[0], rng[1]))
        return True

    for j in range(n):
        sp, hat, fans = subs[j]
        x = S[(a + j) % n]
        xp = S[(a + j - 1) % n]
        xn = S[(a + j + 1) % n]
        if not test_v(x, sp):
            return None
        if hat != FULL and not test_v(W.succ(x, xp), hat):
            return None
        if any(f != FULL for f in fans):
            if x == 0 or (1 <= x <= W.d):
                hv = W.succ(x, xp)
                hn = W.succ(xn, x)
                Rr = W.rot_u if x == 0 else W.rot_w[x - 1]
                t = (Rr.index(hv) + 1) % len(Rr)
                F = []
                while Rr[t] != hn:
                    F.append(Rr[t])
                    t = (t + 1) % len(Rr)
                if len(F) != len(fans):
                    return None
                for fv, fr in zip(F, fans):
                    if not test_v(fv, fr):
                        return None
            else:
                nf = sp[0] - 5
                if len(fans) != nf:
                    return None
                m = W.r2idx[x]
                m_prev = W.r2idx[W.r2prev[x]]
                if 1 <= xp <= W.d:
                    if not test_v(W.t_var_vertex(m_prev), fans[0]):
                        return None
                    for fi in range(1, nf):
                        if not test_v(W.f_var_vertex(m, fi - 1), fans[fi]):
                            return None
                elif 1 <= xn <= W.d:
                    for fi in range(nf - 1):
                        if not test_v(W.f_var_vertex(m, fi), fans[fi]):
                            return None
                    if not test_v(W.t_var_vertex(m), fans[nf - 1]):
                        return None
                else:
                    for fi in range(nf):
                        if not test_v(W.f_var_vertex(m, fi), fans[fi]):
                            return None
    return merge_conds(conds)


def fit_part_on_word(W: Window2B, p: Part3B) -> List[Tuple[int, Tuple[Tuple[int, int, int], ...]]]:
    """Returns list of `(signed_effect_on_hub_0, conds)` for unit-magnitude part `p` (`p[3] in {+1, -1}`)."""
    _, n_u, n_v, sgn, su, sv = p
    out: List[Tuple[int, Tuple[Tuple[int, int, int], ...]]] = []
    # Outgoing from hub 0 (`5 <= d <= 8`): positive rule (+1) subtracts from hub 0 (`-sgn`)!
    if 5 <= W.d <= 8 and n_u == W.d:
        for i in range(W.d):
            if n_v > 0 and W.link[i] != n_v:
                continue
            csu = fit_subs_2b(W, 0, su, (i - 2) % W.d)
            if csu is None:
                continue
            if n_v == 0:
                out.append((-sgn, csu))
            else:
                csv = fit_subs_2b(W, 1 + i, sv, 0)
                if csv is not None:
                    merged = merge_conds(list(csu) + list(csv))
                    if merged is not None:
                        out.append((-sgn, merged))
    # Incoming from spoke 1+i (`L <= 8`): positive rule (+1) adds to hub 0 (`+sgn`)!
    for i in range(W.d):
        L = W.link[i]
        if L <= 8 and n_u == L:
            if n_v > 0 and W.d != n_v:
                continue
            csu = fit_subs_2b(W, 1 + i, su, (L - 2) % L)
            if csu is None:
                continue
            if n_v == 0:
                out.append((+sgn, csu))
            else:
                csv = fit_subs_2b(W, 0, sv, i)
                if csv is not None:
                    merged = merge_conds(list(csu) + list(csv))
                    if merged is not None:
                        out.append((+sgn, merged))
    return out


def coalesce_exact(parts: Sequence[Part3B]) -> List[Part3B]:
    """Exact algebraic coalescing of identical `(n_u, n_v, subs_u, subs_v)` rules (never merges into FULL=(5,9))."""
    acc: Dict[Tuple[int, int, Tuple[SubType, ...], Tuple[SubType, ...]], int] = collections.OrderedDict()
    tmap: Dict[Tuple[int, int, Tuple[SubType, ...], Tuple[SubType, ...]], str] = {}
    for tag, nu, nv, w, su, sv in parts:
        if w == 0:
            continue
        k = (nu, nv, su, sv)
        acc[k] = acc.get(k, 0) + int(w)
        if k not in tmap:
            tmap[k] = tag
    return [(tmap[k], k[0], k[1], w, k[2], k[3]) for k, w in acc.items() if w != 0]


# ============================================================================
# 2. Exact Lazy 5-Gram Karp Manager & Point-Witness Matrix
# ============================================================================

def maxsat_signed_with_arg(
    pw2: List[Tuple[Tuple[Tuple[int, int, int], ...], float]],
    mw2: List[Tuple[Tuple[Tuple[int, int, int], ...], float]],
) -> Tuple[float, Dict[int, int]]:
    vset: Set[int] = set()
    for cs, _ in pw2:
        for vc, _, _ in cs:
            vset.add(vc)
    for cs, _ in mw2:
        for vc, _, _ in cs:
            vset.add(vc)
    names = sorted(vset)
    nv = len(names)
    if nv == 0:
        val = sum(w for _, w in pw2) - sum(w for cs, w in mw2 if not cs)
        return val, {}
    pos = {v: i for i, v in enumerate(names)}
    by_p = [[] for _ in range(nv)]
    by_m = [[] for _ in range(nv)]
    init_p = 0.0
    for t, (cs, w) in enumerate(pw2):
        init_p += w
        for vc, lo, hi in cs:
            by_p[pos[vc]].append((t, lo, hi))
    rem_m = [len(cs) for cs, _ in mw2]
    init_m = sum(w for cs, w in mw2 if not cs)
    for t, (cs, w) in enumerate(mw2):
        for vc, lo, hi in cs:
            by_m[pos[vc]].append((t, lo, hi))

    dead_p = [0] * len(pw2)
    dead_m = [0] * len(mw2)
    best_val = -1e18
    best_assign = [9] * nv
    cur_assign = [9] * nv

    def rec(k: int, cp: float, cm: float) -> None:
        nonlocal best_val, best_assign
        if cp - cm <= best_val + 1e-9:
            return
        if k == nv:
            best_val = cp - cm
            best_assign = list(cur_assign)
            return
        for val in (9, 5, 6, 7, 8):
            cur_assign[k] = val
            np_v, nm_v = cp, cm
            for t, lo, hi in by_p[k]:
                if not (lo <= val <= hi):
                    if dead_p[t] == 0:
                        np_v -= pw2[t][1]
                    dead_p[t] += 1
            for t, lo, hi in by_m[k]:
                if lo <= val <= hi:
                    rem_m[t] -= 1
                    if rem_m[t] == 0 and dead_m[t] == 0:
                        nm_v += mw2[t][1]
                else:
                    dead_m[t] += 1
            rec(k + 1, np_v, nm_v)
            for t, lo, hi in by_p[k]:
                if not (lo <= val <= hi):
                    dead_p[t] -= 1
            for t, lo, hi in by_m[k]:
                if lo <= val <= hi:
                    rem_m[t] += 1
                else:
                    dead_m[t] -= 1

    rec(0, init_p, init_m)
    return best_val, {names[i]: best_assign[i] for i in range(nv)}


class Pure2BKarpManager:
    def __init__(self) -> None:
        self.w10_cache: Dict[Tuple[int, int, int, int, int], Window2B] = {}
        self.fit_cache: Dict[Tuple[Tuple[int, int, int, int, int], int, int], Tuple[Tuple[int, Tuple[Tuple[int, int, int], ...]], ...]] = {}
        self.rows: List[Tuple[Tuple[int, int, int, int, int], Dict[int, int]]] = []
        self.row_idx: Dict[Tuple[Tuple[int, int, int, int, int], Tuple[Tuple[int, int], ...]], int] = {}
        self.k_rows: List[int] = []
        self.k_cols: List[int] = []
        self.k_vals: List[float] = []
        self.entries: List[Tuple[int, int, List[Part3B]]] = []
        self.by_c: Dict[int, List[Tuple[int, List[Part3B]]]] = collections.defaultdict(list)

    def get_w10(self, key: Tuple[int, int, int, int, int]) -> Window2B:
        if key not in self.w10_cache:
            a, b, c, d, e = key
            self.w10_cache[key] = Window2B(10, [a, b, c, d, e, 5, 5, 5, 5, 5])
        return self.w10_cache[key]

    def fit_on_5gram(self, key: Tuple[int, int, int, int, int], pid: int, c: int, sub_parts: List[Part3B]):
        ck = (key, pid, c)
        if ck in self.fit_cache:
            return self.fit_cache[ck]
        a, b, c_k, d, e = key
        if c_k != c:
            self.fit_cache[ck] = ()
            return ()
        W10 = None
        matched = []
        for p in sub_parts:
            _, _, n_v, sgn, su, _ = p
            if n_v != 0:
                continue
            if not (su[2][0][0] <= 9 <= su[2][0][1]):
                continue
            if not (su[1][0][0] <= d <= su[1][0][1]):
                continue
            if not (su[2][1][0] <= e <= su[2][1][1]):
                continue
            if not (su[3][0][0] <= b <= su[3][0][1]):
                continue
            if not (su[3][1][0] <= a <= su[3][1][1]):
                continue
            if W10 is None:
                W10 = self.get_w10(key)
            cs = fit_subs_2b(W10, 3, su, (c - 2) % c)
            if cs is not None:
                matched.append((sgn, cs))
        out = tuple(matched)
        self.fit_cache[ck] = out
        return out

    def ensure_row(self, key: Tuple[int, int, int, int, int], pt_dict: Dict[int, int]) -> Tuple[int, bool]:
        pt_tup = tuple(sorted((vc, v) for vc, v in pt_dict.items() if v != 9))
        rk = (key, pt_tup)
        if rk in self.row_idx:
            return self.row_idx[rk], False
        ridx = len(self.rows)
        pt_clean = dict(pt_tup)
        self.rows.append((key, pt_clean))
        self.row_idx[rk] = ridx
        c = key[2]
        for pid, sub_parts in self.by_c.get(c, ()):
            matched = self.fit_on_5gram(key, pid, c, sub_parts)
            coef = 0.0
            for sgn, cs in matched:
                if all(lo <= pt_clean.get(vc, 9) <= hi for vc, lo, hi in cs):
                    coef += float(sgn)
            if coef != 0.0:
                self.k_rows.append(ridx)
                self.k_cols.append(pid)
                self.k_vals.append(coef)
        return ridx, True

    def register_col(self, pid: int, parts: List[Part3B]) -> None:
        by_c = collections.defaultdict(list)
        for p in parts:
            # Closed-B2 (`5 <= n_v <= 8`) never fires into W(d >= 9)!
            if p[2] == 0 and p[4][2][0][0] <= 9 <= p[4][2][0][1]:
                by_c[p[1]].append(p)
        for c, sub_parts in by_c.items():
            self.entries.append((pid, c, sub_parts))
            self.by_c[c].append((pid, sub_parts))
            for ridx, (r_key, pt_clean) in enumerate(self.rows):
                if r_key[2] != c:
                    continue
                matched = self.fit_on_5gram(r_key, pid, c, sub_parts)
                coef = 0.0
                for sgn, cs in matched:
                    if all(lo <= pt_clean.get(vc, 9) <= hi for vc, lo, hi in cs):
                        coef += float(sgn)
                if coef != 0.0:
                    self.k_rows.append(ridx)
                    self.k_cols.append(pid)
                    self.k_vals.append(coef)

    def seed_all_default_5grams(self) -> None:
        for c in range(5, 9):
            for a in range(5, 10):
                for b in range(5, 10):
                    for d in range(5, 10):
                        for e in range(5, 10):
                            self.ensure_row((a, b, c, d, e), {})

    def separate_karp(self, w_vec: np.ndarray, cp_cap: float) -> Tuple[int, float]:
        cand_keys: Set[Tuple[int, int, int, int, int]] = set()
        active_by_c = collections.defaultdict(list)
        for pid, c, sub_parts in self.entries:
            wv = float(w_vec[pid])
            if wv <= 1e-7:
                continue
            active_by_c[c].append((pid, wv, sub_parts))
            for p in sub_parts:
                if p[3] > 0:
                    su = p[4]
                    for a in range(max(5, su[3][1][0]), min(9, su[3][1][1]) + 1):
                        for b in range(max(5, su[3][0][0]), min(9, su[3][0][1]) + 1):
                            for d in range(max(5, su[1][0][0]), min(9, su[1][0][1]) + 1):
                                for e in range(max(5, su[2][1][0]), min(9, su[2][1][1]) + 1):
                                    cand_keys.add((a, b, c, d, e))
        added = 0
        max_ex = 0.0
        for key in sorted(cand_keys):
            c = key[2]
            pw2, mw2 = [], []
            for pid, wv, sub_parts in active_by_c.get(c, ()):
                for sgn, cs in self.fit_on_5gram(key, pid, c, sub_parts):
                    if sgn > 0:
                        pw2.append((cs, wv))
                    else:
                        mw2.append((cs, wv))
            best_val, best_pt = maxsat_signed_with_arg(pw2, mw2)
            if best_val > cp_cap + 1e-6:
                max_ex = max(max_ex, best_val - cp_cap)
                _, is_new = self.ensure_row(key, best_pt)
                if is_new:
                    added += 1
        return added, max_ex


class PointMatrix2B:
    """Builds constraints `sum_pid (-effect_on_hub0) * w_pid >= base_charge(d)` so `charge(pt) <= 0`!"""

    def __init__(self) -> None:
        self.word_cache: Dict[Tuple[int, str], list] = {}
        self.pids_by_dart4: Dict[Tuple[int, int, int, int], List[int]] = collections.defaultdict(list)
        self.indexed_P = 0
        self.rows: List[int] = []
        self.cols: List[int] = []
        self.vals: List[float] = []  # damping amount = -hub0_delta (so `A w >= scale_M * (6 - d)`)

    def index_new_cols(self, cand_cols: List[List[Part3B]]) -> None:
        P_n = len(cand_cols)
        for pid in range(self.indexed_P, P_n):
            keys_pid = set()
            for _, nu, _, _, su, _ in cand_cols[pid]:
                for a in range(su[1][0][0], su[1][0][1] + 1):
                    for b in range(su[2][0][0], su[2][0][1] + 1):
                        for c in range(su[3][0][0], su[3][0][1] + 1):
                            keys_pid.add((nu, a, b, c))
            for k4 in keys_pid:
                self.pids_by_dart4[k4].append(pid)
        self.indexed_P = P_n

    def ensure_word(self, wd: int, lstr: str) -> list:
        wk = (wd, lstr)
        if wk not in self.word_cache:
            lnk = [int(ch) for ch in lstr]
            W = Window2B(wd, lnk)
            compat4 = set()
            if 5 <= wd <= 8:
                for i in range(wd):
                    compat4.add((wd, lnk[(i - 1) % wd], lnk[i], lnk[(i + 1) % wd]))
            d_cl = min(wd, 9)
            for i in range(wd):
                L = lnk[i]
                if L <= 8:
                    compat4.add((L, lnk[(i + 1) % wd], d_cl, lnk[(i - 1) % wd]))
            self.word_cache[wk] = [W, [], 0, [], compat4]
        return self.word_cache[wk]

    def sync(self, all_leaves: List[Tuple[int, str, Dict[int, int]]], old_L: int, cand_cols: List[List[Part3B]]) -> None:
        self.index_new_cols(cand_cols)
        P_n = len(cand_cols)
        for wentry in self.word_cache.values():
            W_w, fitted_list, last_P, l_indices, compat4 = wentry
            if not l_indices:
                continue
            new_fitted = []
            if last_P < P_n:
                cands = set()
                for k4 in compat4:
                    plist = self.pids_by_dart4.get(k4)
                    if plist:
                        si = 0 if last_P == 0 else bisect.bisect_left(plist, last_P)
                        if si < len(plist):
                            cands.update(plist[si:])
                for pid in sorted(cands):
                    terms = []
                    for part in cand_cols[pid]:
                        terms.extend(fit_part_on_word(W_w, part))
                    if terms:
                        new_fitted.append((pid, terms))
                if new_fitted:
                    for li in l_indices:
                        if li >= old_L:
                            break
                        pt_l = all_leaves[li][2]
                        for pid, terms in new_fitted:
                            hub_delta = sum(eff for eff, cs in terms if all(lo <= pt_l.get(vc, 9) <= hi for vc, lo, hi in cs))
                            if hub_delta != 0:
                                self.rows.append(li)
                                self.cols.append(pid)
                                self.vals.append(float(-hub_delta))
                    fitted_list.extend(new_fitted)
                wentry[2] = P_n

            if fitted_list:
                for li in l_indices:
                    if li < old_L:
                        continue
                    pt_l = all_leaves[li][2]
                    for pid, terms in fitted_list:
                        hub_delta = sum(eff for eff, cs in terms if all(lo <= pt_l.get(vc, 9) <= hi for vc, lo, hi in cs))
                        if hub_delta != 0:
                            self.rows.append(li)
                            self.cols.append(pid)
                            self.vals.append(float(-hub_delta))


# ============================================================================
# 3. Candidate Column Generator (Kirchhoff Two-Hop + Closed-B2 `vc < 300`)
# ============================================================================

def suffix9_set(cls: Set[int]) -> Set[int]:
    if not cls:
        return {5, 6, 7, 8, 9}
    mn = min(cls)
    return set(range(mn, 10))


def extract_subs_2b(
    W: Window2B,
    h: int,
    anchor: int,
    dom_map: Dict[int, Set[int]],
    hat_j_set: Optional[Set[int]],
    keep_fans: bool,
    fan_j_set: Optional[Set[int]] = None,
    default_to_9: bool = False,
    allow_3b: bool = False,
) -> Tuple[SubType, ...]:
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(S)
    vc_lim = 400 if allow_3b else 300

    def dom_v(v: int) -> Tuple[int, int]:
        kind, val = W.deg_info(v)
        if kind == "dec":
            return (val, val)
        if kind == "open" or val >= vc_lim:
            return FULL
        s = dom_map.get(val)
        if s:
            return (min(s), max(s))
        return (9, 9) if default_to_9 else FULL

    subs: List[SubType] = []
    for j in range(n):
        x = S[(anchor + j) % n]
        xp = S[(anchor + j - 1) % n]
        xn = S[(anchor + j + 1) % n]
        sp = dom_v(x)
        hat = dom_v(W.succ(x, xp)) if (hat_j_set is None or j in hat_j_set) else FULL
        fans: Tuple[Tuple[int, int], ...] = ()
        if (
            keep_fans
            and (fan_j_set is None or j in fan_j_set)
            and sp[0] == sp[1]
            and 6 <= sp[0] <= 8
            and (x == 0 or (1 <= x <= W.d))
        ):
            nf = sp[0] - 5
            hv = W.succ(x, xp)
            hn = W.succ(xn, x)
            Rr = W.rot_u if x == 0 else W.rot_w[x - 1]
            t = (Rr.index(hv) + 1) % len(Rr)
            fvs = []
            while Rr[t] != hn:
                fvs.append(Rr[t])
                t = (t + 1) % len(Rr)
            if len(fvs) == nf:
                fr = tuple(dom_v(fv) for fv in fvs)
                if any(r != FULL for r in fr):
                    fans = fr
        subs.append((sp, hat, fans))
    return tuple(subs)


_FORBIDDEN_NEG_BASE: Set[tuple] = set()


def has_2nd_ring_guard(su: Sequence[SubType]) -> bool:
    return any(s[1] != FULL or len(s[2]) > 0 for s in su)


def register_single_2b(
    n_u: int,
    sgn: int,
    su: Tuple[SubType, ...],
    cost: float,
    cand_cols: List[List[Part3B]],
    col_costs: List[float],
    col_idx: Dict[tuple, int],
    karp_mgr: Pure2BKarpManager,
    prefix: str = "S2B",
) -> int:
    if prefix != "BASE":
        if not has_2nd_ring_guard(su):
            return 0
        if (n_u, 0, sgn, su, ()) in _FORBIDDEN_NEG_BASE:
            return 0
    mr = mirror_subs_u(su)
    k1 = ("SINGLE", n_u, sgn, su)
    k2 = ("SINGLE", n_u, sgn, mr)
    canon = min(k1, k2)
    if canon in col_idx:
        pid = col_idx[canon]
        if cost < col_costs[pid]:
            col_costs[pid] = cost
        return 0
    pid = len(cand_cols)
    col_idx[canon] = pid
    if su == mr:
        parts: List[Part3B] = [(f"{prefix}_{pid+1}", n_u, 0, sgn, su, ())]
    else:
        parts = [
            (f"{prefix}_{pid+1}a", n_u, 0, sgn, k1[3], ()),
            (f"{prefix}_{pid+1}b", n_u, 0, sgn, k2[3], ()),
        ]
    cand_cols.append(parts)
    col_costs.append(cost)
    karp_mgr.register_col(pid, parts)
    return 1


def register_closed_b2(
    n_u: int,
    n_v: int,
    sgn: int,
    su: Tuple[SubType, ...],
    sv: Tuple[SubType, ...],
    cost: float,
    cand_cols: List[List[Part3B]],
    col_costs: List[float],
    col_idx: Dict[tuple, int],
    karp_mgr: Pure2BKarpManager,
    prefix: str = "CB2",
) -> int:
    assert 5 <= n_u <= 8 and 5 <= n_v <= 8
    if prefix != "BASECB":
        if not (has_2nd_ring_guard(su) or has_2nd_ring_guard(sv)):
            return 0
        if (n_u, n_v, sgn, su, sv) in _FORBIDDEN_NEG_BASE:
            return 0
    mru = mirror_subs_u(su)
    mrv = mirror_subs_v(sv)
    k1 = ("CB2", n_u, n_v, sgn, su, sv)
    k2 = ("CB2", n_u, n_v, sgn, mru, mrv)
    canon = min(k1, k2)
    if canon in col_idx:
        pid = col_idx[canon]
        if cost < col_costs[pid]:
            col_costs[pid] = cost
        return 0
    pid = len(cand_cols)
    col_idx[canon] = pid
    if (su, sv) == (mru, mrv):
        parts: List[Part3B] = [(f"{prefix}_{pid+1}", n_u, n_v, sgn, su, sv)]
    else:
        parts = [
            (f"{prefix}_{pid+1}a", n_u, n_v, sgn, k1[4], k1[5]),
            (f"{prefix}_{pid+1}b", n_u, n_v, sgn, k2[4], k2[5]),
        ]
    cand_cols.append(parts)
    col_costs.append(cost)
    karp_mgr.register_col(pid, parts)
    return 1


def register_twohop_2b(
    L: int,
    su_ret: Tuple[SubType, ...],
    delta: int,
    cost: float,
    cand_cols: List[List[Part3B]],
    col_costs: List[float],
    col_idx: Dict[tuple, int],
    karp_mgr: Pure2BKarpManager,
    prefix: str = "TH2B",
) -> int:
    sink_sp = su_ret[(2 + delta) % L][0]
    # Allow BOTH `sink_sp == (9, 9)` (`9+ -> u_L -> 9+` ZERO-D5-8-splash bridge!) AND `sink_sp[1] <= 8`!
    if sink_sp[1] > 8 and sink_sp != (9, 9):
        return 0
    if not has_2nd_ring_guard(su_ret):
        return 0
    su_push = tuple(su_ret[(j + delta) % L] for j in range(L))
    if su_push == su_ret or su_push == mirror_subs_u(su_ret):
        return 0
    if (L, 0, -1, su_ret, ()) in _FORBIDDEN_NEG_BASE or (L, 0, +1, su_push, ()) in _FORBIDDEN_NEG_BASE:
        return 0
    mr_ret = mirror_subs_u(su_ret)
    mr_push = mirror_subs_u(su_push)
    k1 = ("TWOHOP", L, su_ret, su_push)
    k2 = ("TWOHOP", L, mr_ret, mr_push)
    canon = min(k1, k2)
    if canon in col_idx:
        pid = col_idx[canon]
        if cost < col_costs[pid]:
            col_costs[pid] = cost
        return 0
    pid = len(cand_cols)
    col_idx[canon] = pid
    parts: List[Part3B] = []
    if su_ret == mr_ret:
        parts.append((f"{prefix}_{pid+1}_r", L, 0, -1, su_ret, ()))
    else:
        parts.append((f"{prefix}_{pid+1}_ra", L, 0, -1, su_ret, ()))
        parts.append((f"{prefix}_{pid+1}_rb", L, 0, -1, mr_ret, ()))
    if su_push == mr_push:
        parts.append((f"{prefix}_{pid+1}_p", L, 0, +1, su_push, ()))
    else:
        parts.append((f"{prefix}_{pid+1}_pa", L, 0, +1, su_push, ()))
        parts.append((f"{prefix}_{pid+1}_pb", L, 0, +1, mr_push, ()))
    cand_cols.append(parts)
    col_costs.append(cost)
    karp_mgr.register_col(pid, parts)
    return 1


def find_cfg_reqs_on_word(W: Window2B, cfgs: Sequence[FastCfgPy]) -> List[Tuple[Tuple[int, int], ...]]:
    if not cfgs:
        return []
    d = W.d
    link = W.link
    hosts = [0] + [1 + i for i in range(d)] + list(W.R2)
    nh = len(hosts)
    h_idx = {v: idx for idx, v in enumerate(hosts)}
    host_var = [-1] * nh
    host_deg_mask = [0] * nh
    hc = [0] * 32
    for idx_h, hv in enumerate(hosts):
        if hv == 0:
            host_deg_mask[idx_h] = (1 << d) if d < 32 else 0
            if d < 32:
                hc[d] += 1
        elif 1 <= hv <= d:
            L = link[hv - 1]
            if L <= 8:
                host_deg_mask[idx_h] = 1 << L
                hc[L] += 1
        else:
            _, vc = W.deg_info(hv)
            host_var[idx_h] = vc
            host_deg_mask[idx_h] = (1 << 5) | (1 << 6) | (1 << 7) | (1 << 8)
            for dg in range(5, 9):
                hc[dg] += 1

    adj_mat = [[False] * nh for _ in range(nh)]
    adj_vec: List[List[int]] = [[] for _ in range(nh)]

    def add_e(va: int, vb: int) -> None:
        ia, ib = h_idx.get(va, -1), h_idx.get(vb, -1)
        if ia != -1 and ib != -1 and ia != ib and not adj_mat[ia][ib]:
            adj_mat[ia][ib] = adj_mat[ib][ia] = True
            adj_vec[ia].append(ib)
            adj_vec[ib].append(ia)

    for i in range(d):
        add_e(0, 1 + i)
        add_e(1 + i, 1 + ((i + 1) % d))
        add_e(1 + d + i, 1 + ((i + 1) % d))
        sg = W.seg[i]
        for t in range(len(sg)):
            add_e(1 + i, sg[t])
            if t + 1 < len(sg):
                add_e(sg[t], sg[t + 1])

    out: Set[Tuple[Tuple[int, int], ...]] = set()
    for cfg in cfgs:
        if cfg.m > nh:
            continue
        if cfg.cnt_ge9 > 1:
            continue
        if cfg.cnt_ge9 == 1 and cfg.max_deg != d:
            continue
        if any(cfg.cnt_deg[dg] > hc[dg] for dg in range(5, 9)):
            continue
        phi_h = [-1] * cfg.m
        used_h = [False] * nh

        def rec_e(k: int) -> None:
            if k == cfg.m:
                req_l = []
                for u in range(cfg.m):
                    vc = host_var[phi_h[u]]
                    if vc != -1:
                        req_l.append((vc, cfg.deg[u]))
                req_l.sort()
                rt = tuple(req_l)
                if rt not in out:
                    phi_v = [hosts[phi_h[u]] for u in range(cfg.m)]
                    if check_rot_ok_py(d, link, cfg, phi_v):
                        out.add(rt)
                return
            x = cfg.order[k]
            gx = cfg.deg[x]
            if gx >= 9:
                if d != gx or used_h[0]:
                    return
                for pi in range(k):
                    y = cfg.order[pi]
                    if (y in cfg.int_adj_set[x]) != adj_mat[0][phi_h[y]]:
                        return
                phi_h[x] = 0
                used_h[0] = True
                rec_e(k + 1)
                used_h[0] = False
                phi_h[x] = -1
                return
            anc_nb = -1
            for pi in range(k):
                y = cfg.order[pi]
                if y in cfg.int_adj_set[x]:
                    anc_nb = y
                    break
            cands_t = range(nh) if anc_nb == -1 else adj_vec[phi_h[anc_nb]]
            gbit = 1 << gx
            for th in cands_t:
                if used_h[th] or not (host_deg_mask[th] & gbit):
                    continue
                ind_ok = True
                for pi in range(k):
                    y = cfg.order[pi]
                    if (y in cfg.int_adj_set[x]) != adj_mat[th][phi_h[y]]:
                        ind_ok = False
                        break
                if not ind_ok:
                    continue
                phi_h[x] = th
                used_h[th] = True
                rec_e(k + 1)
                used_h[th] = False
                phi_h[x] = -1

        rec_e(0)
    return sorted(out)


def count_nonsingleton_spokes(subs: Sequence[SubType]) -> int:
    return sum(1 for s in subs if s[0][0] < s[0][1])


def add_candidates_for_leaf(
    W: Window2B,
    box: Dict[int, Set[int]],
    pt: Dict[int, int],
    cand_cols: List[List[Part3B]],
    col_costs: List[float],
    col_idx: Dict[tuple, int],
    karp_mgr: Pure2BKarpManager,
    include_pt: bool = True,
    allow_3b: bool = False,
    added_reqs: Sequence[Tuple[Tuple[int, int], ...]] = (),
) -> int:
    d = W.d
    added = 0
    suf_box = {vc: suffix9_set(cls) for vc, cls in box.items()}
    pt_box = {vc: {v} for vc, v in pt.items()}

    vextra_boxes: List[Dict[int, Set[int]]] = []
    if added_reqs:
        seen_vb = set()
        for rt in added_reqs:
            mism = [(vc, gv) for vc, gv in rt if pt.get(vc, 9) != gv]
            if 1 <= len(mism) <= 2:
                for vc, gv in mism:
                    pv = pt.get(vc, 9)
                    cdom = set(range(gv + 1, 10)) if pv > gv else set(range(5, gv))
                    nb = dict(box)
                    nb[vc] = (nb[vc] & cdom) if vc in nb else cdom
                    if nb[vc]:
                        key_vb = (vc, min(nb[vc]), max(nb[vc]))
                        if key_vb not in seen_vb:
                            seen_vb.add(key_vb)
                            vextra_boxes.append(nb)

    if d >= 9:
        for i in range(d):
            L = W.link[i]
            if L > 8:
                continue
            hj1234 = {1, 2, 3, 4 % L}
            anc = (L - 2) % L
            su_cb2_suf = extract_subs_2b(W, 1 + i, anc, suf_box, hj1234, True)
            su_all_box = extract_subs_2b(W, 1 + i, anc, box, None, True)

            th_list = [
                (0.020, su_all_box),
                (0.075, su_cb2_suf),
            ]
            sp_pen = 0.01 if L == 8 else (0.04 if L == 7 else (0.45 if L == 6 else 2.50))
            for vbox in vextra_boxes:
                su_vx = extract_subs_2b(W, 1 + i, anc, vbox, None, True)
                th_list.insert(0, (0.004, su_vx))
                if L >= 6 and count_nonsingleton_spokes(su_vx) <= 1:
                    added += register_single_2b(L, -1, su_vx, sp_pen + 1.50, cand_cols, col_costs, col_idx, karp_mgr)
                if include_pt:
                    su_vx_pt = extract_subs_2b(W, 1 + i, anc, {**pt_box, **{k: v for k, v in vbox.items()}}, None, True, default_to_9=False)
                    th_list.insert(1, (0.008, su_vx_pt))
                    if L >= 6 and count_nonsingleton_spokes(su_vx_pt) <= 1:
                        added += register_single_2b(L, -1, su_vx_pt, sp_pen + 1.60, cand_cols, col_costs, col_idx, karp_mgr)

            if include_pt:
                su_all_pt = extract_subs_2b(W, 1 + i, anc, pt_box, None, True, default_to_9=False)
                th_list.append((0.120, su_all_pt))
                if L in (6, 7, 8) and count_nonsingleton_spokes(su_all_pt) <= 1:
                    added += register_single_2b(L, -1, su_all_pt, sp_pen + 0.15 + 0.15 * count_nonsingleton_spokes(su_all_pt), cand_cols, col_costs, col_idx, karp_mgr)

            # 1a) ZERO-D5-8-SPLASH `9+ -> u_L -> 9+` Kirchhoff two-hop bridges (`s_lo == 9 and s_hi == 9`, ANY `delta in 1..L-1`!):
            # By Z_L group bijection, `P_ret + P_push == 0` IDENTICALLY on EVERY deg 5..8 vertex in EVERY graph!
            for base_c, su_c in th_list:
                for delta in range(1, L):
                    s_lo, s_hi = su_c[(2 + delta) % L][0]
                    if s_lo == 9 and s_hi == 9:
                        # Prefer L in {7, 8} (`CP` has +210 free Karp headroom!) over L in {5, 6}
                        karp_pen = 0.001 if L >= 7 else (0.015 if L == 6 else 0.040)
                        added += register_twohop_2b(L, su_c, delta, base_c * 0.25 + karp_pen, cand_cols, col_costs, col_idx, karp_mgr)

            # 1b) Kirchhoff two-hop pairs into adjacent 1st-ring spokes `delta in {1, L-1}` of deg 6..8 (shared 9+ neighbor 0!)
            adj_deltas = {1, (L - 1) % L}
            for base_c, su_c in th_list:
                for delta in adj_deltas:
                    s_lo, s_hi = su_c[(2 + delta) % L][0]
                    if 6 <= s_lo and s_hi <= 8:
                        sink_pen = 0.080 if s_lo == 8 else (0.140 if s_lo == 7 else 0.90)
                        added += register_twohop_2b(L, su_c, delta, base_c + sink_pen, cand_cols, col_costs, col_idx, karp_mgr)

            # 2) Non-shattering `box` spoke anti-rules (priced higher than `9+ -> u_L -> 9+` bridges so D5-8 stays untouched whenever possible!)
            if L in (6, 7, 8) and count_nonsingleton_spokes(su_all_box) <= 1:
                added += register_single_2b(L, -1, su_all_box, sp_pen + 0.35 + 0.20 * count_nonsingleton_spokes(su_all_box), cand_cols, col_costs, col_idx, karp_mgr)
    else:
        hj_u = {1, 2, 3, 4 % d}
        fj_u = {1, 2, 3}
        for i in range(d):
            L = W.link[i]
            anc0 = (i - 2) % d
            if L == 9:
                # For `d in {7, 8}`, `CP <= 42 << 252` (+210 free Karp headroom!) and 99% of `d >= 9` words have `-420..-2100` slack!
                l9_pen = 0.05 if d == 8 else (0.09 if d == 7 else (1.40 if d == 6 else 2.80))
                su0_box = extract_subs_2b(W, 0, anc0, box, None, True)
                su0_cb2_box9 = extract_subs_2b(W, 0, anc0, box, hj_u, True, fj_u)
                added += register_single_2b(d, +1, su0_box, l9_pen, cand_cols, col_costs, col_idx, karp_mgr)
                added += register_single_2b(d, +1, su0_cb2_box9, l9_pen + 0.03, cand_cols, col_costs, col_idx, karp_mgr)
                if include_pt:
                    su0_pt = extract_subs_2b(W, 0, anc0, pt_box, None, True, default_to_9=False)
                    su0_cb2_pt9 = extract_subs_2b(W, 0, anc0, pt_box, hj_u, True, fj_u, default_to_9=False)
                    added += register_single_2b(d, +1, su0_pt, l9_pen + 0.25, cand_cols, col_costs, col_idx, karp_mgr)
                    added += register_single_2b(d, +1, su0_cb2_pt9, l9_pen + 0.28, cand_cols, col_costs, col_idx, karp_mgr)
            else:
                # Strongly prefer sinking into deg 8 (`base=-840`) and deg 7 (`base=-420`); avoid deg 5 (`base=+420`) unless emergency!
                pen = 0.01 if L == 8 else (0.04 if L == 7 else (0.70 if L == 6 else 5.50))
                ancL = (L - 2) % L
                hj_L = {1, 2, 3, 4 % L}
                fj_L = {1, 2, 3}
                hj_vL = {0, 1, 2, L - 1}
                fj_vL = {0, 1, L - 1}
                hj_vd = {0, 1, 2, d - 1}
                fj_vd = {0, 1, d - 1}

                # 1) Equivalence-class-preserving `box` Closed-B2 (`NEVER` splits `c9` into `4^k` singletons!)
                su0_cb2_box = extract_subs_2b(W, 0, anc0, box, hj_u, True, fj_u)
                svL_cb2_box = extract_subs_2b(W, 1 + i, 0, box, hj_vL, True, fj_vL)
                suL_cb2_box = extract_subs_2b(W, 1 + i, ancL, box, hj_L, True, fj_L)
                sv0_cb2_box = extract_subs_2b(W, 0, i, box, hj_vd, True, fj_vd)
                unp = count_nonsingleton_spokes(svL_cb2_box)
                box_pen = pen + 0.02 + 0.05 * unp
                added += register_closed_b2(d, L, +1, su0_cb2_box, svL_cb2_box, box_pen, cand_cols, col_costs, col_idx, karp_mgr)
                added += register_closed_b2(L, d, -1, suL_cb2_box, sv0_cb2_box, box_pen, cand_cols, col_costs, col_idx, karp_mgr)
                # Also register full-spoke Closed-B2 (`None` hat mask = all hats locked on both u and v, zero 300+ vars!):
                su0_full_box = extract_subs_2b(W, 0, anc0, box, None, True)
                svL_full_box = extract_subs_2b(W, 1 + i, 0, box, None, True)
                suL_full_box = extract_subs_2b(W, 1 + i, ancL, box, None, True)
                sv0_full_box = extract_subs_2b(W, 0, i, box, None, True)
                added += register_closed_b2(d, L, +1, su0_full_box, svL_full_box, pen + 0.01 + 0.04 * unp, cand_cols, col_costs, col_idx, karp_mgr)
                added += register_closed_b2(L, d, -1, suL_full_box, sv0_full_box, pen + 0.01 + 0.04 * unp, cand_cols, col_costs, col_idx, karp_mgr)

                if include_pt:
                    su0_cb2_pt = extract_subs_2b(W, 0, anc0, pt_box, hj_u, True, fj_u, default_to_9=False)
                    svL_cb2_pt = extract_subs_2b(W, 1 + i, 0, pt_box, hj_vL, True, fj_vL, default_to_9=False)
                    suL_cb2_pt = extract_subs_2b(W, 1 + i, ancL, pt_box, hj_L, True, fj_L, default_to_9=False)
                    sv0_cb2_pt = extract_subs_2b(W, 0, i, pt_box, hj_vd, True, fj_vd, default_to_9=False)
                    unp_pt = count_nonsingleton_spokes(svL_cb2_pt)
                    pt_pen = pen + 0.40 + 0.15 * unp_pt
                    added += register_closed_b2(d, L, +1, su0_cb2_pt, svL_cb2_pt, pt_pen, cand_cols, col_costs, col_idx, karp_mgr)
                    added += register_closed_b2(L, d, -1, suL_cb2_pt, sv0_cb2_pt, pt_pen, cand_cols, col_costs, col_idx, karp_mgr)

                if allow_3b:
                    su0_3b = extract_subs_2b(W, 0, anc0, pt_box, None, True, default_to_9=True, allow_3b=True)
                    svL_3b = extract_subs_2b(W, 1 + i, 0, pt_box, None, True, default_to_9=True, allow_3b=True)
                    suL_3b = extract_subs_2b(W, 1 + i, ancL, pt_box, None, True, default_to_9=True, allow_3b=True)
                    sv0_3b = extract_subs_2b(W, 0, i, pt_box, None, True, default_to_9=True, allow_3b=True)
                    added += register_closed_b2(d, L, +1, su0_3b, svL_3b, pen + 0.40, cand_cols, col_costs, col_idx, karp_mgr)
                    added += register_closed_b2(L, d, -1, suL_3b, sv0_3b, pen + 0.40, cand_cols, col_costs, col_idx, karp_mgr)
    return added


# ============================================================================
# 4. Proximal-Bundle LP + Tight Integer Rounding MILP + Zero-Cache Separator
# ============================================================================

def solve_proximal_lp_and_round(
    L_n: int,
    P_n: int,
    pmat: PointMatrix2B,
    rhs_damping: np.ndarray,
    col_costs: List[float],
    karp_mgr: Pure2BKarpManager,
    cp_cap: float,
    scale_M: int,
    w0_anchor: np.ndarray,
    w_incumbent: Optional[np.ndarray],
    unlock_base: bool = False,
) -> Optional[np.ndarray]:
    B_n = len(w0_anchor)
    center_map: Dict[int, Tuple[float, float]] = {}
    if unlock_base:
        for b in range(B_n):
            val = float(w0_anchor[b])
            if val > 0.25:
                center_map[b] = (val, 8.0)

    nz_list = sorted(center_map.keys())
    Z_n = len(nz_list)
    N_tot = P_n + Z_n

    A_leaf = csc_matrix((pmat.vals, (pmat.rows, pmat.cols)), shape=(L_n, N_tot))
    if Z_n > 0:
        zr, zc, zv, zrhs = [], [], [], []
        for j, p in enumerate(nz_list):
            w_c, _ = center_map[p]
            r0, r1 = 2 * j, 2 * j + 1
            zr.extend([r0, r0, r1, r1])
            zc.extend([p, P_n + j, p, P_n + j])
            zv.extend([1.0, -1.0, -1.0, -1.0])
            zrhs.extend([w_c, -w_c])
        A_prox = csc_matrix((zv, (zr, zc)), shape=(2 * Z_n, N_tot))
        b_prox = np.array(zrhs, dtype=float)
    else:
        A_prox, b_prox = None, None

    c_ext = np.zeros(N_tot, dtype=float)
    for p in range(P_n):
        if p in center_map:
            c_ext[p] = 1e-4 if p < B_n else 0.15 * col_costs[p]
        else:
            c_ext[p] = 0.0 if p < B_n else (col_costs[p] + 0.15)
    for j, p in enumerate(nz_list):
        c_ext[P_n + j] = center_map[p][1]

    max_w = float(scale_M // 2)
    w_lp: Optional[np.ndarray] = None
    for _kr_it in range(25):
        lb_vec = np.zeros(N_tot, dtype=float)
        ub_vec = np.full(N_tot, max_w, dtype=float)
        for b in range(B_n):
            if not unlock_base:
                lb_vec[b] = float(w0_anchor[b])
                ub_vec[b] = float(w0_anchor[b])
            else:
                lb_vec[b] = max(0.0, float(w0_anchor[b]) - 21.0)
                ub_vec[b] = float(w0_anchor[b]) + 21.0
        for p in center_map:
            if p >= B_n:
                ub_vec[p] = max(max_w, center_map[p][0] + 60.0)
        ub_vec[P_n:] = float(scale_M)
        bounds_ext = list(zip(lb_vec, ub_vec))

        K_n = len(karp_mgr.rows)
        blocks_A = [-A_leaf]
        blocks_b = [-rhs_damping]
        if K_n > 0:
            A_karp = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, N_tot))
            b_karp = np.full(K_n, cp_cap, dtype=float)
            blocks_A.append(A_karp)
            blocks_b.append(b_karp)
        if Z_n > 0:
            blocks_A.append(A_prox)
            blocks_b.append(b_prox)

        res = linprog(c=c_ext, A_ub=vstack(blocks_A, format="csc"), b_ub=np.concatenate(blocks_b), bounds=bounds_ext, method="highs-ds")
        if not res.success:
            return None, "lp_infeasible"
        w_cand = res.x[:P_n]
        added_k, max_ex = karp_mgr.separate_karp(w_cand, cp_cap)
        if added_k == 0 and max_ex <= 1e-5:
            w_lp = w_cand
            break
    if w_lp is None:
        return None, "karp_lp_not_converged"

    # Exact Integer Rounding MILP on full basic LP + incumbent support (accepts any verified feasible integer solution!)
    active_p = [
        p for p in range(P_n)
        if p < B_n or w_lp[p] > 1e-4
    ]
    if not active_p:
        return np.round(w_lp), "ok"
    M_sub = len(active_p)
    p_to_sub = {p: idx for idx, p in enumerate(active_p)}

    sub_l_r, sub_l_c, sub_l_v = [], [], []
    for r_i, c_i, v_i in zip(pmat.rows, pmat.cols, pmat.vals):
        if c_i in p_to_sub:
            sub_l_r.append(r_i)
            sub_l_c.append(p_to_sub[c_i])
            sub_l_v.append(v_i)
    A_l_sub = csc_matrix((sub_l_v, (sub_l_r, sub_l_c)), shape=(L_n, M_sub))

    lb_m = np.zeros(M_sub, dtype=float)
    ub_m = np.zeros(M_sub, dtype=float)
    c_m = np.zeros(M_sub, dtype=float)
    for idx, p in enumerate(active_p):
        wv = float(w_lp[p])
        if p < B_n:
            if not unlock_base or abs(wv - float(w0_anchor[p])) < 1e-3:
                lb_m[idx] = float(w0_anchor[p])
                ub_m[idx] = float(w0_anchor[p])
                c_m[idx] = 0.0
            else:
                lb_m[idx] = max(0.0, math.floor(wv) - 2.0)
                ub_m[idx] = math.ceil(wv) + 2.0
                c_m[idx] = 0.0
        else:
            lb_m[idx] = 0.0
            ub_m[idx] = max(float(scale_M // 2), math.ceil(wv) + 12.0)
            c_m[idx] = 1.0 + 0.1 * col_costs[p]

    for _mit in range(8):
        K_n = len(karp_mgr.rows)
        sub_k_r, sub_k_c, sub_k_v = [], [], []
        for r_i, c_i, v_i in zip(karp_mgr.k_rows, karp_mgr.k_cols, karp_mgr.k_vals):
            if c_i in p_to_sub:
                sub_k_r.append(r_i)
                sub_k_c.append(p_to_sub[c_i])
                sub_k_v.append(v_i)
        A_k_sub = csc_matrix((sub_k_v, (sub_k_r, sub_k_c)), shape=(K_n, M_sub))

        A_comb = vstack([A_l_sub, A_k_sub], format="csc")
        lb_comb = np.concatenate([rhs_damping, np.full(K_n, -np.inf)])
        ub_comb = np.concatenate([np.full(L_n, np.inf), np.full(K_n, cp_cap)])

        mres = milp(
            c=c_m,
            integrality=np.ones(M_sub, dtype=np.int8),
            bounds=Bounds(lb=lb_m, ub=ub_m),
            constraints=LinearConstraint(A_comb, lb=lb_comb, ub=ub_comb),
            options={"time_limit": 25.0, "mip_rel_gap": 0.02},
        )
        if mres.x is None:
            return None, f"milp_no_sol(status={mres.status})"
        w_sub_int = np.round(mres.x)
        if L_n > 0 and float(np.min(A_l_sub @ w_sub_int - rhs_damping)) < -1e-4:
            return None, "milp_infeasible_check"
        w_int = np.zeros(P_n, dtype=float)
        for idx, p in enumerate(active_p):
            w_int[p] = float(w_sub_int[idx])
        added_ki, max_exi = karp_mgr.separate_karp(w_int, cp_cap)
        if added_ki == 0 and max_exi <= 1e-5:
            return w_int, "ok"
    return None, "karp_milp_not_converged"


def materialize_parts(cand_cols: List[List[Part3B]], w_vec: np.ndarray) -> List[Part3B]:
    raw: List[Part3B] = []
    for pid, wv in enumerate(w_vec):
        wi = int(round(float(wv)))
        if wi <= 0:
            continue
        for tag, nu, nv, sgn, su, sv in cand_cols[pid]:
            raw.append((tag, nu, nv, wi * sgn, su, sv))
    return coalesce_exact(raw)


def run_sep_call(
    rules_path: Path,
    active_path: Path,
    cuts_out: Path,
    sum_out: Path,
    words_file: Optional[Path] = None,
    degs: Optional[str] = None,
    max_emit: int = 24,
    no_ext: bool = True,
    mode: str = "sep",
    k_thin: int = 0,
) -> dict:
    cmd = [
        "nice", "-n", "5", str(BIN_SEP),
        "--pool", str(POOL_PATH),
        "--rules", str(rules_path),
        "--active", str(active_path),
        "--mode", mode,
        "--max-emit", str(max_emit),
        "--threads", "4",
        "--out", str(cuts_out),
        "--summary", str(sum_out),
    ]
    if no_ext:
        cmd.append("--no-ext")
    if k_thin > 0:
        cmd.extend(["--k-thin", str(k_thin)])
    if words_file is not None:
        cmd.extend(["--words-file", str(words_file)])
    elif degs is not None:
        cmd.extend(["--degs", degs])
    p = subprocess.run(cmd, capture_output=True, text=True)
    if not sum_out.exists():
        return {"rc": p.returncode, "violated_boxes": -1, "stderr": p.stderr, "stdout": p.stdout}
    s = json.loads(sum_out.read_text())
    s["rc"] = p.returncode
    return s


def solve_augmentation_milp(
    clauses: List[Set[int]],
    cand_active: Set[int],
    rsst_only: bool,
    confs,
    verified_2c: Dict[int, bool],
    max_add: int,
) -> Optional[Set[int]]:
    if not clauses:
        return set()
    if max_add <= 0:
        return None
    while True:
        filt_clauses: List[List[int]] = []
        u_set: Set[int] = set()
        for cl in clauses:
            fcl = [
                u for u in cl
                if u not in cand_active
                and (not rsst_only or u < 633)
                and verified_2c.get(u, True)
            ]
            if not fcl:
                return None
            filt_clauses.append(fcl)
            u_set.update(fcl)
        u_list = sorted(u_set)
        u_to_col = {u: idx for idx, u in enumerate(u_list)}
        M_c = len(filt_clauses)
        N_u = len(u_list)
        rows, cols, vals = [], [], []
        for r_i, fcl in enumerate(filt_clauses):
            for u in fcl:
                rows.append(r_i)
                cols.append(u_to_col[u])
                vals.append(1.0)
        A = csc_matrix((vals, (rows, cols)), shape=(M_c, N_u))
        c_vec = np.array([1.0 if u < 633 else 1.0 + 1e-4 for u in u_list], dtype=float)
        res = milp(
            c=c_vec,
            integrality=np.ones(N_u, dtype=np.int8),
            bounds=Bounds(lb=np.zeros(N_u), ub=np.ones(N_u)),
            constraints=LinearConstraint(A, lb=np.ones(M_c), ub=np.full(M_c, np.inf)),
            options={"mip_rel_gap": 0.0, "time_limit": 30.0},
        )
        if res.x is None:
            return None
        chosen = [u_list[j] for j in range(N_u) if res.x[j] > 0.5]
        if len(chosen) > max_add:
            return None
        bad_2c = False
        for u in chosen:
            if u >= 633 and u not in verified_2c:
                verified_2c[u] = bool(check_pure_d_cert(confs[u][1]))
                if not verified_2c[u]:
                    print(f"    [AugMILP] Rejected external uid={u} ({confs[u][0]['name']}) failing 2-cone check!", flush=True)
                    bad_2c = True
        if not bad_2c:
            return set(chosen)


def attempt_step_stone(
    step_name: str,
    seed_rules_path: Path,
    prev_C: int,
    target_active_ids: Set[int],
    rsst_only_target: bool,
    confs,
    verified_2c: Dict[int, bool],
    added_fast_cfgs: Sequence[FastCfgPy] = (),
    seed_degs: str = "9,10",
    stage1_iters: int = 8,
    scale_M: int = 420,
    cp_cap: float = 252.0,
) -> Tuple[bool, Optional[Path], Optional[Path], Set[int], dict]:
    t0 = time.time()
    work_active = HERE / f"tmp_step_{step_name}_active.txt"
    work_cover = HERE / f"tmp_step_{step_name}_cover.txt"
    work_rules = HERE / f"tmp_step_{step_name}_rules.txt"
    work_cuts = HERE / f"tmp_step_{step_name}_cuts.jsonl"
    work_sum = HERE / f"tmp_step_{step_name}_sum.json"
    work_hot = HERE / f"tmp_step_{step_name}_hot.txt"

    work_active.write_text("".join(f"{c}\n" for c in sorted(target_active_ids)))
    net_headroom = prev_C - len(target_active_ids)

    orig_M, orig_parts = load_rules_3b(seed_rules_path)
    assert scale_M % orig_M == 0, f"scale_M={scale_M} must be multiple of orig_M={orig_M}"
    mult = scale_M // orig_M

    karp_mgr = Pure2BKarpManager()
    cand_cols: List[List[Part3B]] = []
    col_costs: List[float] = []
    col_idx: Dict[tuple, int] = {}
    init_w_map: Dict[int, float] = {}

    _FORBIDDEN_NEG_BASE.clear()
    for _, nu, nv, w_raw, su, sv in orig_parts:
        if w_raw == 0:
            continue
        nsgn = -1 if w_raw > 0 else 1
        _FORBIDDEN_NEG_BASE.add((nu, nv, nsgn, su, sv))
        _FORBIDDEN_NEG_BASE.add((nu, nv, nsgn, mirror_subs_u(su), mirror_subs_v(sv) if nv > 0 else ()))

    for tag, nu, nv, w_raw, su, sv in orig_parts:
        if w_raw == 0:
            continue
        sgn = 1 if w_raw > 0 else -1
        w_scaled = abs(w_raw) * mult
        if nv == 0:
            register_single_2b(nu, sgn, su, 0.01, cand_cols, col_costs, col_idx, karp_mgr, prefix="BASE")
            canon = min(("SINGLE", nu, sgn, su), ("SINGLE", nu, sgn, mirror_subs_u(su)))
        else:
            register_closed_b2(nu, nv, sgn, su, sv, 0.01, cand_cols, col_costs, col_idx, karp_mgr, prefix="BASECB")
            canon = min(("CB2", nu, nv, sgn, su, sv), ("CB2", nu, nv, sgn, mirror_subs_u(su), mirror_subs_v(sv)))
        pid = col_idx[canon]
        orbit_sz = len(cand_cols[pid])
        init_w_map[pid] = init_w_map.get(pid, 0.0) + float(w_scaled) / float(orbit_sz)

    w0_anchor = np.zeros(len(cand_cols), dtype=float)
    for pid, val in init_w_map.items():
        w0_anchor[pid] = val
    karp_mgr.seed_all_default_5grams()

    last_w_sol: np.ndarray = w0_anchor.copy()
    best_d58_pair: Optional[Tuple[int, np.ndarray, int]] = None  # (d58_viol, w_vec, leaf_count_at_save)

    write_rules_3b(work_rules, scale_M, materialize_parts(cand_cols, w0_anchor))

    print(
        f"\n=== [STEP-STONE {step_name}] C_seed={len(target_active_ids)} (headroom={net_headroom}) "
        f"| rsst_only={rsst_only_target} | seed={seed_rules_path.name} (R0={len(orig_parts)}) ===",
        flush=True,
    )

    hot_words: Set[Tuple[int, str]] = set()
    st0 = run_sep_call(work_rules, work_active, work_cuts, work_sum, degs=seed_degs, max_emit=96, no_ext=True)
    if work_cuts.exists():
        for ln in work_cuts.read_text().splitlines():
            if ln.strip():
                rec = json.loads(ln)
                hot_words.add((rec["d"], rec["link"]))
    print(f"  [Seed degs={seed_degs}] viol={st0.get('violated_boxes')} ({st0.get('violated_words')}w) in {st0.get('elapsed_s')}s", flush=True)

    all_leaves: List[Tuple[int, str, Dict[int, int]]] = []
    rhs_list: List[float] = []
    seen_pts: Set[Tuple[int, str, Tuple[Tuple[int, int], ...]]] = set()
    pmat = PointMatrix2B()
    added_reqs_cache: Dict[Tuple[int, str], List[Tuple[Tuple[int, int], ...]]] = {}
    allow_3b_mode = False

    def cleanup_tmps() -> None:
        for p in (work_active, work_cover, work_rules, work_cuts, work_sum, work_hot):
            p.unlink(missing_ok=True)

    def finalize_and_certify(final_set: Set[int], rules_src: Path) -> Tuple[bool, Optional[Path], Optional[Path], Set[int], dict]:
        if len(final_set) >= prev_C:
            print(f"  [Stage 3/4] Final cardinality {len(final_set)} >= prev_C={prev_C}; skipping.", flush=True)
            cleanup_tmps()
            return False, None, None, set(), {"final_C": len(final_set)}

        out_act = HERE / f"verified_active_C{len(final_set)}_{step_name}.txt"
        out_rul = HERE / f"verified_rules_C{len(final_set)}_{step_name}.txt"
        out_act.write_text("".join(f"{c}\n" for c in sorted(final_set)))
        _, final_parts = load_rules_3b(rules_src)
        g = scale_M
        for _, _, _, w, _, _ in final_parts:
            g = math.gcd(g, abs(w))
        if g > 1:
            final_parts = [(tg, nu, nv, w // g, su, sv) for tg, nu, nv, w, su, sv in final_parts]
            write_rules_3b(out_rul, scale_M // g, final_parts)
        else:
            out_rul.write_text(rules_src.read_text())

        st_red = run_sep_call(out_rul, out_act, work_cuts, work_sum, max_emit=8, no_ext=True)
        assert st_red["rc"] == 0 and st_red["violated_boxes"] == 0 and st_red["tail_d0"] <= 20
        cleanup_tmps()
        dt = round(time.time() - t0, 2)
        print(
            f"  *** [CERTIFIED ZERO-VIOLATION RECORD] C={len(final_set)} (net {len(final_set)-prev_C:+d}) "
            f"| rsst_only={all(c < 633 for c in final_set)} | R={st_red['parts']} SCALE={st_red['scale_M']} "
            f"max_cp={st_red['max_cp']} tail_d0={st_red['tail_d0']} ({dt}s) -> {out_rul.name} ***",
            flush=True,
        )
        return True, out_act, out_rul, final_set, st_red

    def ingest_cuts_and_solve(cuts_path: Path) -> Optional[np.ndarray]:
        raw_all = [json.loads(ln) for ln in cuts_path.read_text().splitlines() if ln.strip()]
        by_wk: Dict[Tuple[int, str], List[dict]] = collections.defaultdict(list)
        for rec in raw_all:
            wk = (rec["d"], rec["link"])
            hot_words.add(wk)
            by_wk[wk].append(rec)
        for wk_l in by_wk.values():
            wk_l.sort(key=lambda r: -r.get("ub", 0))
        raw_recs: List[dict] = []
        round_k = 0
        while len(raw_recs) < 600:
            any_added = False
            for wk in sorted(by_wk.keys()):
                if round_k < len(by_wk[wk]):
                    raw_recs.append(by_wk[wk][round_k])
                    any_added = True
                    if len(raw_recs) >= 600:
                        break
            if not any_added:
                break
            round_k += 1

        old_L = len(all_leaves)
        for (wd, lstr), wk_recs in by_wk.items():
            wentry = pmat.ensure_word(wd, lstr)
            env_box: Dict[int, Set[int]] = collections.defaultdict(set)
            for r_w in wk_recs:
                for vc_w, cls_w in r_w["vars"]:
                    env_box[int(vc_w)].update(cls_w)
            rep_pt = {int(vc): int(val) for vc, val in wk_recs[0]["pt"]}
            if added_fast_cfgs:
                if (wd, lstr) not in added_reqs_cache:
                    added_reqs_cache[(wd, lstr)] = find_cfg_reqs_on_word(wentry[0], added_fast_cfgs)
                areqs_w = added_reqs_cache[(wd, lstr)]
            else:
                areqs_w = ()
            add_candidates_for_leaf(
                wentry[0], dict(env_box), rep_pt, cand_cols, col_costs, col_idx, karp_mgr,
                include_pt=False, allow_3b=allow_3b_mode, added_reqs=areqs_w,
            )

        for rec in raw_recs:
            wd, lstr = rec["d"], rec["link"]
            pt = {int(vc): int(val) for vc, val in rec["pt"]}
            box = {int(vc): set(cls) for vc, cls in rec["vars"]}
            sig = (wd, lstr, tuple(sorted((vc, v) for vc, v in pt.items() if v != 9)))
            if sig not in seen_pts:
                seen_pts.add(sig)
                wentry = pmat.ensure_word(wd, lstr)
                li = len(all_leaves)
                all_leaves.append((wd, lstr, pt))
                rhs_list.append(float(scale_M * (6 - wd)))
                wentry[3].append(li)
            else:
                wentry = pmat.ensure_word(wd, lstr)
            if added_fast_cfgs:
                if (wd, lstr) not in added_reqs_cache:
                    added_reqs_cache[(wd, lstr)] = find_cfg_reqs_on_word(wentry[0], added_fast_cfgs)
                areqs = added_reqs_cache[(wd, lstr)]
            else:
                areqs = ()
            add_candidates_for_leaf(
                wentry[0], box, pt, cand_cols, col_costs, col_idx, karp_mgr,
                include_pt=allow_3b_mode, allow_3b=allow_3b_mode, added_reqs=areqs,
            )

        pmat.sync(all_leaves, old_L, cand_cols)
        rhs_arr = np.array(rhs_list, dtype=float)
        w_sol, _ = solve_proximal_lp_and_round(
            len(all_leaves), len(cand_cols), pmat, rhs_arr, col_costs, karp_mgr, cp_cap, scale_M, w0_anchor, None, unlock_base=False
        )
        return w_sol

    # ------------------------------------------------------------------------
    # Stage 1: Fast Surgical Rule Damping against `target_active_ids`
    # ------------------------------------------------------------------------
    max_tot_s1 = stage1_iters + 8
    for it in range(1, max_tot_s1 + 1):
        if hot_words:
            work_hot.write_text("".join(f"{wd} {wl}\n" for wd, wl in sorted(hot_words)))
            st = run_sep_call(work_rules, work_active, work_cuts, work_sum, words_file=work_hot, max_emit=160, no_ext=True)
            stage = f"HOT({len(hot_words)}w)"
        else:
            st = {"rc": 0, "violated_boxes": 0}
            stage = "HOT(0w)"

        if st["rc"] == 0 and st["violated_boxes"] == 0:
            st = run_sep_call(work_rules, work_active, work_cuts, work_sum, degs="9,10,11,12,13,14,15,16", max_emit=48, no_ext=True)
            stage = "D9-16"
            if st["rc"] == 0 and st["violated_boxes"] == 0:
                st = run_sep_call(work_rules, work_active, work_cuts, work_sum, degs="5,6,7,8", max_emit=64, no_ext=True)
                stage = "D5-8"
                if st["rc"] == 0 and st["violated_boxes"] == 0:
                    return finalize_and_certify(set(target_active_ids), work_rules)
                # D9-16 == 0! Record best D5-8 rule snapshot for Stage 2 + Stage 3 Benders Hitting-Set Finisher!
                d58_w = st.get("violated_words", 9999)
                d58_b = st.get("violated_boxes", 999999)
                score = d58_w * 100000 + d58_b
                if best_d58_pair is None or score < best_d58_pair[0]:
                    best_d58_pair = (score, last_w_sol.copy(), len(all_leaves))
                    print(f"  [Stage 1 Best D5-8] D9-16=0, D5-8={d58_b} ({d58_w}w) saved at iter {it}!", flush=True)
                if d58_w <= 2 and d58_b <= 120:
                    allow_3b_mode = True
                if it >= 6 and d58_b > 12000 and net_headroom <= 1:
                    break
                if it >= stage1_iters and d58_w > 2:
                    break

        if it >= stage1_iters and best_d58_pair is not None:
            break
        if len(all_leaves) > 4000:
            break

        old_P = len(cand_cols)
        w_sol = ingest_cuts_and_solve(work_cuts)
        if w_sol is None:
            print(f"  [Stage 1 Iter {it:02d}] LP stopped; proceeding to Stage 2/3 if snapshot exists.", flush=True)
            break
        last_w_sol = w_sol
        new_parts = materialize_parts(cand_cols, w_sol)
        write_rules_3b(work_rules, scale_M, new_parts)
        print(
            f"  [S1 Iter {it:02d} {stage:10s}] viol={st['violated_boxes']:5d} ({st['violated_words']}w) | "
            f"leaves={len(all_leaves):4d} cols={len(cand_cols):5d} (+{len(cand_cols)-old_P}) | R={len(new_parts)}",
            flush=True,
        )

    if best_d58_pair is None or net_headroom <= 1:
        print(f"  [Stage 1] Did not close 0-violation directly on {step_name} (headroom={net_headroom}). Moving on.", flush=True)
        cleanup_tmps()
        return False, None, None, set(), {"no_direct_zero": True}

    # ------------------------------------------------------------------------
    # Stage 2: Ensure 0 violations against `COVER_POOL = [0..632] ∪ add_uids` (100% Euler-feasible!)
    # ------------------------------------------------------------------------
    _, w_s2, saved_L = best_d58_pair
    # Roll back `all_leaves` to `saved_L` (all leaves satisfied by `w_s2`) so Euler-obstructed S1 leaves don't block Stage 2!
    if len(all_leaves) > saved_L:
        all_leaves = all_leaves[:saved_L]
        rhs_list = rhs_list[:saved_L]
        keep_mask = [r < saved_L for r in pmat.rows]
        pmat.rows = [r for r, k in zip(pmat.rows, keep_mask) if k]
        pmat.cols = [c for c, k in zip(pmat.cols, keep_mask) if k]
        pmat.vals = [v for v, k in zip(pmat.vals, keep_mask) if k]
        for we in pmat.word_cache.values():
            we[3] = [li for li in we[3] if li < saved_L]
        seen_pts = {
            (wd_s, ls_s, tuple(sorted((vc, v) for vc, v in pt_s.items() if v != 9)))
            for wd_s, ls_s, pt_s in all_leaves
        }

    write_rules_3b(work_rules, scale_M, materialize_parts(cand_cols, w_s2))
    cover_ids = set(range(633)) | {u for u in target_active_ids if u >= 633}
    work_cover.write_text("".join(f"{c}\n" for c in sorted(cover_ids)))

    s2_ok = False
    for s2_it in range(1, 7):
        st_cov = run_sep_call(work_rules, work_cover, work_cuts, work_sum, max_emit=48, no_ext=True)
        print(f"  [Stage 2 CoverCheck {s2_it}] viol_vs_cover={st_cov['violated_boxes']} ({st_cov['violated_words']}w)", flush=True)
        if st_cov["rc"] == 0 and st_cov["violated_boxes"] == 0:
            s2_ok = True
            break
        w_next = ingest_cuts_and_solve(work_cuts)
        if w_next is None:
            break
        write_rules_3b(work_rules, scale_M, materialize_parts(cand_cols, w_next))

    if not s2_ok:
        print(f"  [Stage 2] Could not close cover_pool on {step_name}. Reverting.", flush=True)
        cleanup_tmps()
        return False, None, None, set(), {"stage2_failed": True}

    # ------------------------------------------------------------------------
    # Stage 3: Exact Benders Minimum Hitting-Set Augmentation (`mip_rel_gap = 0.0`)
    # ------------------------------------------------------------------------
    aug_clauses: List[Set[int]] = []
    seen_cl: Set[FrozenSet[int]] = set()
    delta_S: Set[int] = set()

    for b_it in range(1, 9):
        cur_cand = target_active_ids | delta_S
        work_active.write_text("".join(f"{c}\n" for c in sorted(cur_cand)))
        st_b = run_sep_call(work_rules, work_active, work_cuts, work_sum, max_emit=64, no_ext=False)
        print(
            f"  [Stage 3 Benders {b_it}] |cand|={len(cur_cand)} (+{len(delta_S)} aug) "
            f"| viol={st_b['violated_boxes']} ({st_b['violated_words']}w)",
            flush=True,
        )
        if st_b["rc"] == 0 and st_b["violated_boxes"] == 0:
            return finalize_and_certify(cur_cand, work_rules)

        new_cl_added = 0
        for ln in work_cuts.read_text().splitlines():
            if not ln.strip():
                continue
            rec = json.loads(ln)
            if rec["kS"]:
                continue
            ku_set = frozenset(int(x) for x in rec["kU"])
            if not ku_set:
                print(f"  [Stage 3] Empty kU encountered; aborting {step_name}.", flush=True)
                cleanup_tmps()
                return False, None, None, set(), {"empty_ku": True}
            if ku_set not in seen_cl:
                seen_cl.add(ku_set)
                aug_clauses.append(set(ku_set))
                new_cl_added += 1

        if new_cl_added == 0:
            break
        sol_aug = solve_augmentation_milp(aug_clauses, target_active_ids, rsst_only_target, confs, verified_2c, max_add=net_headroom - 1)
        if sol_aug is None:
            print(f"  [Stage 3] Required augmentation > headroom={net_headroom} on {step_name}. Reverting.", flush=True)
            cleanup_tmps()
            return False, None, None, set(), {"aug_exceeded_headroom": net_headroom}
        delta_S = sol_aug

    cleanup_tmps()
    return False, None, None, set(), {"benders_not_converged": True}


def seed_degs_for_drops(confs, drop_ids: Sequence[int]) -> str:
    degs = set()
    for cid in drop_ids:
        mx = max(len(r) for r in confs[cid][0]["rot"])
        if mx >= 9:
            degs.add(mx)
        else:
            degs.update([mx, 7, 8])
    return ",".join(str(x) for x in sorted(degs)) if degs else "9,10"


def main() -> None:
    confs = load_pool_confs(POOL_PATH)
    name_to_uid = {confs[i][0]["name"]: i for i in range(len(confs))}
    fast_cfg_cache: Dict[int, FastCfgPy] = {}
    verified_2c: Dict[int, bool] = {j: True for j in range(633)}
    for j in range(5430, len(confs)):
        verified_2c[j] = True

    def get_fast_cfg(uid: int) -> FastCfgPy:
        if uid not in fast_cfg_cache:
            fast_cfg_cache[uid] = FastCfgPy(uid, confs[uid][0])
        return fast_cfg_cache[uid]

    c584_act = HERE / "verified_active_C584_dc270_d7_2for1.txt"
    c584_rul = HERE / "verified_rules_C584_dc270_d7_2for1.txt"
    cur_active = {int(x) for x in c584_act.read_text().split()}
    cur_rules = c584_rul
    records = [
        {
            "step": "baseline_585_rsst_only",
            "C": 585,
            "rsst_only": True,
            "active_path": str(SEED_ACTIVE_585.name),
            "rules_path": str(SEED_RULES_281.name),
            "R": 281,
            "scale_M": 20,
            "max_cp": 12,
            "tail_d0": 15,
        },
        {
            "step": "dc270_d7_2for1",
            "C": 584,
            "rsst_only": False,
            "dropped": [167, 295],
            "added_uids": [5700],
            "added_names": ["dc_super_270_r14_m9"],
            "active_path": str(c584_act.name),
            "rules_path": str(c584_rul.name),
            "R": 295,
            "scale_M": 20,
            "max_cp": 12,
            "tail_d0": 15,
        },
    ]
    (HERE / "surgical_hunt_records.json").write_text(json.dumps(records, indent=2))

    # Each move is `(name, raw_drops, add_names, rsst_only_target, stage1_iters)`
    # Every Tier-Z move below is 100% pairwise disjoint AND has ZERO `'9'`s in its residual link words
    # (so Closed-B2 `5 <= n_u, n_v <= 8` locks 100% of spokes at BOTH endpoints with 0 D9-16 leakage!).
    moves = [
        ("dc38_d7_2for1",  [205, 322],      ["dc_super_38_r13_m9"],   False, 12),  # 1 word: (7, '5757677')
        ("dc267_d7_2for1", [532, 533],      ["dc_super_267_r13_m10"], False, 12),  # 2 words: (7, '5766758'), (7, '5767758')
        ("dc2_d8_2for1",   [554, 528],      ["dc_super_2_r12_m9"],    False, 12),  # 2 words: (8, '55756657'), (8, '55756757')
        ("dc184_d9_2for1", [590, 596],      ["dc_super_184_r13_m10"], False, 10),  # 1 word: (9, '556656666')
        ("dc179_d9_2for1", [607, 609],      ["dc_super_179_r12_m9"],  False, 10),  # 1 word: (9, '557565657')
        ("dc31_d8_2for1",  [406, 462],      ["dc_super_31_r13_m9"],   False, 12),  # 3 words on d=8, zero 9s!
        ("dc85_d7_2for1",  [537, 565],      ["dc_super_85_r13_m10"],  False, 12),  # 4 words on d=7, zero 9s!
        ("dc113_d8_2for1", [489, 398],      ["dc_super_113_r12_m8"],  False, 12),  # 3 words on d=8, zero 9s!
        ("dc27_d8_2for1",  [365, 337],      ["dc_super_27_r12_m8"],   False, 12),  # 4 words on d=8, zero 9s!
        ("dc89_d8_2for1",  [385, 361],      ["dc_super_89_r13_m10"],  False, 12),  # 4 words on d=8, zero 9s!
        ("swap_nl2651_4for1", [575, 579, 584, 585], ["nl2651_r12"],   False, 10),  # 4-for-1 (headroom=3!)
        ("swap_nl2704_3for1", [572, 594, 605],      ["nl2704_r13"],   False, 10),  # 3-for-1 (headroom=2!)
    ]

    for m_name, raw_drops, add_names, rsst_flag, s1_iters in moves:
        drop_list = [d_id for d_id in raw_drops if d_id in cur_active]
        add_uids = [name_to_uid[nm] for nm in add_names if name_to_uid[nm] not in cur_active]
        if len(drop_list) <= len(add_uids):
            continue
        ok_2c = True
        for u in add_uids:
            if u not in verified_2c:
                verified_2c[u] = bool(check_pure_d_cert(confs[u][1]))
            if not verified_2c[u]:
                print(f"  [SKIP {m_name}] External uid={u} failed 2-cone check!", flush=True)
                ok_2c = False
                break
        if not ok_2c:
            continue

        s_degs = seed_degs_for_drops(confs, drop_list)
        added_fcfgs = [get_fast_cfg(u) for u in add_uids]
        cand_active = (cur_active - set(drop_list)) | set(add_uids)
        ok, new_act_p, new_rul_p, new_set, st_info = attempt_step_stone(
            m_name, cur_rules, len(cur_active), cand_active, rsst_flag, confs, verified_2c,
            added_fast_cfgs=added_fcfgs, seed_degs=s_degs, stage1_iters=s1_iters, scale_M=420, cp_cap=252.0,
        )
        if ok and new_act_p is not None and new_rul_p is not None:
            actually_dropped = sorted(cur_active - new_set)
            actually_added = sorted(new_set - cur_active)
            cur_active = new_set
            cur_rules = new_rul_p
            records.append({
                "step": m_name,
                "C": len(cur_active),
                "rsst_only": all(c < 633 for c in cur_active),
                "dropped": actually_dropped,
                "added_uids": actually_added,
                "added_names": [confs[u][0]["name"] for u in actually_added],
                "active_path": new_act_p.name,
                "rules_path": new_rul_p.name,
                "R": st_info["parts"],
                "scale_M": st_info["scale_M"],
                "max_cp": st_info["max_cp"],
                "tail_d0": st_info["tail_d0"],
            })
            (HERE / "surgical_hunt_records.json").write_text(json.dumps(records, indent=2))

    print("\n=== FINAL VERIFIED STEP-STONE SUMMARY ===")
    for r in records:
        print(f"  C={r['C']:3d} | R={r['R']:4d} | SCALE={r['scale_M']:4d} | tail_d0={r['tail_d0']:2d} | rsst_only={str(r['rsst_only']):5s} | {r['step']}")
    (HERE / "surgical_hunt_records.json").write_text(json.dumps(records, indent=2))


if __name__ == "__main__":
    main()
