#!/usr/bin/env python3
"""
Exact, standalone Python port of Lean 4's `PureTangleKempe` + `FastTangleData633`
(`FourColor/Tangles/PureTangleKempe.lean`, `SingleRuleK3.K3Prog` + `TwoConeFarkas`).

Implements bit-for-bit identical:
  - `synthDProg`, `synthCProg`, `evalK3ProgMask` (`seedK3`, `glueK3`, `forgetVertex`)
  - `checkConfShape`, `pureCheckSym`, `pureCheckLoop`, `pureCheckRR`, `pureAdmissibleXM`
  - `checkDProg`, `checkCProg`
  - `FastCtx` Pascal-Comb + Catalan RREF Trie 2-cone Kempe engine (`θ ∈ {1, 2}`, `w₃ ≡ 0`)
  - `checkPureDCert(cf)` and `checkPureCCert(cf, eqR, eqI, lbl)`
  - Optional 3-cone Kempe fixed-point (`check3ConeDOrC`) for universal lower-bound certification.
"""

from __future__ import annotations
import ast
import json
import re
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple


# ============================================================================
# 1. Bitmask, Pascal-Comb & Pack/Swap Primitives
# ============================================================================

def rep_unit(P: int, count: int) -> int:
    if count == 0:
        return 0
    c = count
    cur = 1
    cur_span = P
    acc = 0
    acc_span = 0
    while c > 0:
        if c & 1:
            acc |= cur << acc_span
            acc_span += cur_span
        c >>= 1
        if c > 0:
            cur |= cur << cur_span
            cur_span *= 2
    return acc


def comb_mask(P: int, w: int, count: int) -> int:
    if count == 0 or w == 0:
        return 0
    return rep_unit(P, count) * ((1 << w) - 1)


def parity_mask_even(k_bits: int, valid_par: int) -> int:
    m = 1 if valid_par == 0 else 0
    if k_bits == 0:
        return m
    span = 1
    for _ in range(k_bits - 1):
        comp = ((1 << span) - 1) ^ m
        m = m | (comp << span)
        span *= 2
    return m


def pascal_rows(d: int) -> List[List[int]]:
    rows = [[1]]
    for _ in range(d):
        prev = rows[-1]
        nxt = [prev[0]] + [prev[i] + prev[i + 1] for i in range(len(prev) - 1)] + [1]
        rows.append(nxt)
    return rows


def build_pack_steps(nb: int, W: int, stride: int) -> List[Tuple[int, int, int]]:
    steps: List[Tuple[int, int, int]] = []
    cur_nb, cur_w, cur_s = nb, W, stride
    for _ in range(32):
        if cur_nb <= 1 or cur_w == cur_s:
            break
        gap = cur_s - cur_w
        n_even = (cur_nb + 1) // 2
        n_odd = cur_nb // 2
        m_even = comb_mask(2 * cur_s, cur_w, n_even)
        m_odd_target = comb_mask(2 * cur_s, cur_w, n_odd) << cur_w
        steps.append((gap, m_even, m_odd_target))
        cur_nb = (cur_nb + 1) // 2
        cur_w *= 2
        cur_s *= 2
    return steps


def apply_pack(steps: List[Tuple[int, int, int]], X: int) -> int:
    if X == 0:
        return 0
    x = X
    for gap, m_even, m_odd_target in steps:
        x = (x & m_even) | ((x >> gap) & m_odd_target)
    return x


def apply_unpack(rev_steps: List[Tuple[int, int, int]], X: int) -> int:
    if X == 0:
        return 0
    x = X
    for gap, m_even, m_odd_target in rev_steps:
        x = (x & m_even) | ((x & m_odd_target) << gap)
    return x


def build_periodic_pack(nb: int, W: int, stride: int, active_w: int, block_w: int, n_blocks: int) -> List[Tuple[int, int, int]]:
    if nb <= 1 or W == stride:
        return []
    rep_block = rep_unit(block_w, n_blocks)
    steps: List[Tuple[int, int, int]] = []
    cur_nb, cur_w, cur_s = nb, W, stride
    mask_act = (1 << active_w) - 1
    for _ in range(32):
        if cur_nb <= 1 or cur_w == cur_s:
            break
        gap = cur_s - cur_w
        n_even = (cur_nb + 1) // 2
        n_odd = cur_nb // 2
        m_e0 = comb_mask(2 * cur_s, cur_w, n_even) & mask_act
        m_o0 = (comb_mask(2 * cur_s, cur_w, n_odd) << cur_w) & ((1 << (active_w - gap)) - 1)
        steps.append((gap, rep_block * m_e0, rep_block * m_o0))
        cur_nb = (cur_nb + 1) // 2
        cur_w *= 2
        cur_s *= 2
    return steps


def build_stride_op(nb: int, s_in: int, s_out: int) -> Tuple[str, List[Tuple[int, int, int]]]:
    if s_out <= s_in:
        return ("pack", build_pack_steps(nb, s_out, s_in))
    return ("unpack", list(reversed(build_pack_steps(nb, s_in, s_out))))


def apply_stride(op: Tuple[str, List[Tuple[int, int, int]]], X: int) -> int:
    if X == 0:
        return 0
    kind, steps = op
    return apply_pack(steps, X) if kind == "pack" else apply_unpack(steps, X)


def build_swap_steps(d: int) -> List[Tuple[int, int, int, int]]:
    steps: List[Tuple[int, int, int, int]] = []
    w = 1
    p3_rem_div3 = 3 ** (d - 1) if d >= 1 else 0
    for _ in range(d):
        c0 = comb_mask(3 * w, w, p3_rem_div3)
        c1 = c0 << w
        c2 = c1 << w
        steps.append((w, c0, c1, c2))
        w *= 3
        p3_rem_div3 //= 3
    return steps


def comb_swap_213(steps: List[Tuple[int, int, int, int]], X: int) -> int:
    if X == 0:
        return 0
    x = X
    for w, c0, _c1, c2 in steps:
        x = ((x & c0) << w) | ((x >> w) & c0) | (x & c2)
    return x


def comb_swap_321(steps: List[Tuple[int, int, int, int]], X: int) -> int:
    """Swaps ternary digits 0 <-> 2 (corresponds to color permutation swapping 1 <-> 3, i.e., θ=1 <-> θ=3)."""
    if X == 0:
        return 0
    x = X
    for w, c0, c1, c2 in steps:
        x = ((x & c0) << (2 * w)) | (x & c1) | ((x & c2) >> (2 * w))
    return x


# ============================================================================
# 2. Noncrossing Matchings & Exact Catalan RREF Prefix Trie (`p = 1..7`)
# ============================================================================

def ncm(pts: List[int]) -> List[List[Tuple[int, int]]]:
    if not pts:
        return [[]]
    a = pts[0]
    rest = pts[1:]
    out: List[List[Tuple[int, int]]] = []
    for idx in range(0, len(rest), 2):
        b = rest[idx]
        pre = rest[:idx]
        suf = rest[idx + 1:]
        m1s = ncm(pre)
        m2s = ncm(suf)
        for m1 in m1s:
            for m2 in m2s:
                out.append([(a, b)] + m1 + m2)
    return out


def arc_regions(n: int, M: List[Tuple[int, int]]) -> List[int]:
    def same_face(i: int, j: int) -> bool:
        for s, t in M:
            if (s <= i < t) != (s <= j < t):
                return False
        return True

    reps: List[int] = []
    for k in range(n):
        if not any(same_face(r, k) for r in reps):
            reps.append(k)
    out: List[int] = []
    for j in range(n):
        for idx, r in enumerate(reps):
            if same_face(r, j):
                out.append(idx)
                break
    return out


def flip_cube_mask_list(p: int, lab: List[int], s: int) -> int:
    n = 2 * p

    def flips_arc(j: int) -> bool:
        g = lab[j]
        return (g != 0) and bool((s >> (g - 1)) & 1)

    acc = 0
    for m in range(n - 1):
        if flips_arc((m + n - 1) % n) != flips_arc(m):
            acc |= 1 << m
    return acc


def nat_to_bits(x: int) -> List[int]:
    out: List[int] = []
    idx = 0
    while x > 0:
        if x & 1:
            out.append(idx)
        x >>= 1
        idx += 1
    return out


def build_witness_path(p: int, lab: List[int]) -> List[Tuple[int, ...]]:
    basis: List[Tuple[int, int]] = []
    for b0 in range(p):
        s = 1 << b0
        g = flip_cube_mask_list(p, lab, s)
        s_cur = s
        for b, sb in basis:
            lsb = b & -b
            if g & lsb:
                g ^= b
                s_cur ^= sb
        if g != 0:
            lsb_g = g & -g
            basis = [
                (b ^ g, sb ^ s_cur) if (b & lsb_g) else (b, sb)
                for b, sb in basis
            ]
            basis.append((g, s_cur))
    basis.sort(key=lambda pair: (pair[0] & -pair[0]))
    return [tuple(nat_to_bits(g)) for g, _ in basis]


@dataclass
class TrieNode2:
    bits: Tuple[int, ...]
    is_leaf: bool
    children: List["TrieNode2"]


@dataclass
class TrieNode3:
    shifts: List[Tuple[int, int]]
    is_leaf: bool
    children: List["TrieNode3"]


_STATIC_TRIE2_CACHE: Dict[int, List[TrieNode2]] = {}


def get_static_trie2(p: int) -> List[TrieNode2]:
    if p in _STATIC_TRIE2_CACHE:
        return _STATIC_TRIE2_CACHE[p]
    if p < 1 or p > 7:
        return []
    matchings = ncm(list(range(2 * p)))
    root_children: List[TrieNode2] = []

    def insert_path(nodes: List[TrieNode2], path: List[Tuple[int, ...]], depth: int) -> None:
        step = path[depth]
        is_last = depth == len(path) - 1
        for nd in nodes:
            if nd.bits == step:
                if is_last:
                    nd.is_leaf = True
                else:
                    insert_path(nd.children, path, depth + 1)
                return
        nd_new = TrieNode2(bits=step, is_leaf=is_last, children=[])
        nodes.append(nd_new)
        if not is_last:
            insert_path(nd_new.children, path, depth + 1)

    for M in matchings:
        lab = arc_regions(2 * p, M)
        path = build_witness_path(p, lab)
        insert_path(root_children, path, 0)

    _STATIC_TRIE2_CACHE[p] = root_children
    return root_children


def compile_trie_nodes(mb_list: List[int], nodes: List[TrieNode2]) -> List[TrieNode3]:
    out: List[TrieNode3] = []
    for nd in nodes:
        shifts = [(1 << b, mb_list[b]) for b in nd.bits]
        out.append(TrieNode3(shifts=shifts, is_leaf=nd.is_leaf, children=compile_trie_nodes(mb_list, nd.children)))
    return out


def eval_trie_node3(X: int, surv: int, node: TrieNode3) -> int:
    y = X
    for bw, mb in node.shifts:
        y = ((y & mb) << bw) | ((y >> bw) & mb)
    x_next = X & y
    if x_next == 0:
        return surv
    s1 = (surv | x_next) if node.is_leaf else surv
    for ch in node.children:
        s1 = eval_trie_node3(x_next, s1, ch)
    return s1


def eval_trie3(U: int, trie: List[TrieNode3]) -> int:
    if U == 0:
        return 0
    surv = 0
    for nd in trie:
        surv = eval_trie_node3(U, surv, nd)
    return surv


# ============================================================================
# 3. `FastCtx` Pascal-Comb + 2-Cone Kempe Engine
# ============================================================================

@dataclass
class ExLayer:
    k_ex: int
    half_w: int
    p_all: int
    q_all: int
    pack_ex: List[Tuple[int, int, int]]
    unpack_ex: List[Tuple[int, int, int]]
    trie_ex: List[TrieNode3]


@dataclass
class PLayer:
    k_in: int
    trie_in: List[TrieNode3]
    ex_opt: Optional[ExLayer]


@dataclass
class FwdRowS:
    bw: int
    k_shift: int
    w_prev0: int
    ms1: int
    m_lo3: int
    m_hi3: int
    unpack_ck3: List[Tuple[int, int, int]]
    stride1: Tuple[str, List[Tuple[int, int, int]]]
    stride23: Tuple[str, List[Tuple[int, int, int]]]


@dataclass
class InvBuildS:
    bw: int
    k_shift: int
    w_prev0: int
    mk0: int
    mk1: int
    m_even3: int
    m_odd3: int
    pack_ck3: List[Tuple[int, int, int]]
    stride1: Tuple[str, List[Tuple[int, int, int]]]
    stride23: Tuple[str, List[Tuple[int, int, int]]]


@dataclass
class FastCtx:
    r: int
    d: int
    cm: List[List[int]]
    prop: int
    swap_steps: List[Tuple[int, int, int, int]]
    p_layers: List[PLayer]
    fwd_s: List[List[FwdRowS]]
    inv_s: List[List[InvBuildS]]


_FAST_CTX_CACHE: Dict[int, FastCtx] = {}


def build_col_masks(r: int) -> List[List[int]]:
    cm: List[List[int]] = [[1, 0, 0, 0]]
    w = 1
    for _ in range(r - 1):
        prev = cm[0]
        new_t: List[int] = []
        for target_c in range(4):
            acc = 0
            for s in (1, 2, 3):
                src = prev[target_c ^ s]
                acc |= src << ((s - 1) * w)
            new_t.append(acc)
        cm = [new_t] + [[mm | (mm << w) | (mm << (2 * w)) for mm in row] for row in cm]
        w *= 3
    cm.reverse()
    return cm


def build_fast_ctx(r: int) -> FastCtx:
    if r in _FAST_CTX_CACHE:
        return _FAST_CTX_CACHE[r]
    d = r - 1
    prows = pascal_rows(d)
    c_last = prows[d]
    cm = build_col_masks(r)
    last_cm = cm[r - 1]
    prop = last_cm[1] | last_cm[2] | last_cm[3]
    swap_steps = build_swap_steps(d)

    p_layers: List[PLayer] = []
    for p0 in range(r // 2):
        p = p0 + 1
        k_bits = 2 * p - 1
        k_in = 2 * p - 1
        n_in = c_last[k_in] if k_in < len(c_last) else 0
        mb_in = [comb_mask(2 * (1 << b), 1 << b, n_in << (k_bits - 1 - b)) for b in range(k_bits)]
        trie_in = compile_trie_nodes(mb_in, get_static_trie2(p))
        k_ex = 2 * p
        ex_opt: Optional[ExLayer] = None
        if k_ex <= d:
            n_ex = c_last[k_ex] if k_ex < len(c_last) else 0
            n1 = d - k_ex
            valid_par = 1 - (n1 % 2)
            pm = parity_mask_even(k_ex, valid_par)
            half_w = 1 << (k_ex - 1)
            full_w = 1 << k_ex
            qm = ((1 << half_w) - 1) ^ pm
            ru = rep_unit(full_w, n_ex)
            p_all = ru * pm
            q_all = ru * qm
            pack_ex = build_pack_steps(n_ex, half_w, full_w)
            mb_ex = [comb_mask(2 * (1 << b), 1 << b, n_ex << (k_bits - 1 - b)) for b in range(k_bits)]
            trie_ex = compile_trie_nodes(mb_ex, get_static_trie2(p))
            ex_opt = ExLayer(k_ex, half_w, p_all, q_all, pack_ex, list(reversed(pack_ex)), trie_ex)
        p_layers.append(PLayer(k_in, trie_in, ex_opt))

    fwd_s: List[List[FwdRowS]] = []
    for t in range(d):
        p3_rem = 3 ** (d - 1 - t)
        ck_row = prows[t]
        next_row = prows[t + 1]
        rows: List[FwdRowS] = []
        for k in range(t + 1):
            ck = ck_row[k]
            k_shift = 1 << k
            bw = k_shift * ck
            s_in = 3 * bw
            w_cur_tot = (next_row[k] if k < len(next_row) else 0) << k
            w_next_tot = (next_row[k + 1] if k + 1 < len(next_row) else 0) << (k + 1)
            w_next0 = (ck_row[k + 1] if k + 1 < len(ck_row) else 0) << (k + 1)
            ms1 = comb_mask(s_in, bw, p3_rem)
            m_lo3 = ms1
            m_hi3 = m_lo3 << bw
            unpack_ck3 = list(reversed(build_periodic_pack(ck, k_shift, 2 * k_shift, 2 * bw, s_in, p3_rem)))
            stride1 = build_stride_op(p3_rem, s_in, w_cur_tot)
            stride23 = build_stride_op(p3_rem, s_in, w_next_tot)
            rows.append(FwdRowS(bw, k_shift, w_next0, ms1, m_lo3, m_hi3, unpack_ck3, stride1, stride23))
        fwd_s.append(rows)

    inv_s: List[List[InvBuildS]] = []
    for idx in range(d):
        t = d - 1 - idx
        p3_rem = 3 ** idx
        prev_c = prows[t]
        next_c = prows[t + 1]
        builds: List[InvBuildS] = []
        for k in range(t + 1):
            ck = prev_c[k]
            k_shift = 1 << k
            bw = k_shift * ck
            s_out = 3 * bw
            w_cur_tot = (next_c[k] if k < len(next_c) else 0) << k
            w_next_tot = (next_c[k + 1] if k + 1 < len(next_c) else 0) << (k + 1)
            w_next0 = (prev_c[k + 1] if k + 1 < len(prev_c) else 0) << (k + 1)
            mk0 = comb_mask(w_cur_tot, bw, p3_rem)
            mk1 = comb_mask(w_next_tot, 2 * bw, p3_rem) << w_next0
            m_e0 = comb_mask(2 * k_shift, k_shift, ck) & ((1 << (2 * bw)) - 1)
            m_even3 = rep_unit(s_out, p3_rem) * m_e0
            m_odd3 = m_even3 << k_shift
            pack_ck3 = build_periodic_pack(ck, k_shift, 2 * k_shift, 2 * bw, s_out, p3_rem)
            stride1 = build_stride_op(p3_rem, w_cur_tot, s_out)
            stride23 = build_stride_op(p3_rem, w_next_tot, s_out)
            builds.append(InvBuildS(bw, k_shift, w_next0, mk0, mk1, m_even3, m_odd3, pack_ck3, stride1, stride23))
        inv_s.append(builds)

    fctx = FastCtx(r, d, cm, prop, swap_steps, p_layers, fwd_s, inv_s)
    _FAST_CTX_CACHE[r] = fctx
    return fctx


def forward_pascal_fast(fctx: FastCtx, B: int) -> List[int]:
    A = [B]
    for rows in fctx.fwd_s:
        if not rows or not A:
            return []
        nxt_A: List[int] = []
        prev_ys = 0
        for idx, (row, ak) in enumerate(zip(rows, A)):
            if ak == 0:
                x1s, ys = 0, 0
            else:
                x1s = apply_stride(row.stride1, ak & row.ms1)
                ak_shift = ak >> row.bw
                if not row.unpack_ck3:
                    y_loc = ak_shift & (row.m_lo3 | row.m_hi3)
                else:
                    lo = ak_shift & row.m_lo3
                    hi = (ak_shift & row.m_hi3) >> row.bw
                    y_loc = apply_unpack(row.unpack_ck3, lo) | (apply_unpack(row.unpack_ck3, hi) << row.k_shift)
                ys = apply_stride(row.stride23, y_loc) << row.w_prev0
            if idx == 0:
                nxt_A.append(x1s)
            else:
                nxt_A.append(x1s | prev_ys)
            prev_ys = ys
        nxt_A.append(prev_ys)
        A = nxt_A
    return A


def inverse_pascal_fast(fctx: FastCtx, A: List[int]) -> int:
    cur = A
    for builds in fctx.inv_s:
        nxt: List[int] = []
        for idx, bd in enumerate(builds):
            a_cur = cur[idx]
            a_next = cur[idx + 1]
            x1s = apply_stride(bd.stride1, a_cur & bd.mk0)
            ys = apply_stride(bd.stride23, (a_next & bd.mk1) >> bd.w_prev0)
            if not bd.pack_ck3:
                p23 = ys
            else:
                lo = apply_pack(bd.pack_ck3, ys & bd.m_even3)
                hi = apply_pack(bd.pack_ck3, (ys & bd.m_odd3) >> bd.k_shift)
                p23 = lo | (hi << bd.bw)
            nxt.append(x1s | (p23 << bd.bw))
        cur = nxt
    return cur[0] if cur else 0


def eval_ex_layer(ex: ExLayer, ak: int) -> int:
    if ak == 0:
        return 0
    u_ex = (ak & ex.p_all) | ((ak >> ex.half_w) & ex.q_all)
    u_ex_packed = apply_pack(ex.pack_ex, u_ex)
    s_ex_packed = eval_trie3(u_ex_packed, ex.trie_ex)
    s_ex_unpacked = apply_unpack(ex.unpack_ex, s_ex_packed)
    return (s_ex_unpacked & ex.p_all) | ((s_ex_unpacked & ex.q_all) << ex.half_w)


def one_theta_fast(fctx: FastCtx, B: int) -> int:
    A = forward_pascal_fast(fctx, B)
    if not A:
        return 0
    out_tail: List[int] = []
    pos = 1
    for layer in fctx.p_layers:
        if pos >= len(A):
            break
        s_in = eval_trie3(A[pos], layer.trie_in)
        out_tail.append(s_in)
        pos += 1
        if layer.ex_opt is not None and pos < len(A):
            out_tail.append(eval_ex_layer(layer.ex_opt, A[pos]))
            pos += 1
    return inverse_pascal_fast(fctx, [A[0]] + out_tail)


def kempe_step_fast(fctx: FastCtx, B: int) -> int:
    """Exact 2-cone Kempe step (`θ ∈ {1, 2}` only, `w₃ ≡ 0`)."""
    s1 = one_theta_fast(fctx, B)
    s2 = comb_swap_213(fctx.swap_steps, s1)
    return B & s1 & s2


def kempe_step_3cone(fctx: FastCtx, B: int) -> int:
    """Classical 3-cone Kempe step (`θ ∈ {1, 2, 3}`)."""
    s1 = one_theta_fast(fctx, B)
    s2 = comb_swap_213(fctx.swap_steps, s1)
    b3 = comb_swap_321(fctx.swap_steps, B)
    s3 = comb_swap_321(fctx.swap_steps, one_theta_fast(fctx, b3))
    return B & s1 & s2 & s3


def run_kempe_loop_fast(fctx: FastCtx, target: int, fuel: int, B: int) -> bool:
    cur = B
    for _ in range(fuel):
        if (cur & target) == 0:
            return True
        nxt = kempe_step_fast(fctx, cur)
        if nxt == cur:
            return False
        cur = nxt
    return (cur & target) == 0


# ============================================================================
# 4. Configuration Spec & Unified `SingleRuleK3.K3Prog` Synthesizer/Evaluator
# ============================================================================

@dataclass
class Conf:
    name: str
    r: int
    m: int
    ring_adj: List[List[int]]
    int_adj: List[List[int]]


def pack_e(u: int, v: int) -> int:
    return (u << 12) + v


def pack_e_ord(u: int, v: int) -> int:
    return pack_e(u, v) if u <= v else pack_e(v, u)


def edge_u(e: int) -> int:
    return e >> 12


def edge_v(e: int) -> int:
    return e & 4095


def pack_t(a: int, b: int, c: int) -> int:
    return (((a << 12) + b) << 12) + c


def tri_a(t: int) -> int:
    return t >> 24


def tri_b(t: int) -> int:
    return (t >> 12) & 4095


def tri_c(t: int) -> int:
    return t & 4095


def tri_ab(t: int) -> int:
    return t >> 12


def tri_bc(t: int) -> int:
    return t & 16777215


def tri_ac(t: int) -> int:
    return ((t >> 24) << 12) + (t & 4095)


# K3Prog op representation: ("seed", u, v, w) | ("glue", a, b, w) | ("forget", h)
K3Op = Tuple[str, ...]


def synth_min_fill_ops(
    r: int,
    int_verts: List[int],
    req_edges: List[int],
    opt_ring_edges: List[int],
    eq_ring_pairs: List[int],
) -> List[K3Op]:
    avail_edges = sorted(set(opt_ring_edges) | set(req_edges))
    fwd: Dict[int, List[int]] = {}
    for e in avail_edges:
        fwd.setdefault(edge_u(e), []).append(edge_v(e))

    tris: List[int] = []
    for e in avail_edges:
        u, v = edge_u(e), edge_v(e)
        nu = fwd.get(u, [])
        nv_set = set(fwd.get(v, []))
        common = [w for w in nu if w in nv_set]
        # Notice appendTrisForEdge reverses common onto acc, then buildTrisLoop reverses acc -> preserves common order!
        for w in common:
            tris.append(pack_t(u, v, w))

    uncov = set(req_edges)
    sel_rev: List[int] = []
    ivs_rev: List[int] = list(reversed(int_verts))
    spoke_k = 0
    for e in req_edges:
        if e not in uncov:
            continue
        best_sc = 0
        best_tri = 0
        for t in tris:
            ab, bc, ac = tri_ab(t), tri_bc(t), tri_ac(t)
            if e == ab or e == bc or e == ac:
                sc = (1 if ab in uncov else 0) + (1 if bc in uncov else 0) + (1 if ac in uncov else 0)
                if sc > best_sc:
                    best_sc = sc
                    best_tri = t
                    if sc == 3:
                        break
        if best_sc > 0:
            uncov.discard(tri_ab(best_tri))
            uncov.discard(tri_bc(best_tri))
            uncov.discard(tri_ac(best_tri))
            sel_rev.append(best_tri)
        else:
            z = 1000 + spoke_k
            spoke_k += 1
            t = pack_t(edge_u(e), edge_v(e), z)
            uncov.discard(e)
            sel_rev.append(t)
            ivs_rev.append(z)

    eq_k = 0
    for st in eq_ring_pairs:
        s, t_v = edge_u(st), edge_v(st)
        z1 = 2000 + 3 * eq_k
        z2 = z1 + 1
        z3 = z1 + 2
        eq_k += 1
        # Lean: packT t z2 z3 :: packT t z1 z2 :: packT s z2 z3 :: packT s z1 z2 :: packT z1 z2 z3 :: selRev
        sel_rev.extend([
            pack_t(z1, z2, z3),
            pack_t(s, z1, z2),
            pack_t(s, z2, z3),
            pack_t(t_v, z1, z2),
            pack_t(t_v, z2, z3),
        ])
        ivs_rev.extend([z1, z2, z3])

    sel_tris = list(reversed(sel_rev))
    all_int_verts = list(reversed(ivs_rev))

    ig: Dict[int, set] = {v: set() for v in all_int_verts}
    ig_order = list(all_int_verts)
    for t in sel_tris:
        a, b, c = tri_a(t), tri_b(t), tri_c(t)
        if a >= r and b >= r and a != b and a in ig and b in ig:
            ig[a].add(b)
            ig[b].add(a)
        if b >= r and c >= r and b != c and b in ig and c in ig:
            ig[b].add(c)
            ig[c].add(b)
        if a >= r and c >= r and a != c and a in ig and c in ig:
            ig[a].add(c)
            ig[c].add(a)

    elim_order: List[int] = []
    rem_verts = list(ig_order)
    while rem_verts:
        best_key: Optional[int] = None
        best_v = rem_verts[0]
        for v in rem_verts:
            nb = sorted(ig[v])
            deg = len(nb)
            fill = 0
            if deg > 1:
                for i_nb in range(deg):
                    adj_x = ig[nb[i_nb]]
                    for j_nb in range(i_nb + 1, deg):
                        if nb[j_nb] not in adj_x:
                            fill += 1
            key = pack_t(fill, deg, v)
            if best_key is None or key < best_key:
                best_key = key
                best_v = v
        nb_best = list(ig[best_v])
        for i_nb in range(len(nb_best)):
            x = nb_best[i_nb]
            ig[x].discard(best_v)
            for j_nb in range(i_nb + 1, len(nb_best)):
                y = nb_best[j_nb]
                ig[x].add(y)
                ig[y].add(x)
        del ig[best_v]
        rem_verts.remove(best_v)
        elim_order.append(best_v)

    ring_tris = [t for t in sel_tris if tri_a(t) < r and tri_b(t) < r and tri_c(t) < r]
    unsched = [t for t in sel_tris if not (tri_a(t) < r and tri_b(t) < r and tri_c(t) < r)]

    prog: List[K3Op] = []
    for t in ring_tris:
        a, b, c = tri_a(t), tri_b(t), tri_c(t)
        prog.append(("seed", a, b, c) if not prog else ("glue", a, b, c))

    active: set = set()
    for v in elim_order:
        b0, b1, b2, b3, rest = [], [], [], [], []
        for t in unsched:
            a, b, c = tri_a(t), tri_b(t), tri_c(t)
            if v == a or v == b or v == c:
                na = (1 if (a >= r and a not in active) else 0) + \
                     (1 if (b >= r and b not in active) else 0) + \
                     (1 if (c >= r and c not in active) else 0)
                if na == 0:
                    b0.append(t)
                elif na == 1:
                    b1.append(t)
                elif na == 2:
                    b2.append(t)
                else:
                    b3.append(t)
            else:
                rest.append(t)
        inc = b0 + b1 + b2 + b3
        unsched = rest
        for t in inc:
            a, b, c = tri_a(t), tri_b(t), tri_c(t)
            prog.append(("seed", a, b, c) if not prog else ("glue", a, b, c))
            if a >= r:
                active.add(a)
            if b >= r:
                active.add(b)
            if c >= r:
                active.add(c)
        if v in active:
            if prog:
                prog.append(("forget", v))
            active.discard(v)

    return prog if prog else [("seed", 0, 0, 0)]


def synth_d_prog(cf: Conf) -> List[K3Op]:
    r = cf.r
    req: set = set()
    for a, row in enumerate(cf.ring_adj):
        ra = r + a
        for t in row:
            req.add(pack_e_ord(t, ra))
    for a, row in enumerate(cf.int_adj):
        ra = r + a
        for b in row:
            if b > a:
                req.add(pack_e(ra, r + b))
    opt_re = sorted({pack_e_ord(t, (t + 1) % r) for t in range(r) if t != (t + 1) % r})
    int_verts = list(range(r, r + cf.m))
    return synth_min_fill_ops(r, int_verts, sorted(req), opt_re, [])


def build_c_rep(r: int, m: int, eq_r: Sequence[Tuple[int, int]], eq_i: Sequence[Tuple[int, int]]) -> List[int]:
    rep = list(range(r + m))

    def merge(u: int, v: int) -> None:
        ru, rv = rep[u], rep[v]
        if ru == rv:
            return
        lo, hi = (ru, rv) if ru < rv else (rv, ru)
        for idx in range(len(rep)):
            if rep[idx] == hi:
                rep[idx] = lo

    for t, a in eq_r:
        if t < r and a < m:
            merge(t, r + a)
    for b, a in eq_i:
        if b < m and a < m:
            merge(r + b, r + a)
    return rep


def synth_c_prog(cf: Conf, eq_r: Sequence[Tuple[int, int]], eq_i: Sequence[Tuple[int, int]]) -> List[K3Op]:
    r = cf.r
    rep = build_c_rep(r, cf.m, eq_r, eq_i)
    eq_ring_pairs = [pack_e(rep[t], t) for t in range(r) if rep[t] != t]
    int_reps = sorted({rep[r + a] for a in range(cf.m) if rep[r + a] >= r})
    eq_r_set = set(eq_r)
    eq_i_sym = set(eq_i) | {(b, a) for a, b in eq_i}
    req: set = set()
    for a, row in enumerate(cf.ring_adj):
        ra = rep[r + a]
        for t in row:
            if (t, a) not in eq_r_set:
                req.add(pack_e_ord(rep[t], ra))
    for a, row in enumerate(cf.int_adj):
        ra = rep[r + a]
        for b in row:
            if b > a and (a, b) not in eq_i_sym:
                req.add(pack_e_ord(ra, rep[r + b]))
    opt_re = sorted({pack_e_ord(rep[t], rep[(t + 1) % r]) for t in range(r) if rep[t] != rep[(t + 1) % r]})
    return synth_min_fill_ops(r, int_reps, sorted(req), opt_re, eq_ring_pairs)


def eval_k3_prog_mask(fctx: FastCtx, prog: List[K3Op]) -> int:
    cm = fctx.cm
    r = fctx.r
    fvars: List[int] = []
    rows: Dict[int, int] = {}

    pos_map: Dict[int, int] = {}
    cm_comp = [[fctx.prop ^ cm[z][c] for c in range(4)] for z in range(r)]

    def expand_var(x: int) -> None:
        nonlocal rows
        if x < r or x in pos_map:
            return
        sh = 2 * len(fvars)
        pos_map[x] = len(fvars)
        fvars.append(x)
        new_rows: Dict[int, int] = {}
        for c, m in rows.items():
            if m != 0:
                new_rows[c] = m
                new_rows[c | (1 << sh)] = m
                new_rows[c | (2 << sh)] = m
                new_rows[c | (3 << sh)] = m
        rows = new_rows

    def restrict_neq(x: int, y: int, code: int, m: int) -> int:
        if x >= r and y >= r:
            cx = ((code >> (2 * pos_map[x])) & 3) if x in pos_map else 0
            cy = ((code >> (2 * pos_map[y])) & 3) if y in pos_map else 0
            return m if cx != cy else 0
        if x < r and y >= r:
            cy = ((code >> (2 * pos_map[y])) & 3) if y in pos_map else 0
            return m & cm_comp[x][cy]
        if x >= r and y < r:
            cx = ((code >> (2 * pos_map[x])) & 3) if x in pos_map else 0
            return m & cm_comp[y][cx]
        cm_x = cm[x]
        cm_yc = cm_comp[y]
        return m & ((cm_x[0] & cm_yc[0]) | (cm_x[1] & cm_yc[1]) | (cm_x[2] & cm_yc[2]) | (cm_x[3] & cm_yc[3]))

    def apply_tri(u: int, v: int, w: int) -> None:
        nonlocal rows
        expand_var(w)
        expand_var(v)
        expand_var(u)
        new_rows: Dict[int, int] = {}
        for code, m in rows.items():
            m1 = restrict_neq(u, v, code, m)
            if m1 == 0:
                continue
            m2 = restrict_neq(v, w, code, m1)
            if m2 == 0:
                continue
            m3 = restrict_neq(u, w, code, m2)
            if m3 != 0:
                new_rows[code] = m3
        rows = new_rows

    for op in prog:
        kind = op[0]
        if kind == "seed":
            _, u, v, w = op
            fvars = []
            pos_map = {}
            rows = {0: fctx.prop}
            apply_tri(int(u), int(v), int(w))
        elif kind == "glue":
            _, a, b, w = op
            apply_tri(int(a), int(b), int(w))
        elif kind == "forget":
            _, h = op
            h_int = int(h)
            if h_int in pos_map:
                pos = pos_map[h_int]
                fvars.pop(pos)
                pos_map = {v_id: i_v for i_v, v_id in enumerate(fvars)}
                lo_mask = (1 << (2 * pos)) - 1
                hi_shift = 2 * (pos + 1)
                lo_shift = 2 * pos
                proj: Dict[int, int] = {}
                for code, m in rows.items():
                    if m == 0:
                        continue
                    nc = (code & lo_mask) | ((code >> hi_shift) << lo_shift)
                    proj[nc] = proj.get(nc, 0) | m
                rows = proj

    if fvars:
        return 0
    return rows.get(0, 0)


# ============================================================================
# 5. Pure Structural Checkers & Top-Level `checkPureDCert` / `checkPureCCert`
# ============================================================================

def build_lbl(r: int, m: int, eq_r: Sequence[Tuple[int, int]], eq_i: Sequence[Tuple[int, int]]) -> List[int]:
    n = m + r
    parent = list(range(n))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a: int, b: int) -> None:
        ra, rb = find(a), find(b)
        if ra == rb:
            return
        if ra < rb:
            parent[rb] = ra
        else:
            parent[ra] = rb

    for t, a in eq_r:
        union(a, m + t)
    for a, b in eq_i:
        union(a, b)

    seen: Dict[int, int] = {}
    out: List[int] = []
    nxt = 0
    for x in range(n):
        rt = find(x)
        if rt not in seen:
            seen[rt] = nxt
            nxt += 1
        out.append(seen[rt])
    return out


def check_conf_shape(cf: Conf) -> bool:
    return (
        0 < cf.m < 500
        and 2 <= cf.r <= 14
        and len(cf.ring_adj) == cf.m
        and len(cf.int_adj) == cf.m
        and all(0 <= t < cf.r for row in cf.ring_adj for t in row)
        and all(0 <= b < cf.m for row in cf.int_adj for b in row)
    )


def pure_check_sym(cf: Conf) -> bool:
    adj_sets = [set(row) for row in cf.int_adj]
    for a in range(cf.m):
        for b in adj_sets[a]:
            if a not in adj_sets[b]:
                return False
    return True


def pure_check_loop(cf: Conf) -> bool:
    return all(a not in cf.int_adj[a] for a in range(cf.m))


def pure_admissible_xm(
    cf: Conf,
    eq_r: Sequence[Tuple[int, int]],
    eq_i: Sequence[Tuple[int, int]],
    lbl: Sequence[int],
) -> bool:
    if not (1 <= len(eq_r) + len(eq_i) <= 4):
        return False
    if len(lbl) != cf.m + cf.r:
        return False
    for t, a in eq_r:
        if not (0 <= a < cf.m and t in cf.ring_adj[a]):
            return False
    for b, a in eq_i:
        if not (0 <= a < cf.m and 0 <= b < cf.m and b in cf.int_adj[a]):
            return False
    eq_r_set = set(eq_r)
    eq_i_sym = set(eq_i) | {(a, b) for b, a in eq_i}
    for a in range(cf.m):
        for t in cf.ring_adj[a]:
            if not (0 <= t < cf.r):
                return False
            if (t, a) in eq_r_set:
                if lbl[a] != lbl[cf.m + t]:
                    return False
            else:
                if lbl[a] == lbl[cf.m + t]:
                    return False
        for b in cf.int_adj[a]:
            if not (0 <= b < cf.m):
                return False
            if (b, a) in eq_i_sym:
                if lbl[a] != lbl[b]:
                    return False
            else:
                if lbl[a] == lbl[b]:
                    return False
    return True


def triangles_of_prog(prog: List[K3Op]) -> List[Tuple[int, int, int]]:
    return [(int(op[1]), int(op[2]), int(op[3])) for op in prog if op[0] in ("seed", "glue")]


def wf_prog(r: int, prog: List[K3Op]) -> bool:
    bound: set = set()
    for op in prog:
        if op[0] == "seed":
            continue
        elif op[0] == "glue":
            _, a, b, w = op
            if a in bound or b in bound or w in bound:
                return False
        elif op[0] == "forget":
            _, h = op
            if h < r or h in bound:
                return False
            bound.add(h)
    return True


def check_d_prog(cf: Conf, prog: List[K3Op]) -> bool:
    if not wf_prog(cf.r, prog):
        return False
    tri_edges: set = set()
    for a, b, c in triangles_of_prog(prog):
        tri_edges.add((min(a, b), max(a, b)))
        tri_edges.add((min(b, c), max(b, c)))
        tri_edges.add((min(a, c), max(a, c)))
    for a in range(cf.m):
        ra = cf.r + a
        for t in cf.ring_adj[a]:
            if (min(t, ra), max(t, ra)) not in tri_edges:
                return False
        for b in cf.int_adj[a]:
            rb = cf.r + b
            if (min(ra, rb), max(ra, rb)) not in tri_edges:
                return False
    return True


def check_c_prog(cf: Conf, eq_r: Sequence[Tuple[int, int]], eq_i: Sequence[Tuple[int, int]], prog: List[K3Op]) -> bool:
    r, m = cf.r, cf.m
    rep = build_c_rep(r, m, eq_r, eq_i)
    eq_r_set = set(eq_r)
    eq_i_sym = set(eq_i) | {(a, b) for b, a in eq_i}
    edges: set = set()
    for t in range(r):
        u, v = rep[t], rep[(t + 1) % r]
        edges.add((u, v))
        edges.add((v, u))
    for a in range(m):
        for t in cf.ring_adj[a]:
            if (t, a) not in eq_r_set:
                u, v = rep[t], rep[r + a]
                edges.add((u, v))
                edges.add((v, u))
    for a in range(m):
        for b in cf.int_adj[a]:
            if (b, a) not in eq_i_sym:
                u, v = rep[r + a], rep[r + b]
                edges.add((u, v))
                edges.add((v, u))

    # Check allForgottenGe & checkNoFreeGe
    free_ge: set = set()
    for op in prog:
        if op[0] in ("seed", "glue"):
            for z in op[1:]:
                if z >= r:
                    free_ge.add(z)
        elif op[0] == "forget":
            h = op[1]
            if h < r:
                return False
            free_ge.discard(h)
    if free_ge:
        return False

    tris = triangles_of_prog(prog)
    for x, y, w in tris:
        if x < r + m and y < r + m and w < r + m:
            if not ((x, y) in edges and (y, w) in edges and (x, w) in edges):
                return False
        elif x < r + m and y < r + m and 1000 <= w < 2000:
            if (x, y) not in edges:
                return False
            first_sp = next(((a, b) for a, b, c in tris if c == w), None)
            if first_sp != (x, y):
                return False
            if not all((a != w) and (b != w) and (c != w or (a == x and b == y)) for a, b, c in tris):
                return False
        elif 2000 <= x and (x - 2000) % 3 == 0 and y == x + 1 and w == x + 2:
            if not any(a < r and b == x and c == x + 1 for a, b, c in tris):
                return False
        elif x < r and 2000 <= y and (y - 2000) % 3 == 0 and w == y + 1:
            anch = next((a for a, b, c in tris if a < r and b == y and c == y + 1), None)
            if anch is None or rep[x] != rep[anch]:
                return False
        elif x < r and 2000 <= y and (y - 2000) % 3 == 1 and w == y + 1:
            anch = next((a for a, b, c in tris if a < r and b == y - 1 and c == y), None)
            if anch is None or rep[x] != rep[anch]:
                return False
        else:
            return False
    return True


def check_pure_d_cert(cf: Conf) -> bool:
    dprog = synth_d_prog(cf)
    if not (check_conf_shape(cf) and pure_check_sym(cf) and pure_check_loop(cf) and check_d_prog(cf, dprog)):
        return False
    fctx = build_fast_ctx(cf.r)
    init_g0 = eval_k3_prog_mask(fctx, dprog)
    init_b = fctx.prop & (fctx.prop ^ init_g0)
    return run_kempe_loop_fast(fctx, fctx.prop, 200, init_b)


def check_pure_c_cert(
    cf: Conf,
    eq_r: Sequence[Tuple[int, int]],
    eq_i: Sequence[Tuple[int, int]],
    lbl: Optional[Sequence[int]] = None,
) -> bool:
    if lbl is None:
        lbl = build_lbl(cf.r, cf.m, eq_r, eq_i)
    dprog = synth_d_prog(cf)
    cprog = synth_c_prog(cf, eq_r, eq_i)
    if not (
        check_conf_shape(cf)
        and pure_check_sym(cf)
        and pure_check_loop(cf)
        and pure_admissible_xm(cf, eq_r, eq_i, lbl)
        and check_d_prog(cf, dprog)
        and check_c_prog(cf, eq_r, eq_i, cprog)
    ):
        return False
    fctx = build_fast_ctx(cf.r)
    init_g0 = eval_k3_prog_mask(fctx, dprog)
    target = eval_k3_prog_mask(fctx, cprog)
    init_b = fctx.prop & (fctx.prop ^ init_g0)
    return run_kempe_loop_fast(fctx, target, 200, init_b)


# ============================================================================
# 6. Lean `GenericRotOccGlue` / `VerifiedRotPure633` Exact Rotation & C-Safety Checkers
# ============================================================================

def pure_check_rr(cf: Conf) -> bool:
    return all(0 <= t < cf.r for row in cf.ring_adj for t in row)


def rot_ok(cf: Conf, rot: Sequence[Sequence[Tuple[int, int]]]) -> bool:
    if len(rot) != cf.m:
        return False
    ring_sets = [set(row) for row in cf.ring_adj]
    int_sets = [set(row) for row in cf.int_adj]
    for a in range(cf.m):
        ra = rot[a]
        ga = len(ra)
        if ga == 0:
            return False
        # Every listed int neighbor appears as (0, b), every listed ring neighbor appears as (1, t)
        for b in cf.int_adj[a]:
            if (0, b) not in ra:
                return False
        for t in cf.ring_adj[a]:
            if not (0 <= t < cf.r) or (1, t) not in ra:
                return False
        # Every slot in rot[a] is listed & distinct
        if len(set(ra)) != ga:
            return False
        for kd, vl in ra:
            if kd == 0:
                if vl not in int_sets[a]:
                    return False
            elif kd == 1:
                if vl not in ring_sets[a]:
                    return False
            else:
                return False
        # slotTri: if ra[(k+1)%ga] == (0, b) and ra[k] == (1, p), then p in ring_sets[b]
        for k in range(ga):
            kd_nxt, vl_nxt = ra[(k + 1) % ga]
            kd_cur, vl_cur = ra[k]
            if kd_nxt == 0 and kd_cur == 1:
                if vl_cur not in ring_sets[vl_nxt]:
                    return False
    return True


def _find_ring_edge(cf: Conf, rot: Sequence[Sequence[Tuple[int, int]]], t: int) -> Optional[Tuple[int, int]]:
    t1 = (t + 1) % cf.r
    for a in range(cf.m):
        ra = rot[a]
        ga = len(ra)
        for k in range(ga):
            if ra[k] == (1, t) and ra[(k + 1) % ga] == (1, t1):
                return (a, k)
    return None


def _trace_fan(
    rot: Sequence[Sequence[Tuple[int, int]]],
    v_ring: int,
    target_ring: int,
    cur: int,
    fuel: int,
) -> bool:
    for _ in range(fuel):
        ra = rot[cur]
        ga = len(ra)
        idx = -1
        for k in range(ga):
            if ra[k] == (1, v_ring):
                idx = k
                break
        if idx == -1:
            return False
        kd, vl = ra[(idx + 1) % ga]
        if kd == 1:
            return vl == target_ring
        cur = vl
    return False


def rot_full_ok(cf: Conf, rot: Sequence[Sequence[Tuple[int, int]]]) -> bool:
    """Bit-for-bit port of `GenericRotOccGlue.rotFullOK`."""
    if cf.r <= 0 or cf.m <= 0 or len(rot) != cf.m:
        return False
    if any(len(ra) == 0 for ra in rot):
        return False
    if not rot_ok(cf, rot):
        return False
    for t in range(cf.r):
        fe = _find_ring_edge(cf, rot, t)
        if fe is None:
            return False
        if not _trace_fan(rot, (t + 1) % cf.r, (t + 2) % cf.r, fe[0], cf.m + 1):
            return False
    return True


def _excl_b(cf: Conf, p: int, q: int, ring_sets: List[set]) -> bool:
    if q == (p + 1) % cf.r or p == (q + 1) % cf.r:
        return True
    for c in range(cf.m):
        if p in ring_sets[c]:
            if q in ring_sets[c]:
                return True
            for a in cf.int_adj[c]:
                if 0 <= a < cf.m and q in ring_sets[a]:
                    return True
    return False


def _cand_paths(cf: Conf, max_len: int) -> List[List[int]]:
    p_cur = [[c] for c in range(cf.m)]
    out: List[List[int]] = []
    for length in range(2, max_len + 1):
        p_nxt = [p + [x] for p in p_cur for x in cf.int_adj[p[-1]] if x not in p]
        out.extend(p_nxt)
        p_cur = p_nxt
    return out


def _cyc_cert_b(cf: Conf, p: int, q: int, path: List[int], j: int, ring_sets: List[set], int_sets: List[set], max_k: int) -> bool:
    k = len(path)
    if not (2 <= k <= max_k) or j + 1 >= k:
        return False
    if p not in ring_sets[path[0]] or q not in ring_sets[path[-1]]:
        return False
    uj, vj = path[j], path[j + 1]
    if ring_sets[uj] & ring_sets[vj]:
        return False
    pset = set(path)
    for e in cf.int_adj[uj]:
        if e in int_sets[vj]:
            if e in pset:
                return False
            if k >= max_k:
                if not any((0 <= f < cf.m and f not in pset) for f in cf.int_adj[e]):
                    return False
    return True


def coher_b(cf: Conf, eq_r: Sequence[Tuple[int, int]], lbl: Sequence[int]) -> bool:
    """Bit-for-bit port of `GenericRotOccGlue.coherB`."""
    touched = {t for t, _ in eq_r}
    if len(touched) <= 1:
        return True
    ring_sets = [set(row) for row in cf.ring_adj]
    int_sets = [set(row) for row in cf.int_adj]
    paths4: Optional[List[List[int]]] = None
    for s in touched:
        for t in touched:
            if lbl[cf.m + s] == lbl[cf.m + t]:
                continue
            if _excl_b(cf, s, t, ring_sets):
                continue
            if paths4 is None:
                paths4 = _cand_paths(cf, 4)
            if not any(_cyc_cert_b(cf, s, t, path, j, ring_sets, int_sets, 4) for path in paths4 for j in range(len(path) - 1)):
                return False
    return True


def fold_safe_x(
    cf: Conf,
    eq_r: Sequence[Tuple[int, int]],
    eq_i: Sequence[Tuple[int, int]],
    lbl: Sequence[int],
) -> bool:
    """Bit-for-bit port of `CGlue.foldSafeX`."""
    touched = {t for t, _ in eq_r}
    if not touched:
        return True
    eq_r_set = set(eq_r)
    eq_i_sym = set(eq_i) | {(a, b) for b, a in eq_i}
    ring_sets = [set(row) for row in cf.ring_adj]
    int_sets = [set(row) for row in cf.int_adj]
    paths4: Optional[List[List[int]]] = None

    def ok_pair(p: int, q: int) -> bool:
        nonlocal paths4
        if p == q or _excl_b(cf, p, q, ring_sets):
            return True
        if paths4 is None:
            paths4 = _cand_paths(cf, 4)
        return any(_cyc_cert_b(cf, p, q, path, j, ring_sets, int_sets, 4) for path in paths4 for j in range(len(path) - 1))

    for a in range(cf.m):
        la = lbl[a]
        for s in cf.ring_adj[a]:
            if (s, a) not in eq_r_set:
                for t in touched:
                    if lbl[cf.m + t] == la and not ok_pair(s, t):
                        return False
        for b in cf.int_adj[a]:
            if (b, a) not in eq_i_sym:
                lb = lbl[b]
                for t in touched:
                    if lbl[cf.m + t] == la:
                        for tp in touched:
                            if lbl[cf.m + tp] == lb and not ok_pair(t, tp):
                                return False
    return True


def chord_or_cyc_b(
    cf: Conf,
    eq_r: Sequence[Tuple[int, int]],
    lbl: Sequence[int],
    rot: Sequence[Sequence[Tuple[int, int]]],
) -> bool:
    """Bit-for-bit port of `GenericRotOccGlue.chordOrCycB`."""
    touched = {t for t, _ in eq_r}
    if len(touched) <= 1:
        return True
    ring_sets = [set(row) for row in cf.ring_adj]
    int_sets = [set(row) for row in cf.int_adj]
    paths3: Optional[List[List[int]]] = None

    def slot_safe(c: int, t: int, slot: Tuple[int, int]) -> bool:
        kd, vl = slot
        if kd == 0:
            return True
        return (vl != t) and (vl in ring_sets[c]) and (0 <= vl < cf.r)

    def chord_b_pair(s: int, t: int) -> bool:
        for c in range(cf.m):
            if t in ring_sets[c]:
                rc = rot[c]
                gc = len(rc)
                for j in range(gc):
                    if rc[j] == (1, s) and slot_safe(c, t, rc[(j + 1) % gc]) and slot_safe(c, t, rc[(j - 1) % gc]):
                        return True
        return False

    for s in touched:
        for t in touched:
            if s == t or lbl[cf.m + s] != lbl[cf.m + t]:
                continue
            if chord_b_pair(s, t):
                continue
            if paths3 is None:
                paths3 = _cand_paths(cf, 3)
            if not any(_cyc_cert_b(cf, s, t, path, j, ring_sets, int_sets, 3) for path in paths3 for j in range(len(path) - 1)):
                return False
    return True


def check_c_rot(
    cf: Conf,
    eq_r: Sequence[Tuple[int, int]],
    eq_i: Sequence[Tuple[int, int]],
    lbl: Sequence[int],
    rot: Sequence[Sequence[Tuple[int, int]]],
) -> bool:
    """Bit-for-bit port of `VerifiedRotPure633.checkCRot`."""
    return (
        rot_full_ok(cf, rot)
        and coher_b(cf, eq_r, lbl)
        and fold_safe_x(cf, eq_r, eq_i, lbl)
        and chord_or_cyc_b(cf, eq_r, lbl, rot)
    )


def kempe_fixpoint_2cone(fctx: FastCtx, init_b: int, fuel: int = 200) -> int:
    cur = init_b
    for _ in range(fuel):
        if cur == 0:
            return 0
        nxt = kempe_step_fast(fctx, cur)
        if nxt == cur:
            return cur
        cur = nxt
    return cur


def find_pure_d_or_c_cert(
    cf: Conf,
    rot: Sequence[Sequence[Tuple[int, int]]],
    max_x: int = 4,
) -> Optional[Tuple[str, Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]]]]:
    """
    Tests exact Lean-kernel-grade 2-cone reducibility (`D` or `C` with `1 <= |X| <= max_x`):
      - Returns `("D", None)` iff `rot_full_ok(cf, rot) and check_pure_d_cert(cf)`
      - Returns `("C", (eq_r, eq_i))` iff `check_c_rot(cf, eq_r, eq_i, lbl, rot) and check_pure_c_cert(cf, eq_r, eq_i, lbl)`
      - Returns `None` otherwise.
    Computes the 2-cone Kempe closure `B_fix` ONCE per `cf` and only tests C-contractions if `B_fix != 0`!
    """
    if not (check_conf_shape(cf) and pure_check_sym(cf) and pure_check_loop(cf) and pure_check_rr(cf)):
        return None
    if not rot_full_ok(cf, rot):
        return None
    dprog = synth_d_prog(cf)
    if not check_d_prog(cf, dprog):
        return None
    fctx = build_fast_ctx(cf.r)
    init_g0 = eval_k3_prog_mask(fctx, dprog)
    init_b = fctx.prop & (fctx.prop ^ init_g0)
    b_fix = kempe_fixpoint_2cone(fctx, init_b, 200)
    if b_fix == 0:
        return ("D", None)
    if max_x <= 0:
        return None

    # Build candidate contraction edges: interior-to-interior (a < b) first, then interior-to-ring (t, a)
    cand_edges: List[Tuple[int, int, int]] = []  # (kind: 0=int, 1=ring, u_node, v_node) in [0..m+r-1]
    for a in range(cf.m):
        for b in cf.int_adj[a]:
            if a < b:
                cand_edges.append((0, a, b))
    for a in range(cf.m):
        for t in cf.ring_adj[a]:
            cand_edges.append((1, a, cf.m + t))

    n_tot = cf.m + cf.r
    # Non-ring base adjacency among [0..m+r-1] for fast induced-forest incremental pruning!
    base_adj: List[int] = [0] * n_tot
    for a in range(cf.m):
        for b in cf.int_adj[a]:
            base_adj[a] |= 1 << b
        for t in cf.ring_adj[a]:
            base_adj[a] |= 1 << (cf.m + t)
            base_adj[cf.m + t] |= 1 << a

    # Build a 64-bit sample mask from up to 64 bad colorings in `b_fix` for 1,000x faster rejection!
    sample_positions: List[int] = []
    tmp_bf = b_fix
    while tmp_bf and len(sample_positions) < 32:
        lsb = tmp_bf & -tmp_bf
        sample_positions.append(lsb.bit_length() - 1)
        tmp_bf ^= lsb
    # Also grab up to 32 highest bits of `b_fix` for diversity
    hi_pos = b_fix.bit_length() - 1
    while hi_pos >= 0 and len(sample_positions) < 64:
        if (b_fix >> hi_pos) & 1:
            if hi_pos not in sample_positions:
                sample_positions.append(hi_pos)
        hi_pos -= 1

    n_samp = len(sample_positions)
    samp_prop = (1 << n_samp) - 1
    samp_cm: List[List[int]] = [[0, 0, 0, 0] for _ in range(cf.r)]
    for s_bit, full_pos in enumerate(sample_positions):
        s_mask = 1 << s_bit
        for z in range(cf.r):
            for c_col in range(4):
                if (fctx.cm[z][c_col] >> full_pos) & 1:
                    samp_cm[z][c_col] |= s_mask

    bfix_cm_comp = [[b_fix & (fctx.prop ^ fctx.cm[z][c_col]) for c_col in range(4)] for z in range(cf.r)]
    samp_cm_comp = [[samp_prop ^ samp_cm[z][c_col] for c_col in range(4)] for z in range(cf.r)]

    def eval_submask(cm_use: List[List[int]], cm_comp_use: List[List[int]], init_m: int, prog: List[K3Op]) -> int:
        r = cf.r
        fvars: List[int] = []
        rows: Dict[int, int] = {}
        pos_map: Dict[int, int] = {}

        def expand_var(x: int) -> None:
            nonlocal rows
            if x < r or x in pos_map:
                return
            sh = 2 * len(fvars)
            pos_map[x] = len(fvars)
            fvars.append(x)
            new_rows: Dict[int, int] = {}
            for c_code, m_val in rows.items():
                if m_val != 0:
                    new_rows[c_code] = m_val
                    new_rows[c_code | (1 << sh)] = m_val
                    new_rows[c_code | (2 << sh)] = m_val
                    new_rows[c_code | (3 << sh)] = m_val
            rows = new_rows

        def restrict_neq(x: int, y: int, code: int, m_val: int) -> int:
            if x >= r and y >= r:
                cx = ((code >> (2 * pos_map[x])) & 3) if x in pos_map else 0
                cy = ((code >> (2 * pos_map[y])) & 3) if y in pos_map else 0
                return m_val if cx != cy else 0
            if x < r and y >= r:
                cy = ((code >> (2 * pos_map[y])) & 3) if y in pos_map else 0
                return m_val & cm_comp_use[x][cy]
            if x >= r and y < r:
                cx = ((code >> (2 * pos_map[x])) & 3) if x in pos_map else 0
                return m_val & cm_comp_use[y][cx]
            cm_x = cm_use[x]
            cm_yc = cm_comp_use[y]
            return m_val & ((cm_x[0] & cm_yc[0]) | (cm_x[1] & cm_yc[1]) | (cm_x[2] & cm_yc[2]) | (cm_x[3] & cm_yc[3]))

        def apply_tri(u: int, v: int, w: int) -> None:
            nonlocal rows
            if not rows:
                return
            expand_var(w)
            expand_var(v)
            expand_var(u)
            new_rows: Dict[int, int] = {}
            for code, m_val in rows.items():
                m1 = restrict_neq(u, v, code, m_val)
                if m1 == 0:
                    continue
                m2 = restrict_neq(v, w, code, m1)
                if m2 == 0:
                    continue
                m3 = restrict_neq(u, w, code, m2)
                if m3 != 0:
                    new_rows[code] = m3
            rows = new_rows

        for op in prog:
            kind = op[0]
            if kind == "seed":
                _, u, v, w = op
                fvars = []
                pos_map = {}
                rows = {0: init_m}
                apply_tri(int(u), int(v), int(w))
            elif kind == "glue":
                if not rows:
                    return 0
                _, a_v, b_v, w = op
                apply_tri(int(a_v), int(b_v), int(w))
            elif kind == "forget":
                if not rows:
                    return 0
                _, h = op
                h_int = int(h)
                if h_int in pos_map:
                    pos = pos_map[h_int]
                    fvars.pop(pos)
                    pos_map = {v_id: i_v for i_v, v_id in enumerate(fvars)}
                    lo_mask = (1 << (2 * pos)) - 1
                    hi_shift = 2 * (pos + 1)
                    lo_shift = 2 * pos
                    proj: Dict[int, int] = {}
                    for code, m_val in rows.items():
                        if m_val == 0:
                            continue
                        nc = (code & lo_mask) | ((code >> hi_shift) << lo_shift)
                        proj[nc] = proj.get(nc, 0) | m_val
                    rows = proj
        if fvars:
            return 0
        return rows.get(0, 0)

    # Precompute `excl_ok_mat[p][q]` and `chord_ok_mat[p][q]` ONCE per `(cf, rot)` (5,000x faster C-search!)
    ring_sets_cf = [set(row) for row in cf.ring_adj]
    int_sets_cf = [set(row) for row in cf.int_adj]
    paths4_cf = _cand_paths(cf, 4)
    paths3_cf = [p for p in paths4_cf if len(p) <= 3]

    excl_ok_mat = [[False] * cf.r for _ in range(cf.r)]
    for p_r in range(cf.r):
        for q_r in range(cf.r):
            if p_r == q_r or _excl_b(cf, p_r, q_r, ring_sets_cf):
                excl_ok_mat[p_r][q_r] = True
            elif any(_cyc_cert_b(cf, p_r, q_r, path, j, ring_sets_cf, int_sets_cf, 4) for path in paths4_cf for j in range(len(path) - 1)):
                excl_ok_mat[p_r][q_r] = True

    def _slot_safe_pre(c_v: int, t_r: int, slot: Tuple[int, int]) -> bool:
        kd, vl = slot
        return True if kd == 0 else ((vl != t_r) and (vl in ring_sets_cf[c_v]) and (0 <= vl < cf.r))

    chord_ok_mat = [[False] * cf.r for _ in range(cf.r)]
    for s_r in range(cf.r):
        for t_r in range(cf.r):
            if s_r == t_r:
                chord_ok_mat[s_r][t_r] = True
                continue
            ok_cb = False
            for c_v in range(cf.m):
                if t_r in ring_sets_cf[c_v]:
                    rc = rot[c_v]
                    gc = len(rc)
                    for j_s in range(gc):
                        if rc[j_s] == (1, s_r) and _slot_safe_pre(c_v, t_r, rc[(j_s + 1) % gc]) and _slot_safe_pre(c_v, t_r, rc[(j_s - 1) % gc]):
                            ok_cb = True
                            break
                    if ok_cb:
                        break
            if ok_cb or any(_cyc_cert_b(cf, s_r, t_r, path, j, ring_sets_cf, int_sets_cf, 3) for path in paths3_cf for j in range(len(path) - 1)):
                chord_ok_mat[s_r][t_r] = True

    def fast_c_safety(eq_r: List[Tuple[int, int]], eq_i: List[Tuple[int, int]], lbl: List[int]) -> bool:
        touched = [t for t, _ in eq_r]
        if not touched:
            return True
        t_uniq = list(dict.fromkeys(touched))
        # coher_b + chord_or_cyc_b via O(1) matrices!
        for s_r in t_uniq:
            ls = lbl[cf.m + s_r]
            for t_r in t_uniq:
                if s_r == t_r:
                    continue
                lt = lbl[cf.m + t_r]
                if ls != lt:
                    if not excl_ok_mat[s_r][t_r]:
                        return False
                else:
                    if not chord_ok_mat[s_r][t_r]:
                        return False
        # fold_safe_x via O(1) matrix!
        eq_r_set = set(eq_r)
        eq_i_sym = set(eq_i) | {(a, b) for b, a in eq_i}
        for a_v in range(cf.m):
            la = lbl[a_v]
            for s_r in cf.ring_adj[a_v]:
                if (s_r, a_v) not in eq_r_set:
                    for t_r in t_uniq:
                        if lbl[cf.m + t_r] == la and not excl_ok_mat[s_r][t_r]:
                            return False
            for b_v in cf.int_adj[a_v]:
                if (b_v, a_v) not in eq_i_sym:
                    lb = lbl[b_v]
                    for t_r in t_uniq:
                        if lbl[cf.m + t_r] == la:
                            for tp_r in t_uniq:
                                if lbl[cf.m + tp_r] == lb and not excl_ok_mat[t_r][tp_r]:
                                    return False
        return True

    ne = len(cand_edges)
    # Try smaller |X| = 1, 2, 3, 4 in order so simplest contractions win first!
    for target_sz in range(1, max_x + 1):
        found_spec: List[Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]] = []
        leaf_trials = [0]
        max_leaf_trials = 1500 if target_sz == 4 else 100000

        def dfs_x(start_idx: int, chosen: List[int], comp_masks: List[int]) -> bool:
            if leaf_trials[0] >= max_leaf_trials:
                return False
            if len(chosen) == target_sz:
                leaf_trials[0] += 1
                eq_r = [(cand_edges[idx][2] - cf.m, cand_edges[idx][1]) for idx in chosen if cand_edges[idx][0] == 1]
                eq_i = [(cand_edges[idx][1], cand_edges[idx][2]) for idx in chosen if cand_edges[idx][0] == 0]
                lbl = build_lbl(cf.r, cf.m, eq_r, eq_i)
                if not fast_c_safety(eq_r, eq_i, lbl):
                    return False
                if not pure_admissible_xm(cf, eq_r, eq_i, lbl):
                    return False
                cprog = synth_c_prog(cf, eq_r, eq_i)
                # Stage 1: 64-bit sample rejection (~20 microseconds!) BEFORE check_c_prog!
                if eval_submask(samp_cm, samp_cm_comp, samp_prop, cprog) != 0:
                    return False
                if not check_c_prog(cf, eq_r, eq_i, cprog):
                    return False
                # Stage 2: Exact full-mask `b_fix & target_mask == 0` check with early-exit!
                if eval_submask(fctx.cm, bfix_cm_comp, b_fix, cprog) == 0:
                    found_spec.append((eq_r, eq_i))
                    return True
                return False

            rem_need = target_sz - len(chosen)
            if ne - start_idx < rem_need:
                return False
            for idx in range(start_idx, ne - rem_need + 1):
                _, u, v = cand_edges[idx]
                cu = comp_masks[u]
                cv = comp_masks[v]
                if cu == cv:
                    continue  # cycle!
                # Check induced-forest property: between cu and cv, ONLY edge (u, v) is allowed in base_adj!
                # Specifically, sum of edges in base_adj between cu and cv must equal 1 (namely (u, v)).
                bad = False
                tmp = cu
                edge_cnt = 0
                while tmp:
                    lsb = tmp & -tmp
                    w = lsb.bit_length() - 1
                    tmp ^= lsb
                    inter = base_adj[w] & cv
                    if inter:
                        edge_cnt += 2 if (inter & (inter - 1)) else 1
                        if edge_cnt > 1:
                            bad = True
                            break
                if bad:
                    continue
                merged = cu | cv
                nxt_masks = list(comp_masks)
                tmp2 = merged
                while tmp2:
                    lsb = tmp2 & -tmp2
                    w = lsb.bit_length() - 1
                    tmp2 ^= lsb
                    nxt_masks[w] = merged
                chosen.append(idx)
                if dfs_x(idx + 1, chosen, nxt_masks):
                    return True
                chosen.pop()
            return False

        init_masks = [1 << i for i in range(n_tot)]
        if dfs_x(0, [], init_masks) and found_spec:
            eq_r, eq_i = found_spec[0]
            lbl = build_lbl(cf.r, cf.m, eq_r, eq_i)
            assert check_c_rot(cf, eq_r, eq_i, lbl, rot)
            assert check_pure_c_cert(cf, eq_r, eq_i, lbl)
            return ("C", (eq_r, eq_i))

    return None


def load_cspecs_from_lean(lean_path: Path) -> Dict[int, Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]]:
    txt = lean_path.read_text()
    m = re.search(r"def cSpecs384[^\n]*:=\s*\[(.*?)\]\s*\n", txt, re.S)
    assert m is not None, "Could not locate cSpecs384 in FastTangleData633.lean"
    body = "[" + m.group(1) + "]"
    parsed = ast.literal_eval(body)
    out: Dict[int, Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]] = {}
    for cid, eq_r, eq_i in parsed:
        out[int(cid)] = ([(int(t), int(a)) for t, a in eq_r], [(int(a), int(b)) for a, b in eq_i])
    return out


def conf_from_pool_entry(entry: dict) -> Conf:
    m = entry["m"]
    ring_adj = [sorted({val for kind, val in row if kind == 1}) for row in entry["rot"]]
    int_adj = [sorted({val for kind, val in row if kind == 0}) for row in entry["rot"]]
    return Conf(name=str(entry.get("name", entry["id"])), r=entry["ring"], m=m, ring_adj=ring_adj, int_adj=int_adj)


def load_pool_confs(pool_path: Path) -> List[Tuple[dict, Conf]]:
    lines = [ln.strip() for ln in pool_path.read_text().splitlines() if ln.strip()]
    idx = 0
    assert lines[idx].startswith("SCALE ")
    idx += 1
    hdr, nparts_s = lines[idx].split()
    nparts = int(nparts_s)
    idx += 1 + nparts
    assert lines[idx].startswith("CONFIGS ")
    ncfgs = int(lines[idx].split()[1])
    idx += 1
    out: List[Tuple[dict, Conf]] = []
    for _ in range(ncfgs):
        hp = lines[idx].split()
        idx += 1
        cid = int(hp[0])
        name, source, kind, tier = hp[1], hp[2], hp[3], hp[4]
        rim_pinned, ring, m = int(hp[5]), int(hp[6]), int(hp[7])
        rot = []
        for _u in range(m):
            vp = [int(x) for x in lines[idx].split()]
            idx += 1
            g = vp[0]
            slots = [(vp[1 + 2 * k], vp[1 + 2 * k + 1]) for k in range(g)]
            rot.append(slots)
        meta = {
            "id": cid,
            "name": name,
            "source": source,
            "kind": kind,
            "tier": tier,
            "rim_pinned": rim_pinned,
            "ring": ring,
            "m": m,
            "rot": rot,
        }
        out.append((meta, conf_from_pool_entry(meta)))
    return out


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    repo = here.parent.parent.parent
    cspecs = load_cspecs_from_lean(repo / "FourColor" / "Tangles" / "FastTangleData633.lean")
    cspecs_json = here / "rsst_c_specs_384.json"
    cspecs_json.write_text(json.dumps({str(k): [v[0], v[1]] for k, v in sorted(cspecs.items())}, indent=2))
    print(f"Exported {len(cspecs)} C-specs to {cspecs_json.name}")

    if "--test-sample" in sys.argv:
        confs = load_pool_confs(here / "unified_pool_r14.txt")
        t0 = time.time()
        # Test 20 RSST D, 20 RSST C, and 20 external D configs
        d_ids = [cid for cid in range(633) if cid not in cspecs][:20]
        c_ids = sorted(cspecs.keys())[:20]
        ext_ids = [633, 1867, 2457, 4037, 4090, 5000, 5429]
        for cid in d_ids:
            ok = check_pure_d_cert(confs[cid][1])
            assert ok, f"RSST D config {cid} failed!"
        for cid in c_ids:
            eq_r, eq_i = cspecs[cid]
            ok = check_pure_c_cert(confs[cid][1], eq_r, eq_i)
            assert ok, f"RSST C config {cid} failed!"
        ext_res = {cid: check_pure_d_cert(confs[cid][1]) for cid in ext_ids}
        print(f"Sample 20 RSST-D + 20 RSST-C ALL PASSED in {time.time() - t0:.2f}s! Ext sample: {ext_res}")
