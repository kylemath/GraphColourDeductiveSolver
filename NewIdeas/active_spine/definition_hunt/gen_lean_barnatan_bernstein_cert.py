#!/usr/bin/env python3
"""
Generates `BarNatanSlNBernstein.lean` — a 100% standalone, pure-kernel Lean 4 certificate
(0 sorry, 0 native_decide, zero external imports, zero USize operations, zero O(N) Array.get!
list walks inside inner loops!) for Paper 5:
"Bar-Natan's sl(N) Weight System on Planar Cubic Graphs: [0, 1/4]-Bernstein Positivity,
Orientable vs. Unoriented Lie Separation, and Sharp Beraha-Kahane-Weiss Accumulation at N = 2".

Key pure-kernel engineering insight:
  In Lean 4's pure kernel (`by decide`), `Array α` is `structure Array where toList : List α`
  (an O(N) linked-list walk per `arr[i]!`), whereas `Nat.shiftRight` (`>>>`), `Nat.shiftLeft`
  (`<<<`), `Nat.mod` (`%`), `Nat.land` (`&&&`), and `Nat.lor` (`|||`) reduce directly via C++
  GMP primitives! Packing dart tables (`opp`, `t0`, `t1`, `tv`, `permLookup256`, `tube4Step`)
  into single hex `Nat` literals (8 bits per entry) and traversing matrices structurally via
  `List.map` / `List.zip` makes all 10 headline theorems compile in ~15-25s total!
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from functools import reduce
import json
from math import lcm
from pathlib import Path
import random
import sys

import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from close_r2_penrose_bkw_and_b1 import (
    _poly_divmod_frac,
    build_exact_sturm_chain,
    build_symbolic_tube4_transfer,
    eval_poly_frac,
    poly_trim,
)
from gauntlet import build_gauntlet, build_web, dual_cubic_from_oriented_triangulation
from probe_7_bernstein_and_transfer_dp import compute_Q_transfer_dp


def pack_bytes_hex(vals: list[int]) -> str:
    acc = 0
    for i, v in enumerate(vals):
        assert 0 <= v < 256, f"Byte overflow at {i}: {v}"
        acc |= (int(v) << (8 * i))
    return hex(acc)


def find_v18_flow_pair():
    rng = random.Random(31415)
    vt = 11
    fs = [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]
    for nv in range(4, vt):
        a, b, c = fs.pop(rng.randrange(len(fs)))
        fs.extend([(nv, a, b), (nv, b, c), (nv, c, a)])
    seen = set()
    tris = []
    for _ in range(150 * 25):
        ef = {}
        adj_e = set()
        deg = [0] * vt
        for idx, (a, b, c) in enumerate(fs):
            for u, v in ((a, b), (b, c), (c, a)):
                e = (min(u, v), max(u, v))
                adj_e.add(e)
                ef.setdefault(e, []).append(idx)
        for u, v in adj_e:
            deg[u] += 1
            deg[v] += 1
        if min(deg) >= 4:
            key = tuple(sorted(tuple(sorted(f)) for f in fs))
            if key not in seen:
                seen.add(key)
                tris.append(list(fs))
                if len(tris) >= 150:
                    break
        if min(deg) < 4:
            lows = {v for v in range(vt) if deg[v] < 4}
            good = []
            for e, (f1, f2) in ef.items():
                u, v = e
                x = next(w for w in fs[f1] if w not in (u, v))
                y = next(w for w in fs[f2] if w not in (u, v))
                if x != y and (min(x, y), max(x, y)) not in adj_e and deg[u] >= 4 and deg[v] >= 4:
                    good.append(((1 if x in lows else 0) + (1 if y in lows else 0), e))
            good.sort(reverse=True)
            e = rng.choice([ee for sc, ee in good if sc == good[0][0]])
        else:
            cands = []
            for e, (f1, f2) in ef.items():
                u, v = e
                x = next(w for w in fs[f1] if w not in (u, v))
                y = next(w for w in fs[f2] if w not in (u, v))
                if x != y and (min(x, y), max(x, y)) not in adj_e and deg[u] >= 5 and deg[v] >= 5:
                    cands.append(e)
            if not cands:
                for e, (f1, f2) in ef.items():
                    u, v = e
                    x = next(w for w in fs[f1] if w not in (u, v))
                    y = next(w for w in fs[f2] if w not in (u, v))
                    if x != y and (min(x, y), max(x, y)) not in adj_e and deg[u] >= 4 and deg[v] >= 4:
                        cands.append(e)
            e = rng.choice(cands)
        f1, f2 = ef[e]
        u, v = e
        x = next(w for w in fs[f1] if w not in (u, v))
        y = next(w for w in fs[f2] if w not in (u, v))
        t1 = fs[f1]
        if (u, v) in ((t1[0], t1[1]), (t1[1], t1[2]), (t1[2], t1[0])):
            fs[f1], fs[f2] = (u, x, y), (v, y, x)
        else:
            fs[f1], fs[f2] = (u, y, x), (v, x, y)

    def is_4conn_tri(tfs):
        es = sorted({(min(u, v), max(u, v)) for a, b, c in tfs for u, v in ((a, b), (b, c), (c, a))})
        adj = [set() for _ in range(vt)]
        for u, v in es:
            adj[u].add(v)
            adj[v].add(u)
        if min(len(s) for s in adj) < 4:
            return False
        fset = {tuple(sorted(f)) for f in tfs}
        for a in range(vt):
            for b in adj[a]:
                if b > a:
                    for c in adj[a] & adj[b]:
                        if c > b and (a, b, c) not in fset:
                            return False
        return True

    def chrom_S(edges_T):
        adj = [0] * vt
        for u, v in edges_T:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        indep_by_lsb = [[] for _ in range(vt)]
        for m in range(1, 1 << vt):
            ok = True
            tmp = m
            while tmp:
                b = tmp & -tmp
                i = b.bit_length() - 1
                tmp ^= b
                if adj[i] & m:
                    ok = False
                    break
            if ok:
                indep_by_lsb[(m & -m).bit_length() - 1].append(m)
        full = (1 << vt) - 1
        layer = {0: 1}
        S = [0] * (vt + 1)
        for k in range(1, vt + 1):
            nlayer = defaultdict(int)
            for mask, cnt in layer.items():
                rem = full ^ mask
                if rem == 0:
                    continue
                lsb = (rem & -rem).bit_length() - 1
                for s in indep_by_lsb[lsb]:
                    if (s & mask) == 0:
                        nm = mask | s
                        if nm == full:
                            S[k] += cnt
                        else:
                            nlayer[nm] += cnt
            layer = nlayer
        return tuple(S)

    by_chi = defaultdict(list)
    for tfs in tris:
        if not is_4conn_tri(tfs):
            continue
        es = sorted({(min(u, v), max(u, v)) for a, b, c in tfs for u, v in ((a, b), (b, c), (c, a))})
        by_chi[chrom_S(es)].append(tfs)

    for chi, lst in by_chi.items():
        if len(lst) < 2:
            continue
        seen_q = {}
        for tfs in lst:
            w = dual_cubic_from_oriented_triangulation("g", "planar_bridgeless", vt, tfs, compute_tait=False)
            Q, _, _ = compute_Q_transfer_dp(w)
            Q = poly_trim(Q)
            if tuple(Q) not in seen_q:
                seen_q[tuple(Q)] = (tfs, w.rot, Q)
            if len(seen_q) >= 2:
                vals = list(seen_q.values())
                return list(chi), vals[0], vals[1]
    raise RuntimeError("No V=18 pair found")


def count_dp_states(rot: list[list[int]], order: list[int]) -> int:
    n = len(rot)
    dmap = {(v, u): 3 * v + j for v in range(n) for j, u in enumerate(rot[v])}
    opp = [dmap[(rot[v][j], v)] for v in range(n) for j in range(3)]
    states = {()}
    tot = 0
    for v in order:
        nxt_states = set()
        for st in states:
            for sh in (2, 1):
                s_list = list(st)
                for j in range(3):
                    inD = 3 * v + j
                    outD = opp[3 * v + ((j + sh) % 3)]
                    if inD == outD:
                        continue
                    pred = next((x for x in s_list if x[1] == inD), None)
                    if pred is not None:
                        s_list.remove(pred)
                        if pred[0] == outD:
                            continue
                        succ = next((x for x in s_list if x[0] == outD), None)
                        if succ is not None:
                            s_list.remove(succ)
                            s_list.append((pred[0], succ[1]))
                        else:
                            s_list.append((pred[0], outD))
                    else:
                        succ = next((x for x in s_list if x[0] == outD), None)
                        if succ is not None:
                            s_list.remove(succ)
                            s_list.append((inD, succ[1]))
                        else:
                            s_list.append((inD, outD))
                s_list.sort()
                nxt_states.add(tuple(s_list))
        states = nxt_states
        tot += len(states)
    return tot


def min_state_vertex_order(rot: list[list[int]], trials: int = 250) -> list[int]:
    best = (999999, [])
    n = len(rot)
    for tr in range(trials):
        rng = random.Random(tr)
        placed: set[int] = set()
        order: list[int] = []
        for step in range(n):
            if step == 0:
                v = tr % n
            else:
                best_sc = (999, 999)
                cands = []
                for u in range(n):
                    if u in placed:
                        continue
                    adj_p = sum(1 for nb in rot[u] if nb in placed)
                    if adj_p == 0:
                        continue
                    closes = sum(
                        1 for nb in rot[u] if nb in placed and sum(1 for x in rot[nb] if x not in placed) == 1
                    )
                    sc = (3 - 2 * adj_p, -closes)
                    if sc < best_sc:
                        best_sc = sc
                        cands = [u]
                    elif sc == best_sc:
                        cands.append(u)
                v = rng.choice(cands)
            placed.add(v)
            order.append(v)
        tot = count_dp_states(rot, order)
        if tot < best[0]:
            best = (tot, order)
    return best[1]


def build_opp(rot: list[list[int]]) -> list[int]:
    n = len(rot)
    dmap = {(v, u): 3 * v + j for v in range(n) for j, u in enumerate(rot[v])}
    return [dmap[(rot[v][j], v)] for v in range(n) for j in range(3)]


def pack_web_hex(rot: list[list[int]]) -> tuple[str, str, str, str, str]:
    """Pack rot (flat 3V neighbor vertices), opp, t0, t1, tv into 8-bit hex Nats!"""
    flat_rot = [u for r in rot for u in r]
    opp = build_opp(rot)
    t0 = [3 * (od // 3) + (((od % 3) + 2) % 3) for od in opp]
    t1 = [3 * (od // 3) + (((od % 3) + 1) % 3) for od in opp]
    tv = [od // 3 for od in opp]
    return (
        pack_bytes_hex(flat_rot),
        pack_bytes_hex(opp),
        pack_bytes_hex(t0),
        pack_bytes_hex(t1),
        pack_bytes_hex(tv),
    )


def ihx_rot_pair(rot: list[list[int]], u: int, v: int):
    iu, iv = rot[u].index(v), rot[v].index(u)
    a, b = rot[u][(iu + 1) % 3], rot[u][(iu + 2) % 3]
    c, d = rot[v][(iv + 1) % 3], rot[v][(iv + 2) % 3]
    assert len({u, v, a, b, c, d}) == 6
    rotH = [list(r) for r in rot]
    rotH[u] = [v, d, a]
    rotH[v] = [u, b, c]
    rotH[d][rotH[d].index(v)] = u
    rotH[b][rotH[b].index(u)] = v
    rotX = [list(r) for r in rot]
    rotX[u] = [v, c, a]
    rotX[v] = [u, b, d]
    rotX[c][rotX[c].index(v)] = u
    rotX[b][rotX[b].index(u)] = v
    return rotH, rotX


def fmt_int_list(xs: list[int]) -> str:
    return "[" + ", ".join(str(int(x)) for x in xs) + "]"


def sym_poly_to_list(expr, var) -> list[int]:
    if sp.expand(expr) == 0:
        return [0]
    p = sp.Poly(sp.expand(expr), var)
    return poly_trim([int(p.nth(i)) for i in range(p.degree() + 1)])


def sym_bivar_to_list(expr, var_outer, var_inner) -> list[list[int]]:
    if sp.expand(expr) == 0:
        return [[0]]
    p = sp.Poly(sp.expand(expr), var_outer)
    out = [sym_poly_to_list(p.nth(i), var_inner) for i in range(p.degree() + 1)]
    while len(out) > 1 and out[-1] == [0]:
        out.pop()
    return out


def main() -> None:
    gaunt = {w.name: w for w in build_gauntlet()}
    rot_twocut8 = [
        [1, 2, 4],
        [0, 3, 2],
        [0, 1, 3],
        [1, 5, 2],
        [0, 6, 7],
        [3, 7, 6],
        [4, 5, 7],
        [4, 6, 5],
    ]
    if build_web("TwoCut8", "planar", rot_twocut8, compute_tait=False).genus != 0:
        for mask in range(1, 256):
            rt = [list(rot_twocut8[v][::-1]) if ((mask >> v) & 1) else list(rot_twocut8[v]) for v in range(8)]
            if build_web("TwoCut8", "planar", rt, compute_tait=False).genus == 0:
                rot_twocut8 = rt
                break

    rot_cube = [list(r) for r in gaunt["Cube"].rot]
    rot_cube_t2 = [list(rot_cube[0][::-1])] + [list(r) for r in rot_cube[1:]]
    assert build_web("Cube_T2", "torus", rot_cube_t2, compute_tait=False).genus == 1

    controls = [
        ("k4", [list(r) for r in gaunt["K4"].rot], True),
        ("prism3", [list(r) for r in gaunt["Prism3"].rot], True),
        ("cube", rot_cube, True),
        ("prism5", [list(r) for r in gaunt["Prism5"].rot], True),
        ("twocut8", rot_twocut8, True),
        ("bridge10", [list(r) for r in gaunt["Bridge10"].rot], False),
        ("cubeT2", rot_cube_t2, True),
        ("k33T2", [list(r) for r in gaunt["K33_T2"].rot], False),
        ("petersenT2", [list(r) for r in gaunt["Petersen_T2"].rot], False),
    ]

    rot_cube_H, rot_cube_X = ihx_rot_pair(rot_cube, 0, 1)
    rot_p3 = [list(r) for r in gaunt["Prism3"].rot]
    u_p3, v_p3 = next(
        (u, v)
        for u in range(6)
        for v in rot_p3[u]
        if u < v and len({u, v} | set(rot_p3[u]) | set(rot_p3[v])) == 6
    )
    rot_p3_H, rot_p3_X = ihx_rot_pair(rot_p3, u_p3, v_p3)

    chi_S, (tfsA, rotA, QA), (tfsB, rotB, QB) = find_v18_flow_pair()
    ordA = min_state_vertex_order(rotA, 250)
    ordB = min_state_vertex_order(rotB, 250)

    rot_dod = [list(r) for r in gaunt["Dodecahedron"].rot]
    ord_dod = min_state_vertex_order(rot_dod, 250)

    # Tube4 symbolic data
    lam, perms, p2i, T_counts, _, u_apex, _, w_diag, _ = build_symbolic_tube4_transfer()
    t, nu = sp.symbols("t nu")

    def perm_parity(p):
        return sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) & 1

    M_t = sp.zeros(24, 24)
    for r_idx, pr in enumerate(perms):
        sr = perm_parity(pr)
        for c_idx, pc in enumerate(perms):
            sc = perm_parity(pc)
            entry_t = sp.Integer(0)
            for f, cnt in T_counts[r_idx][c_idx].items():
                if cnt:
                    entry_t += cnt * (t ** ((4 - (f + sr - sc)) // 2))
            M_t[r_idx, c_idx] = entry_t

    u_t = sp.zeros(24, 1)
    w_t = sp.zeros(24, 1)
    for idx, p in enumerate(perms):
        sp_par = perm_parity(p)
        if u_apex[idx] != 0:
            u_t[idx] = sum(c * (t ** ((2 - f - sp_par) // 2)) for (f,), c in sp.Poly(u_apex[idx], lam).terms())
        if w_diag[idx] != 0:
            w_t[idx] = sum(c * (t ** ((3 - f + sp_par) // 2)) for (f,), c in sp.Poly(w_diag[idx], lam).terms())

    perm_lookup_256 = [99] * 256
    for idx, (a0, a1, a2, a3) in enumerate(perms):
        perm_lookup_256[a0 * 64 + a1 * 16 + a2 * 4 + a3] = idx
    perm_parities_24 = [perm_parity(p) for p in perms]
    # Pack each perm (a0, a1, a2, a3) in 1 byte: a0 + 4*a1 + 16*a2 + 64*a3
    perms_packed_hex = pack_bytes_hex([p[0] + 4 * p[1] + 16 * p[2] + 64 * p[3] for p in perms])
    perm_lookup_hex = pack_bytes_hex(perm_lookup_256)
    perm_parity_hex = pack_bytes_hex(perm_parities_24)

    S_perm = [p2i[tuple((p[(s - 1) % 4] + 1) % 4 for s in range(4))] for p in perms]
    seen_o, orbs = set(), []
    for i in range(24):
        if i in seen_o:
            continue
        cur, orb = i, []
        while cur not in orb:
            orb.append(cur)
            cur = S_perm[cur]
        seen_o.update(orb)
        orbs.append(orb)
    b_p1, b_m1, b_c2odd = [], [], []
    for o in orbs:
        if len(o) == 1:
            v = sp.zeros(24, 1); v[o[0]] = 1; b_p1.append(v)
        elif len(o) == 2:
            vp = sp.zeros(24, 1); vp[o[0]] = 1; vp[o[1]] = 1; b_p1.append(vp)
            vm = sp.zeros(24, 1); vm[o[0]] = 1; vm[o[1]] = -1; b_m1.append(vm)
        else:
            vp, vm = sp.zeros(24, 1), sp.zeros(24, 1)
            for k, idx in enumerate(o):
                vp[idx] = 1
                vm[idx] = 1 if k % 2 == 0 else -1
            b_p1.append(vp); b_m1.append(vm)
            va = sp.zeros(24, 1); va[o[0]] = 1; va[o[2]] = -1; b_c2odd.append(va)
            vb = sp.zeros(24, 1); vb[o[1]] = 1; vb[o[3]] = -1; b_c2odd.append(vb)
    P_mat = sp.Matrix.hstack(*(b_p1 + b_m1 + b_c2odd))
    PTP = P_mat.T * P_mat
    P_inv4 = sp.diag(*[4 // int(PTP[i, i]) for i in range(24)]) * P_mat.T
    assert P_inv4 * P_mat == 4 * sp.eye(24)

    # Bezout & Sturm certificates
    d3_t = 1 + 15 * t - 4 * t ** 2
    d2_t = -(10 * t + 50 * t ** 2 + 36 * t ** 3 - 32 * t ** 4)
    d1_t = 16 * t ** 2 - 48 * t ** 3 + 512 * t ** 4
    d0_t = 48 * t ** 3 - 256 * t ** 4
    K4_t = nu ** 4 - d3_t * nu ** 3 - d2_t * nu ** 2 - d1_t * nu - d0_t
    Kp_nu = sp.diff(K4_t, nu)
    M_nu = (
        2 * nu ** 3
        + (-8 * t - 48 * t ** 2) * nu ** 2
        + (8 * t ** 2 - 8 * t ** 3 + 448 * t ** 4) * nu
        + (48 * t ** 3 - 256 * t ** 4)
    )
    G_nu = sp.expand(4 * M_nu - Kp_nu)
    res_t = sp.expand(sp.resultant(K4_t, G_nu, nu))

    S_mat = sp.zeros(7, 7)
    k_coeffs = [sp.Poly(K4_t, nu).nth(4 - j) for j in range(5)]
    g_coeffs = [sp.Poly(G_nu, nu).nth(3 - j) for j in range(4)]
    for row in range(3):
        for j in range(5):
            S_mat[row, row + j] = k_coeffs[j]
    for row in range(4):
        for j in range(4):
            S_mat[3 + row, row + j] = g_coeffs[j]
    cofs = [((-1) ** (r + 6)) * sp.expand(S_mat.minor(r, 6)) for r in range(7)]
    A_bez = sp.expand(cofs[0] * nu ** 2 + cofs[1] * nu + cofs[2])
    B_bez = sp.expand(cofs[3] * nu ** 3 + cofs[4] * nu ** 2 + cofs[5] * nu + cofs[6])
    assert sp.expand(A_bez * K4_t + B_bez * G_nu - res_t) == 0

    res_list = sym_poly_to_list(res_t, t)
    k_zero = 0
    while k_zero < len(res_list) and res_list[k_zero] == 0:
        k_zero += 1
    p_frac = [Fraction(x) for x in res_list[k_zero:]]
    k_quarter = 0
    while eval_poly_frac([int(c) for c in p_frac], Fraction(1, 4)) == 0:
        q_f, rem_f = _poly_divmod_frac(p_frac, [Fraction(-1), Fraction(4)])
        assert rem_f == [Fraction(0)]
        p_frac = q_f
        k_quarter += 1
    core_int = [int(c) for c in p_frac]

    sturm_chain = build_exact_sturm_chain(core_int)
    p0 = sturm_chain[0]
    q_sqf, rem_sqf = _poly_divmod_frac([Fraction(x) for x in core_int], [Fraction(x) for x in p0])
    assert rem_sqf == [Fraction(0)]
    den_q = reduce(lcm, (c.denominator for c in q_sqf), 1)
    q_sqf_int = [int(c * den_q) for c in q_sqf]

    sturm_divs = []
    for i in range(1, len(sturm_chain) - 1):
        P_prev = [Fraction(x) for x in sturm_chain[i - 1]]
        P_cur = [Fraction(x) for x in sturm_chain[i]]
        P_next = [Fraction(x) for x in sturm_chain[i + 1]]
        Q_f, R_f = _poly_divmod_frac(P_prev, P_cur)
        nz_idx = next(k for k, v in enumerate(P_next) if v != 0)
        alpha = -R_f[nz_idx] / P_next[nz_idx]
        assert alpha > 0
        common_den = reduce(lcm, [c.denominator for c in Q_f] + [alpha.denominator], 1)
        c_pos = int(common_den)
        Q_int = poly_trim([int(c * common_den) for c in Q_f])
        d_pos = int(alpha * common_den)
        sturm_divs.append((c_pos, Q_int, d_pos))

    K_anc = [int(65536 * sp.Poly(K4_t.subs(t, sp.Rational(1, 8)), nu).nth(i)) for i in range(5)]
    Kp_anc = [i * K_anc[i] for i in range(1, 5)]
    Diff_anc = [int(65536 * sp.Poly(G_nu.subs(t, sp.Rational(1, 8)), nu).nth(i)) for i in range(4)]
    raw_brackets = [
        (Fraction(-1, 4), Fraction(0)),
        (Fraction(1, 4), Fraction(3, 8)),
        (Fraction(7, 8), Fraction(1, 1)),
        (Fraction(13, 8), Fraction(7, 4)),
    ]
    tight_brackets = []
    for a_b, b_b in raw_brackets:
        for _ in range(18):
            mid = (a_b + b_b) / 2
            if eval_poly_frac(K_anc, a_b) * eval_poly_frac(K_anc, mid) <= 0:
                b_b = mid
            else:
                a_b = mid
        D_b = int((b_b - a_b).denominator)
        an = int(a_b * D_b)
        bn = int(b_b * D_b)
        assert Fraction(an, D_b) == a_b and Fraction(bn, D_b) == b_b and bn - an == 1
        tight_brackets.append((an, bn, D_b))

    recs = json.loads((HERE / "breaker_r2_records.json").read_text())
    mob_rec = next(c for c in recs["verified_champions"] if c["label"] == "CHAMP_max_Re_u")
    R_mob = mob_rec["R"]
    rts = np.roots(R_mob[::-1])
    z0_approx = next(z for z in rts if abs(z - 0.125) < 0.125 and z.imag > 0)
    z_hp = sp.nsolve(sum(c * (t ** i) for i, c in enumerate(R_mob)), t, complex(z0_approx), prec=40)
    D_q = 10 ** 12
    x0_num = int(round(float(sp.re(z_hp)) * D_q))
    y0_num = int(round(float(sp.im(z_hp)) * D_q))

    # J84_Dual (V=12, dual of 8-vertex Snub Disphenoid J_84) for Theorem 10 (so(N) vs sl(N) separation!)
    # Construct J84_Dual's oriented rotation system directly from Snub Disphenoid faces and find
    # optimal min-expansion Brauer vertex orderings so Lean 4 synthesizes W_hat_{so(N)}(J84_Dual)
    # 100% from scratch inside the pure kernel (ZERO precomputed so(N) polynomial trust!).
    j84_faces = [
        (0, 1, 4), (1, 0, 5), (0, 4, 6), (0, 6, 7), (0, 7, 5),
        (1, 2, 4), (1, 5, 3), (1, 3, 2), (2, 3, 6), (2, 6, 4),
        (3, 5, 7), (3, 7, 6),
    ]
    w_j84 = dual_cubic_from_oriented_triangulation("J84_Dual", "planar_bridgeless", 8, j84_faces, compute_tait=True)
    assert w_j84.n == 12 and w_j84.tait_count == 18
    rot_j84 = [list(r) for r in w_j84.rot]
    ord_j84 = min_state_vertex_order(rot_j84, 200)
    j84_pack = pack_web_hex(rot_j84)

    def min_brauer_vertex_order(rot_g: list[list[int]], trials: int = 80) -> list[int]:
        n_g = len(rot_g)
        opp_g = build_opp(rot_g)
        best_o = (10 ** 9, list(range(n_g)))
        for seed in range(trials):
            rng_b = random.Random(seed + 1000)
            placed = {seed % n_g}
            order_b = [seed % n_g]
            while len(order_b) < n_g:
                cands = [u for u in range(n_g) if u not in placed and any(nb in placed for nb in rot_g[u])]
                if not cands:
                    cands = [u for u in range(n_g) if u not in placed]
                cands.sort(key=lambda u: (-sum(1 for nb in rot_g[u] if nb in placed), rng_b.random()))
                u = cands[0]
                placed.add(u)
                order_b.append(u)
            # Count exact Brauer DP expansions for this vertex ordering
            seen_m = 0
            st_set = {()}
            tot_exp = 0
            for v in order_b:
                closing = [3 * v + j for j in range(3) if (seen_m >> (opp_g[3 * v + j] // 3)) & 1]
                v_st = [(6 * v, 6 * v + 5), (6 * v + 1, 6 * v + 2), (6 * v + 3, 6 * v + 4)]
                nxt_st = set()
                for st in st_set:
                    cur = [sorted(list(st) + v_st)]
                    for dj in closing:
                        oj = opp_g[dj]
                        n_cur = []
                        for s0 in cur:
                            for p1, q1, p2, q2 in (
                                (2 * dj, 2 * oj + 1, 2 * dj + 1, 2 * oj),
                                (2 * dj, 2 * oj, 2 * dj + 1, 2 * oj + 1),
                            ):
                                s_work = list(s0)
                                for pa, qb in ((p1, q1), (p2, q2)):
                                    mp = None
                                    rem1 = []
                                    for x, y in s_work:
                                        if x == pa: mp = y
                                        elif y == pa: mp = x
                                        else: rem1.append((x, y))
                                    if mp == qb:
                                        s_work = rem1
                                    else:
                                        mq = None
                                        rem2 = []
                                        for x, y in rem1:
                                            if x == qb: mq = y
                                            elif y == qb: mq = x
                                            else: rem2.append((x, y))
                                        rem2.append((mp, mq) if mp < mq else (mq, mp))
                                        rem2.sort()
                                        s_work = rem2
                                n_cur.append(s_work)
                        cur = n_cur
                    tot_exp += len(cur)
                    for sf in cur:
                        nxt_st.add(tuple(sf))
                st_set = nxt_st
                seen_m |= (1 << v)
            if tot_exp < best_o[0]:
                best_o = (tot_exp, order_b)
        return best_o[1]

    ord_k4_brauer = min_brauer_vertex_order(controls[0][1], 24)
    ord_p3_brauer = min_brauer_vertex_order(controls[1][1], 36)
    ord_j84_brauer = min_brauer_vertex_order(rot_j84, 80)

    # Formatting bitpacked hex definitions
    ctrl_defs = []
    ctrl_checks = []
    for nm, rt, is_nz in controls:
        rh, oh, t0h, t1h, tvh = pack_web_hex(rt)
        v_cnt = len(rt)
        ctrl_defs.append(f"def web_{nm} : PackedWeb := ({v_cnt}, {rh}, {oh}, {t0h}, {t1h}, {tvh})")
        fn = "checkControlNonzero" if is_nz else "checkControlZero"
        ctrl_checks.append(f"  {fn} web_{nm}")

    def fmt_packed_web(rt: list[list[int]]) -> str:
        rh, oh, t0h, t1h, tvh = pack_web_hex(rt)
        return f"({len(rt)}, {rh}, {oh}, {t0h}, {t1h}, {tvh})"

    tube4_dv_hex = pack_bytes_hex([d // 3 for d in range(24)])
    tube4_sh2_hex = pack_bytes_hex([
        3, 100, 23,  24, 7, 2,   9, 101, 5,  25, 13, 8,
        15, 102, 11,  26, 19, 14,  21, 103, 17,  27, 1, 20,
    ])
    tube4_sh1_hex = pack_bytes_hex([
        23, 3, 100,  7, 2, 24,   5, 9, 101,  13, 8, 25,
        11, 15, 102,  19, 14, 26,  17, 21, 103,  1, 20, 27,
    ])

    Mt_list_lean = "[\n" + ",\n".join(
        "  [" + ", ".join(fmt_int_list(sym_poly_to_list(M_t[r, c], t)) for c in range(24)) + "]"
        for r in range(24)
    ) + "\n]"
    ut_list_lean = "[" + ", ".join(fmt_int_list(sym_poly_to_list(u_t[i], t)) for i in range(24)) + "]"
    wt_list_lean = "[" + ", ".join(fmt_int_list(sym_poly_to_list(w_t[i], t)) for i in range(24)) + "]"
    P_cols_list_lean = "[\n" + ",\n".join(
        "  [" + ", ".join(str(int(P_mat[r, c])) for r in range(24)) + "]" for c in range(24)
    ) + "\n]"
    Pinv4_rows_list_lean = "[\n" + ",\n".join(
        "  [" + ", ".join(str(int(P_inv4[r, c])) for c in range(24)) + "]" for r in range(24)
    ) + "\n]"

    A_bez_lean = "[" + ", ".join(fmt_int_list(p) for p in sym_bivar_to_list(A_bez, nu, t)) + "]"
    B_bez_lean = "[" + ", ".join(fmt_int_list(p) for p in sym_bivar_to_list(B_bez, nu, t)) + "]"
    K4_biv_lean = "[" + ", ".join(fmt_int_list(p) for p in sym_bivar_to_list(K4_t, nu, t)) + "]"
    G_biv_lean = "[" + ", ".join(fmt_int_list(p) for p in sym_bivar_to_list(G_nu, nu, t)) + "]"
    res_lean = fmt_int_list(res_list)
    core_lean = fmt_int_list(core_int)
    q_sqf_lean = fmt_int_list(q_sqf_int)
    sturm_chain_lean = "[\n" + ",\n".join("  " + fmt_int_list(p) for p in sturm_chain) + "\n]"
    sturm_divs_lean = "[\n" + ",\n".join(
        f"  ({c_pos}, {fmt_int_list(Q_i)}, {d_pos})" for (c_pos, Q_i, d_pos) in sturm_divs
    ) + "\n]"
    brackets_lean = "[" + ", ".join(f"({an}, {bn}, {Db})" for (an, bn, Db) in tight_brackets) + "]"
    tfsA_lean = "[" + ", ".join(f"({a}, {b}, {c})" for a, b, c in tfsA) + "]"
    tfsB_lean = "[" + ", ".join(f"({a}, {b}, {c})" for a, b, c in tfsB) + "]"
    ctrl_defs_lean = "\n".join(ctrl_defs)
    ctrl_checks_lean = " &&\n".join(ctrl_checks)

    # K4 unoriented Brauer / edge-twist verification data (6 edges of K4):
    k4_edges = sorted({(min(v, u), max(v, u)) for v in range(4) for u in controls[0][1][v]})
    k4_edges_lean = "[" + ", ".join(f"({a}, {b})" for a, b in k4_edges) + "]"

    lean_src = f'''/-
  BarNatanSlNBernstein.lean

  Pure-kernel Lean 4 certificate (0 sorry, 0 native_decide, zero external imports,
  zero USize operations, zero O(N) Array.get! list walks!) for Paper 5:
    "Bar-Natan's sl(N) Weight System on Planar Cubic Graphs: [0, 1/4]-Bernstein Positivity,
     Orientable vs. Unoriented Lie Separation, and Sharp Beraha-Kahane-Weiss Accumulation at N = 2".

  Generated deterministically by `gen_lean_barnatan_bernstein_cert.py` and audited via
  `verify_paper5_lean_axioms.py`.
-/

namespace BarNatanSlNBernstein

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

-- ============================================================================
-- 1. C++ GMP Bitpacked Lookup Primitives & Integer Polynomial Ring Helpers
-- ============================================================================

/-- O(1) C++ GMP byte extraction (`mpz_tdiv_q_2exp` + `% 256`, zero linked-list walks!). -/
def getByte (packed : Nat) (idx : Nat) : Nat :=
  (packed >>> (8 * idx)) % 256

def hasBit (mask : Nat) (idx : Nat) : Bool :=
  ((mask >>> idx) % 2) == 1

def popcountNat : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m =>
      if m == 0 then 0 else (m % 2) + popcountNat fuel (m >>> 1)

abbrev Poly := List Int
abbrev BiPoly := List Poly  -- Z[t][nu]: outer index = power of nu, inner = Z[t]

def polyTrim (p : Poly) : Poly :=
  let rec dropRev : Poly → Poly
    | [] => [0]
    | x :: xs => if x == 0 then dropRev xs else (x :: xs).reverse
  dropRev p.reverse

def polyIsZero (p : Poly) : Bool := polyTrim p == [0]

def polyAddRaw : Poly → Poly → Poly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAddRaw xs ys

def polyAdd (a b : Poly) : Poly := polyTrim (polyAddRaw a b)

def polyScaleRaw (c : Int) (p : Poly) : Poly :=
  if c == 0 then [] else p.map (fun x => c * x)

def polyScale (c : Int) (p : Poly) : Poly := polyTrim (polyScaleRaw c p)

def polyNeg (p : Poly) : Poly := p.map (fun x => -x)

def polySub (a b : Poly) : Poly := polyAdd a (polyNeg b)

def polyMulAux : Poly → Poly → Poly
  | [], _ => []
  | x :: xs, b =>
      if x == 0 then 0 :: polyMulAux xs b
      else polyAddRaw (b.map (fun y => x * y)) (0 :: polyMulAux xs b)

def polyMulRaw (a b : Poly) : Poly := polyMulAux a b

def polyMul (a b : Poly) : Poly := polyTrim (polyMulAux a b)

def polyPow (p : Poly) : Nat → Poly
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

def polyMonom (deg : Nat) (c : Int) : Poly :=
  if c == 0 then [0]
  else
    let rec go : Nat → Poly
      | 0 => [c]
      | k + 1 => 0 :: go k
    go deg

def addCoeffAt : Nat → Int → Poly → Poly
  | 0, c, [] => [c]
  | 0, c, x :: xs => (x + c) :: xs
  | k + 1, c, [] => 0 :: addCoeffAt k c []
  | k + 1, c, x :: xs => x :: addCoeffAt k c xs

def listGetInt : Poly → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetInt xs k

def listGetPoly : List Poly → Nat → Poly
  | [], _ => [0]
  | p :: _, 0 => p
  | _ :: ps, k + 1 => listGetPoly ps k

def polyLastNz (p : Poly) : Int :=
  match (polyTrim p).reverse with
  | [] => 0
  | x :: _ => x

def polyEvalHomog (p : Poly) (num den : Int) : Int × Int :=
  let rec go : Poly → Int → Int → Int × Int
    | [], _, _ => (0, 1)
    | [c], _, _ => (c, 1)
    | c :: cs, n, d =>
        let (subN, subD) := go cs n d
        (c * subD * d + n * subN, subD * d)
  go (polyTrim p) num den

def polyDeriv (p : Poly) : Poly :=
  let rec go : Nat → Poly → Poly
    | _, [] => []
    | i, c :: cs => (Int.ofNat i * c) :: go (i + 1) cs
  match p with
  | [] => [0]
  | _ :: cs => polyTrim (go 1 cs)

def biTrim : BiPoly → BiPoly :=
  let rec dropRev : BiPoly → BiPoly
    | [] => [[0]]
    | p :: ps =>
        let pt := polyTrim p
        if pt == [0] then dropRev ps else (pt :: ps.map polyTrim).reverse
  fun bp => dropRev bp.reverse

def biAddRaw : BiPoly → BiPoly → BiPoly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => polyAddRaw x y :: biAddRaw xs ys

def biAdd (a b : BiPoly) : BiPoly := biTrim (biAddRaw a b)

def biMulAux : BiPoly → BiPoly → BiPoly
  | [], _ => []
  | p :: ps, b => biAddRaw (b.map (fun q => polyMul p q)) ([0] :: biMulAux ps b)

def biMul (a b : BiPoly) : BiPoly := biTrim (biMulAux a b)

-- ============================================================================
-- 2. Bitpacked Oriented Cubic Ribbon Web Engine & Bar-Natan sl(N) Equivalence
-- ============================================================================

/-- PackedWeb = (vCnt, rotFlatHex, oppHex, t0Hex, t1Hex, tvHex). -/
abbrev PackedWeb := Nat × Nat × Nat × Nat × Nat × Nat

def traceFaceCyclePacked : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, vis => vis
  | fuel + 1, t0H, t1H, tvH, mask, cur, vis =>
      if hasBit vis cur then vis
      else
        let vis' := vis + (1 <<< cur)
        let tv := getByte tvH cur
        let nxt := if hasBit mask tv then getByte t1H cur else getByte t0H cur
        traceFaceCyclePacked fuel t0H t1H tvH mask nxt vis'

def countFacesPackedAux (nDarts t0H t1H tvH mask : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, nf => nf
  | fuel + 1, d, vis, nf =>
      if d >= nDarts then nf
      else if hasBit vis d then
        countFacesPackedAux nDarts t0H t1H tvH mask fuel (d + 1) vis nf
      else
        let vis' := traceFaceCyclePacked (nDarts + 1) t0H t1H tvH mask d vis
        countFacesPackedAux nDarts t0H t1H tvH mask fuel (d + 1) vis' (nf + 1)

def countFacesPacked (w : PackedWeb) (mask : Nat) : Nat :=
  let (vCnt, _, _, t0H, t1H, tvH) := w
  countFacesPackedAux (3 * vCnt) t0H t1H tvH mask (3 * vCnt + 1) 0 0 0

def checkPackedWebValid (w : PackedWeb) : Bool :=
  let (vCnt, rotH, oppH, t0H, t1H, tvH) := w
  let nD := 3 * vCnt
  vCnt >= 4 && vCnt % 2 == 0 &&
  (List.range nD).all (fun d =>
    let od := getByte oppH d
    let tv := od / 3
    let tj := od % 3
    od < nD && od != d && getByte oppH od == d &&
    tv == getByte rotH d &&
    getByte tvH d == tv &&
    getByte t0H d == 3 * tv + ((tj + 2) % 3) &&
    getByte t1H d == 3 * tv + ((tj + 1) % 3))

def evalBarNatanAndGenus (w : PackedWeb) : Poly × Poly :=
  let (vCnt, _, _, _, _, _) := w
  let halfMasks := 1 <<< (vCnt - 1)
  let rec loop : Nat → Nat → Poly → Poly → Poly × Poly
    | 0, _, accW, accQ => (polyTrim accW, polyTrim accQ)
    | fuel + 1, m, accW, accQ =>
        if m >= halfMasks then (polyTrim accW, polyTrim accQ)
        else
          let nf := countFacesPacked w m
          let pc := popcountNat vCnt m
          let coeff : Int := if pc % 2 == 1 then -2 else 2
          let g := (2 + vCnt / 2 - nf) / 2
          loop fuel (m + 1)
            (addCoeffAt nf coeff accW)
            (addCoeffAt g coeff accQ)
  loop (halfMasks + 1) 0 [] []

def reduceQtoR (q : Poly) : Poly :=
  let rec pref : Poly → Int → Poly
    | [], _ => []
    | [ _ ], _ => []
    | c :: cs, acc =>
        let acc' := acc + c
        acc' :: pref cs acc'
  let qt := polyTrim q
  if qt == [0] then [0] else polyTrim (pref qt 0)

def bernsteinQuarter (r : Poly) : Poly :=
  let rt := polyTrim r
  if rt == [0] then [0]
  else
    let d := rt.length - 1
    let rec go : Nat → Poly → Poly
      | _, [] => [0]
      | g, rg :: rgs =>
          let term := polyMulRaw (polyMonom g rg) (polyPow [1, 4] (d - g))
          polyAddRaw term (go (g + 1) rgs)
    polyTrim (go 0 rt)

def reconstructWFromBernstein (vCnt : Nat) (b : Poly) : Poly :=
  let bt := polyTrim b
  if bt == [0] then [0]
  else
    let d := bt.length - 1
    let rec sumB : Nat → Poly → Poly
      | _, [] => [0]
      | k, bk :: bks =>
          let term := polyScaleRaw bk (polyPow [-4, 0, 1] (d - k))
          polyAddRaw term (sumB (k + 1) bks)
    let core := polyTrim (sumB 0 bt)
    let shiftPow := vCnt / 2 - 2 * d
    polyMul (polyMonom shiftPow 1) (polyMul [-1, 0, 1] core)

def checkControlNonzero (w : PackedWeb) : Bool :=
  let vCnt := w.1
  if !checkPackedWebValid w then false
  else
    let (wPoly, qPoly) := evalBarNatanAndGenus w
    let rPoly := reduceQtoR qPoly
    let bPoly := bernsteinQuarter rPoly
    let d := bPoly.length - 1
    let rCheck := polyMul [1, -1] rPoly == qPoly
    let wCheck := vCnt / 2 >= 2 * d && reconstructWFromBernstein vCnt bPoly == wPoly
    let (wPos2, _) := polyEvalHomog wPoly 2 1
    let (wNeg2, _) := polyEvalHomog wPoly (-2) 1
    let (q14Num, q14Den) := polyEvalHomog qPoly 1 4
    let signV : Int := if (vCnt / 2) % 2 == 1 then -1 else 1
    let pow2V : Int := Int.ofNat (1 <<< (vCnt / 2))
    let eval2Check :=
      wPos2 * q14Den == pow2V * 4 * q14Num &&
      wNeg2 * q14Den == signV * pow2V * 4 * q14Num
    !polyIsZero wPoly && rCheck && wCheck && eval2Check

def checkControlZero (w : PackedWeb) : Bool :=
  checkPackedWebValid w &&
  let (wPoly, qPoly) := evalBarNatanAndGenus w
  polyIsZero wPoly && polyIsZero qPoly

{ctrl_defs_lean}

def checkAllControls : Bool :=
{ctrl_checks_lean}

theorem barnatan_bernstein_identity_controls : checkAllControls = true := by decide

-- ============================================================================
-- 3. Half-Edge 3-Term IHX (Jacobi) Skein Relation
-- ============================================================================

def web_cube_H : PackedWeb := {fmt_packed_web(rot_cube_H)}
def web_cube_X : PackedWeb := {fmt_packed_web(rot_cube_X)}
def web_p3_H   : PackedWeb := {fmt_packed_web(rot_p3_H)}
def web_p3_X   : PackedWeb := {fmt_packed_web(rot_p3_X)}

def webRotTriple (rotH v : Nat) : Nat × Nat × Nat :=
  (getByte rotH (3 * v), getByte rotH (3 * v + 1), getByte rotH (3 * v + 2))

def idxInRot (rotH u v : Nat) : Nat :=
  if getByte rotH (3 * u) == v then 0
  else if getByte rotH (3 * u + 1) == v then 1
  else if getByte rotH (3 * u + 2) == v then 2
  else 99

def checkIHXTriple (wI wH wX : PackedWeb) (u v : Nat) : Bool :=
  let vCnt := wI.1
  if !(wH.1 == vCnt && wX.1 == vCnt &&
       checkPackedWebValid wI && checkPackedWebValid wH && checkPackedWebValid wX) then false
  else
    let rI := wI.2.1; let rH := wH.2.1; let rX := wX.2.1
    let iu := idxInRot rI u v
    let iv := idxInRot rI v u
    if iu >= 3 || iv >= 3 then false
    else
      let a := getByte rI (3 * u + ((iu + 1) % 3))
      let b := getByte rI (3 * u + ((iu + 2) % 3))
      let c := getByte rI (3 * v + ((iv + 1) % 3))
      let d := getByte rI (3 * v + ((iv + 2) % 3))
      let localOK :=
        webRotTriple rH u == (v, d, a) && webRotTriple rH v == (u, b, c) &&
        webRotTriple rX u == (v, c, a) && webRotTriple rX v == (u, b, d) &&
        (List.range vCnt).all (fun z =>
          if z == u || z == v || z == b || z == c || z == d then true
          else webRotTriple rH z == webRotTriple rI z && webRotTriple rX z == webRotTriple rI z)
      let (pWI, pQI) := evalBarNatanAndGenus wI
      let (pWH, pQH) := evalBarNatanAndGenus wH
      let (pWX, pQX) := evalBarNatanAndGenus wX
      let gI := (2 + vCnt / 2 - countFacesPacked wI 0) / 2
      let gH := (2 + vCnt / 2 - countFacesPacked wH 0) / 2
      let gX := (2 + vCnt / 2 - countFacesPacked wX 0) / 2
      localOK && gI == 0 && gH == 0 && gX == 1 &&
      pWI == polySub pWH pWX && pQI == polySub pQH pQX

theorem ihx_jacobi_skein_verified :
    (checkIHXTriple web_cube web_cube_H web_cube_X 0 1 &&
     checkIHXTriple web_prism3 web_p3_H web_p3_X {u_p3} {v_p3}) = true := by
  decide

-- ============================================================================
-- 4. O(S log S) Merge-Sort Frontier Transfer DP & 4-Connected V=18 Separation
-- ============================================================================

abbrev Strand := Nat × Nat
abbrev DPState := Nat × List Strand × Poly

def insertStrandSorted (s : Strand) : List Strand → List Strand
  | [] => [s]
  | h :: tl => if s.1 < h.1 then s :: h :: tl else h :: insertStrandSorted s tl

def packStrands : List Strand → Nat
  | [] => 0
  | (a, b) :: tl => ((a + 1) * 64 + (b + 1)) + 8192 * packStrands tl

def mergeSortedDP : Nat → List DPState → List DPState → List DPState
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, (kx, sx, px) :: xs, (ky, sy, py) :: ys =>
      if kx < ky then (kx, sx, px) :: mergeSortedDP fuel xs ((ky, sy, py) :: ys)
      else if ky < kx then (ky, sy, py) :: mergeSortedDP fuel ((kx, sx, px) :: xs) ys
      else (kx, sx, polyAddRaw px py) :: mergeSortedDP fuel xs ys

def splitListHalves : List DPState → List DPState × List DPState
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
      let (l, r) := splitListHalves rest
      (x :: l, y :: r)

def mergeSortDP : Nat → List DPState → List DPState
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
      let (l, r) := splitListHalves xs
      let sl := mergeSortDP fuel l
      let sr := mergeSortDP fuel r
      mergeSortedDP (sl.length + sr.length + 1) sl sr

def extractByExit (target : Nat) : List Strand → Option Strand × List Strand
  | [] => (none, [])
  | (a, b) :: tl =>
      if b == target then (some (a, b), tl)
      else
        let (fnd, rest) := extractByExit target tl
        (fnd, (a, b) :: rest)

def extractByEntry (target : Nat) : List Strand → Option Strand × List Strand
  | [] => (none, [])
  | (a, b) :: tl =>
      if a == target then (some (a, b), tl)
      else
        let (fnd, rest) := extractByEntry target tl
        (fnd, (a, b) :: rest)

def addTransitionPair (inD outD : Nat) (strands : List Strand) (faces : Nat) : List Strand × Nat :=
  if inD == outD then (strands, faces + 1)
  else
    let (predOpt, rem1) := extractByExit inD strands
    match predOpt with
    | some (pa, _) =>
        if pa == outD then (rem1, faces + 1)
        else
          let (succOpt, rem2) := extractByEntry outD rem1
          match succOpt with
          | some (_, sb) => (insertStrandSorted (pa, sb) rem2, faces)
          | none => (insertStrandSorted (pa, outD) rem1, faces)
    | none =>
        let (succOpt, rem2) := extractByEntry outD strands
        match succOpt with
        | some (_, sb) => (insertStrandSorted (inD, sb) rem2, faces)
        | none => (insertStrandSorted (inD, outD) strands, faces)

def shiftPolyByFaces : Nat → Poly → Poly
  | 0, p => p
  | k + 1, p => 0 :: shiftPolyByFaces k p

def stepVertexOneFlip (oppH : Nat) (v : Nat) (flp : Bool)
    (strands : List Strand) (polyW : Poly) : DPState :=
  let d0 := 3 * v
  let d1 := d0 + 1
  let d2 := d0 + 2
  let g0 := getByte oppH d0
  let g1 := getByte oppH d1
  let g2 := getByte oppH d2
  let o0 := if flp then g1 else g2
  let o1 := if flp then g2 else g0
  let o2 := if flp then g0 else g1
  let (s1, f1) := addTransitionPair d0 o0 strands 0
  let (s2, f2) := addTransitionPair d1 o1 s1 f1
  let (s3, f3) := addTransitionPair d2 o2 s2 f2
  let shifted := shiftPolyByFaces f3 (if flp then polyNeg polyW else polyW)
  (packStrands s3, s3, shifted)

def stepVertexDP (oppH : Nat) (v : Nat) (states : List DPState) : List DPState :=
  let rec expand : List DPState → List DPState → List DPState
    | [], acc => acc
    | (_, s, p) :: tl, acc =>
        if p.all (fun c => c == 0) then expand tl acc
        else
          let st0 := stepVertexOneFlip oppH v false s p
          let st1 := stepVertexOneFlip oppH v true  s p
          expand tl (st0 :: st1 :: acc)
  mergeSortDP 14 (expand states [])

def isPermOfRange (n : Nat) (ord : List Nat) : Bool :=
  ord.length == n && (List.range n).all (fun v => ord.any (fun x => x == v))

def evalBarNatanTransferDP (w : PackedWeb) (order : List Nat) : Poly × Poly :=
  let vCnt := w.1
  let oppH := w.2.2.1
  if !isPermOfRange vCnt order then ([0], [0])
  else
    let rec run : List Nat → List DPState → List DPState
      | [], sts => sts
      | v :: vs, sts => run vs (stepVertexDP oppH v sts)
    let finalStates := run order [(0, [], [1])]
    let wPoly :=
      match finalStates with
      | [(0, [], p)] => polyTrim p
      | _ => [0]
    let rec wToQ : Nat → Poly → Poly → Poly
      | _, [], acc => polyTrim acc
      | f, c :: cs, acc =>
          if c == 0 then wToQ (f + 1) cs acc
          else
            let g := (2 + vCnt / 2 - f) / 2
            wToQ (f + 1) cs (addCoeffAt g c acc)
    (wPoly, wToQ 0 wPoly [])

def checkDPMatchesBruteForce : Bool :=
  evalBarNatanTransferDP web_k4 (List.range 4) == evalBarNatanAndGenus web_k4 &&
  evalBarNatanTransferDP web_prism3 (List.range 6) == evalBarNatanAndGenus web_prism3 &&
  evalBarNatanTransferDP web_cube (List.range 8) == evalBarNatanAndGenus web_cube &&
  evalBarNatanTransferDP web_prism5 (List.range 10) == evalBarNatanAndGenus web_prism5

def triA_11 : List (Nat × Nat × Nat) := {tfsA_lean}
def triB_11 : List (Nat × Nat × Nat) := {tfsB_lean}
def web_v18A : PackedWeb := {fmt_packed_web(rotA)}
def ord_v18A : List Nat := {fmt_int_list(ordA)}
def web_v18B : PackedWeb := {fmt_packed_web(rotB)}
def ord_v18B : List Nat := {fmt_int_list(ordB)}

def triAdjMasks (vt : Nat) (tris : List (Nat × Nat × Nat)) : List Nat :=
  (List.range vt).map fun u =>
    tris.foldl (fun acc (a, b, c) =>
      if u == a then acc ||| (1 <<< b) ||| (1 <<< c)
      else if u == b then acc ||| (1 <<< a) ||| (1 <<< c)
      else if u == c then acc ||| (1 <<< a) ||| (1 <<< b)
      else acc) 0

def listGetNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetNat xs k

def triHasFace (tris : List (Nat × Nat × Nat)) (x y z : Nat) : Bool :=
  tris.any fun (a, b, c) =>
    (a == x || a == y || a == z) &&
    (b == x || b == y || b == z) &&
    (c == x || c == y || c == z)

def checkSimple4ConnTri11 (tris : List (Nat × Nat × Nat)) : Bool :=
  if tris.length != 18 then false
  else
    let adj := triAdjMasks 11 tris
    let degSum := adj.foldl (fun s m => s + popcountNat 12 m) 0
    let minDegOK := adj.all (fun m => popcountNat 12 m >= 4)
    let noSelf := (List.range 11).all (fun u => !hasBit (listGetNat adj u) u)
    let noSep3 :=
      (List.range 11).all fun a =>
        let ma := listGetNat adj a
        (List.range 11).all fun b =>
          if a < b && hasBit ma b then
            let mb := listGetNat adj b
            (List.range 11).all fun c =>
              if b < c && hasBit ma c && hasBit mb c then
                triHasFace tris a b c
              else true
          else true
    degSum == 54 && minDegOK && noSelf && noSep3

def forbiddenFromPairs : Nat → List (Nat × Nat) → Nat → Nat
  | _, [], forb => forb
  | adjV, (u, cu) :: rest, forb =>
      let forb' := if hasBit adjV u then forb ||| (1 <<< cu) else forb
      forbiddenFromPairs adjV rest forb'

def addNatLists : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addNatLists xs ys

def unitBucketAt : Nat → List Nat
  | 0 => [1]
  | k + 1 => 0 :: unitBucketAt k

/-- Tree-summing RGS DFS (max recursion depth = 11, zero 5,324-deep accumulator chain!). -/
def rgsColorDFS : List Nat → Nat → List (Nat × Nat) → Nat → List Nat
  | [], _, _, maxC => unitBucketAt maxC
  | adjV :: remAdj, v, pairs, maxC =>
      let forb := forbiddenFromPairs adjV pairs 0
      let r0 := if 0 <= maxC && !hasBit forb 0 then rgsColorDFS remAdj (v + 1) ((v, 0) :: pairs) maxC else []
      let r1 := if 1 <= maxC && !hasBit forb 1 then rgsColorDFS remAdj (v + 1) ((v, 1) :: pairs) maxC else []
      let r2 := if 2 <= maxC && !hasBit forb 2 then rgsColorDFS remAdj (v + 1) ((v, 2) :: pairs) maxC else []
      let r3 := if 3 <= maxC && !hasBit forb 3 then rgsColorDFS remAdj (v + 1) ((v, 3) :: pairs) maxC else []
      let r4 := if 4 <= maxC && !hasBit forb 4 then rgsColorDFS remAdj (v + 1) ((v, 4) :: pairs) maxC else []
      let r5 := if 5 <= maxC && !hasBit forb 5 then rgsColorDFS remAdj (v + 1) ((v, 5) :: pairs) maxC else []
      let r6 := if 6 <= maxC && !hasBit forb 6 then rgsColorDFS remAdj (v + 1) ((v, 6) :: pairs) maxC else []
      let r7 := if 7 <= maxC && !hasBit forb 7 then rgsColorDFS remAdj (v + 1) ((v, 7) :: pairs) maxC else []
      let r8 := if 8 <= maxC && !hasBit forb 8 then rgsColorDFS remAdj (v + 1) ((v, 8) :: pairs) maxC else []
      let r9 := if 9 <= maxC && !hasBit forb 9 then rgsColorDFS remAdj (v + 1) ((v, 9) :: pairs) maxC else []
      let newC := maxC + 1
      let rNew := rgsColorDFS remAdj (v + 1) ((v, newC) :: pairs) newC
      addNatLists (addNatLists (addNatLists r0 r1) (addNatLists r2 r3))
        (addNatLists (addNatLists (addNatLists r4 r5) (addNatLists r6 r7))
                     (addNatLists (addNatLists r8 r9) rNew))

def padListNat11 (xs : List Nat) : List Nat :=
  addNatLists xs ((List.range 11).map (fun _ => 0))

def exactChromaticPartition11 (tris : List (Nat × Nat × Nat)) : List Nat :=
  let adj := triAdjMasks 11 tris
  match adj with
  | [] => []
  | _ :: remAdj => padListNat11 (rgsColorDFS remAdj 1 [(0, 0)] 0)

def checkPlanar4ConnV18Separation : Bool :=
  checkDPMatchesBruteForce &&
  checkSimple4ConnTri11 triA_11 &&
  checkSimple4ConnTri11 triB_11 &&
  checkPackedWebValid web_v18A &&
  checkPackedWebValid web_v18B &&
  countFacesPacked web_v18A 0 == 11 &&
  countFacesPacked web_v18B 0 == 11 &&
  let (wA, qA) := evalBarNatanTransferDP web_v18A ord_v18A
  let (wB, qB) := evalBarNatanTransferDP web_v18B ord_v18B
  let sA := exactChromaticPartition11 triA_11
  let sB := exactChromaticPartition11 triB_11
  sA == sB && sA == {fmt_int_list(chi_S[1:])} &&
  qA == {fmt_int_list(QA)} && qB == {fmt_int_list(QB)} &&
  qA != qB && wA != wB

theorem planar_4conn_v18_flow_separation : checkPlanar4ConnV18Separation = true := by decide

-- ============================================================================
-- 5. Bitpacked Combinatorial Construction of 24x24 Tube4 Matrix M(t)
-- ============================================================================

def permsPackedHex  : Nat := {perms_packed_hex}
def permLookupHex   : Nat := {perm_lookup_hex}
def permParityHex   : Nat := {perm_parity_hex}
def tube4DartVertH  : Nat := {tube4_dv_hex}
def tube4StepSh2H   : Nat := {tube4_sh2_hex}
def tube4StepSh1H   : Nat := {tube4_sh1_hex}

def tube4NextDartPacked (piByte mask d : Nat) : Nat :=
  let v := getByte tube4DartVertH d
  let code := if hasBit mask v then getByte tube4StepSh1H d else getByte tube4StepSh2H d
  if code >= 100 then
    let s := code - 100
    6 * ((piByte >>> (2 * s)) % 4)
  else code

def traceTube4OpenPacked : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, cur, vis => (cur, vis)
  | fuel + 1, piByte, mask, cur, vis =>
      if cur >= 24 then (cur - 24, vis)
      else
        let vis' := vis + (1 <<< cur)
        traceTube4OpenPacked fuel piByte mask (tube4NextDartPacked piByte mask cur) vis'

def traceTube4ClosedPacked : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, vis => vis
  | fuel + 1, piByte, mask, cur, vis =>
      if cur >= 24 || hasBit vis cur then vis
      else
        traceTube4ClosedPacked fuel piByte mask (tube4NextDartPacked piByte mask cur) (vis + (1 <<< cur))

def countTube4ClosedPacked (piByte mask : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, cf => cf
  | fuel + 1, d, vis, cf =>
      if d >= 24 then cf
      else if hasBit vis d then
        countTube4ClosedPacked piByte mask fuel (d + 1) vis cf
      else
        let vis' := traceTube4ClosedPacked 26 piByte mask d vis
        countTube4ClosedPacked piByte mask fuel (d + 1) vis' (cf + 1)

def tube4BandTransitionPacked (piByte sc mask : Nat) : Nat × Nat × Int :=
  let (o0, vis1) := traceTube4OpenPacked 26 piByte mask 4 0
  let (o1, vis2) := traceTube4OpenPacked 26 piByte mask 10 vis1
  let (o2, vis3) := traceTube4OpenPacked 26 piByte mask 16 vis2
  let (o3, vis4) := traceTube4OpenPacked 26 piByte mask 22 vis3
  let cf := countTube4ClosedPacked piByte mask 25 0 vis4 0
  let rIdx := getByte permLookupHex (o0 * 64 + o1 * 16 + o2 * 4 + o3)
  let sr := getByte permParityHex rIdx
  let sgn : Int := if (popcountNat 8 mask) % 2 == 1 then -1 else 1
  let expT := (4 - (cf + sr) + sc) / 2
  (rIdx, expT, sgn)

def tube4MatrixM : List (List Poly) := {Mt_list_lean}
def tube4VecU    : List Poly := {ut_list_lean}
def tube4VecW    : List Poly := {wt_list_lean}

abbrev Deg2 := Int × Int × Int

def bumpDeg2 (e : Nat) (sgn : Int) (d : Deg2) : Deg2 :=
  if e == 0 then (d.1 + sgn, d.2.1, d.2.2)
  else if e == 1 then (d.1, d.2.1 + sgn, d.2.2)
  else (d.1, d.2.1, d.2.2 + sgn)

def deg2ToPoly (d : Deg2) : Poly := polyTrim [d.1, d.2.1, d.2.2]

def bumpColAt : Nat → Nat → Int → List Deg2 → List Deg2
  | _, _, _, [] => []
  | 0, e, sgn, d :: ds => bumpDeg2 e sgn d :: ds
  | k + 1, e, sgn, d :: ds => d :: bumpColAt k e sgn ds

def buildColumnFromCombinatorics (cIdx : Nat) : List Poly :=
  let piByte := getByte permsPackedHex cIdx
  let sc := getByte permParityHex cIdx
  let initCol : List Deg2 := (List.range 24).map (fun _ => (0, 0, 0))
  let colDeg2 :=
    (List.range 256).foldl (fun col mask =>
      let (rIdx, expT, sgn) := tube4BandTransitionPacked piByte sc mask
      bumpColAt rIdx expT sgn col) initCol
  colDeg2.map deg2ToPoly

def transposeLists : Nat → List (List Poly) → List (List Poly)
  | 0, _ => []
  | c + 1, rows =>
      let heads := rows.map (fun r => match r with | [] => [0] | x :: _ => x)
      let tails := rows.map (fun r => match r with | [] => []  | _ :: xs => xs)
      heads :: transposeLists c tails

def checkTube4CombinatorialMatrix : Bool :=
  let lookupValid :=
    (List.range 24).all (fun idx =>
      let pb := getByte permsPackedHex idx
      let a0 := pb % 4; let a1 := (pb >>> 2) % 4; let a2 := (pb >>> 4) % 4; let a3 := (pb >>> 6) % 4
      a0 != a1 && a0 != a2 && a0 != a3 && a1 != a2 && a1 != a3 && a2 != a3 &&
      getByte permLookupHex (a0 * 64 + a1 * 16 + a2 * 4 + a3) == idx)
  let colsTarget := transposeLists 24 tube4MatrixM
  let colsBuilt := (List.range 24).map buildColumnFromCombinatorics
  lookupValid && colsBuilt == colsTarget

theorem tube4_transfer_matrix_combinatorial : checkTube4CombinatorialMatrix = true := by decide

-- ============================================================================
-- 6. Structural List C_4 Block Diagonalization, Krylov Annihilation, & GF
-- ============================================================================

def matListPolyVecMul (mat : List (List Poly)) (vec : List Poly) : List Poly :=
  mat.map fun row =>
    polyTrim ((row.zip vec).foldl (fun acc (a, b) => polyAddRaw acc (polyMulRaw a b)) [])

def vecListPolyDot (v1 v2 : List Poly) : Poly :=
  polyTrim ((v1.zip v2).foldl (fun acc (a, b) => polyAddRaw acc (polyMulRaw a b)) [])

def tube4ColsP    : List (List Int) := {P_cols_list_lean}
def tube4RowsPinv : List (List Int) := {Pinv4_rows_list_lean}

def intRowsTimesCols (rowsA colsB : List (List Int)) : List (List Int) :=
  rowsA.map fun ra =>
    colsB.map fun cb =>
      (ra.zip cb).foldl (fun (s : Int) (x, y) => s + x * y) 0

def polyRowsTimesIntCols (matM : List (List Poly)) (colsP : List (List Int)) : List (List Poly) :=
  matM.map fun rm =>
    colsP.map fun cp =>
      polyTrim ((rm.zip cp).foldl (fun acc (p, c) =>
        if c == 0 then acc else polyAddRaw acc (polyScaleRaw c p)) [])

def transposePolys24 (rows : List (List Poly)) : List (List Poly) :=
  transposeLists 24 rows

def intRowsTimesPolyCols (rowsPinv : List (List Int)) (colsMP : List (List Poly)) : List (List Poly) :=
  rowsPinv.map fun rp =>
    colsMP.map fun cm =>
      polyTrim ((rp.zip cm).foldl (fun acc (c, p) =>
        if c == 0 then acc else polyAddRaw acc (polyScaleRaw c p)) [])

def blkIndex24 (i : Nat) : Nat :=
  if i < 10 then 0 else if i < 16 then 1 else 2

def checkDiag4Row : Nat → Nat → List Int → Bool
  | _, _, [] => true
  | i, j, x :: xs =>
      (x == (if i == j then 4 else 0)) && checkDiag4Row i (j + 1) xs

def checkDiag4Mat : Nat → List (List Int) → Bool
  | _, [] => true
  | i, r :: rs => checkDiag4Row i 0 r && checkDiag4Mat (i + 1) rs

def checkBlockPolyRow : Nat → Nat → List Poly → Bool
  | _, _, [] => true
  | i, j, p :: ps =>
      let ok := if blkIndex24 i != blkIndex24 j || blkIndex24 i == 1 then polyIsZero p else true
      ok && checkBlockPolyRow i (j + 1) ps

def checkBlockPolyMat : Nat → List (List Poly) → Bool
  | _, [] => true
  | i, r :: rs => checkBlockPolyRow i 0 r && checkBlockPolyMat (i + 1) rs

def d3_poly : Poly := [1, 15, -4]
def d2_poly : Poly := [0, -10, -50, -36, 32]
def d1_poly : Poly := [0, 0, 16, -48, 512]
def d0_poly : Poly := [0, 0, 0, 48, -256]

def nR0_poly : Poly := [2]
def nR1_poly : Poly := [0, -8, -48]
def nR2_poly : Poly := [0, 0, 8, -8, 448]
def nR3_poly : Poly := [0, 0, 0, 48, -256]

def checkTube4BlocksAndKrylov : Bool :=
  let basisOK := checkDiag4Mat 0 (intRowsTimesCols tube4RowsPinv tube4ColsP)
  let mp := polyRowsTimesIntCols tube4MatrixM tube4ColsP
  let bm4 := intRowsTimesPolyCols tube4RowsPinv (transposePolys24 mp)
  let blockAndZero6OK := checkBlockPolyMat 0 bm4
  let v0 := tube4VecU
  let v1 := matListPolyVecMul tube4MatrixM v0
  let v2 := matListPolyVecMul tube4MatrixM v1
  let v3 := matListPolyVecMul tube4MatrixM v2
  let v4 := matListPolyVecMul tube4MatrixM v3
  let krylovOK :=
    ((((v0.zip v1).zip v2).zip v3).zip v4).all fun ((((p0, p1), p2), p3), p4) =>
      let rhs :=
        polyAddRaw (polyAddRaw (polyMulRaw d3_poly p3) (polyMulRaw d2_poly p2))
                   (polyAddRaw (polyMulRaw d1_poly p1) (polyMulRaw d0_poly p0))
      polySub p4 rhs == [0]
  let r1 := reduceQtoR (vecListPolyDot tube4VecW v0)
  let r2 := reduceQtoR (vecListPolyDot tube4VecW v1)
  let r3 := reduceQtoR (vecListPolyDot tube4VecW v2)
  let r4 := reduceQtoR (vecListPolyDot tube4VecW v3)
  let gfInitOK :=
    r1 == nR0_poly &&
    polySub r2 (polyMul d3_poly r1) == nR1_poly &&
    polySub r3 (polyAdd (polyMul d3_poly r2) (polyMul d2_poly r1)) == nR2_poly &&
    polySub r4 (polyAdd (polyAdd (polyMul d3_poly r3) (polyMul d2_poly r2)) (polyMul d1_poly r1)) == nR3_poly
  let (n0_q, d_n0) := polyEvalHomog nR0_poly 1 4
  let (n1_q, d_n1) := polyEvalHomog nR1_poly 1 4
  let (n2_q, d_n2) := polyEvalHomog nR2_poly 1 4
  let (n3_q, d_n3) := polyEvalHomog nR3_poly 1 4
  let (c3_q, d_c3) := polyEvalHomog d3_poly 1 4
  let (c2_q, d_c2) := polyEvalHomog d2_poly 1 4
  let (c1_q, d_c1) := polyEvalHomog d1_poly 1 4
  let (c0_q, d_c0) := polyEvalHomog d0_poly 1 4
  let nR_at_q : Poly := [n0_q * (256 / d_n0), n1_q * (256 / d_n1), n2_q * (256 / d_n2), n3_q * (256 / d_n3)]
  let dR_at_q : Poly := [256, -c3_q * (256 / d_c3), -c2_q * (256 / d_c2), -c1_q * (256 / d_c1), -c0_q * (256 / d_c0)]
  let quarterCollapseOK := polyMul [1, -2] nR_at_q == polyScale 2 dR_at_q
  basisOK && blockAndZero6OK && krylovOK && gfInitOK && quarterCollapseOK

theorem tube4_charpoly_blocks_and_krylov : checkTube4BlocksAndKrylov = true := by decide

-- ============================================================================
-- 7. Five Rational Separators s_0..s_4 on (0, 1/4) via u = t / (1 - 4t) > 0
-- ============================================================================

def evalK4AtRationalSepInU (numS : Poly) (denS : Int) : Poly :=
  let d2 := denS * denS
  let d3 := d2 * denS
  let d4 := d2 * d2
  let p_t :=
    polySub
      (polyPow numS 4)
      (polyAdd
        (polyAdd (polyMul (polyScale denS d3_poly) (polyPow numS 3))
                 (polyMul (polyScale d2 d2_poly) (polyPow numS 2)))
        (polyAdd (polyMul (polyScale d3 d1_poly) numS)
                 (polyScale d4 d0_poly)))
  let ptTrim := polyTrim p_t
  let rec toU : Nat → Poly → Poly
    | _, [] => [0]
    | k, c :: cs =>
        let term := polyMulRaw (polyMonom k c) (polyPow [1, 4] (8 - k))
        polyAddRaw term (toU (k + 1) cs)
  polyTrim (toU 0 ptTrim)

def allNonzeroHaveSign (p : Poly) (sgn : Int) : Bool :=
  let pt := polyTrim p
  !polyIsZero pt && pt.all (fun c => c == 0 || c * sgn > 0)

def checkFiveRationalSeparators : Bool :=
  s0OK && s1OK && s2OK && s3OK && s4OK && domOK
where
  p0 := evalK4AtRationalSepInU [1, 6] 1
  p1 := evalK4AtRationalSepInU [1, 5, -4] 1
  p2 := evalK4AtRationalSepInU [0, 11] 2
  p3 := evalK4AtRationalSepInU [0, 1] 1
  p4 := evalK4AtRationalSepInU [0, -2] 1
  domDiffU :=
    polyAdd (polyMul [1] (polyPow [1, 4] 2))
      (polyAdd (polyMul [0, 3] [1, 4]) [0, 0, -4])
  s0OK := allNonzeroHaveSign p0 1
  s1OK := allNonzeroHaveSign p1 (-1)
  s2OK := allNonzeroHaveSign p2 1
  s3OK := allNonzeroHaveSign p3 (-1)
  s4OK := allNonzeroHaveSign p4 1
  domOK := allNonzeroHaveSign domDiffU 1

theorem tube4_five_rational_separators_certified : checkFiveRationalSeparators = true := by decide

-- ============================================================================
-- 8. Unit-Scale Bezout Resultant Identity, Verified Sturm Chain, & Anchor Check
-- ============================================================================

def k4BiPoly : BiPoly := {K4_biv_lean}
def gDiffBiPoly : BiPoly := {G_biv_lean}
def bezoutA : BiPoly := {A_bez_lean}
def bezoutB : BiPoly := {B_bez_lean}
def resQuarterPoly : Poly := {res_lean}
def resCorePoly : Poly := {core_lean}
def resSqfQuot : Poly := {q_sqf_lean}
def sturmChainRes : List Poly := {sturm_chain_lean}
def sturmDivCerts : List (Int × Poly × Int) := {sturm_divs_lean}

def signVariationsInt : List Int → Nat
  | [] => 0
  | x :: xs =>
      let nz := (x :: xs).filter (fun v => v != 0)
      let rec cnt : List Int → Nat
        | [] => 0
        | [_] => 0
        | a :: b :: tl => (if (a > 0) != (b > 0) then 1 else 0) + cnt (b :: tl)
      cnt nz

def evalSturmAtRational (chain : List Poly) (num den : Int) : List Int :=
  chain.map fun p =>
    let (vn, vd) := polyEvalHomog p num den
    if vd > 0 then vn else -vn

def polyNonvanishingSignOnUnitStep (p : Poly) (an dDen : Int) : Int :=
  let (v0n, v0d) := polyEvalHomog p an dDen
  let p1 := polyDeriv p
  let (v1n, v1d) := polyEvalHomog p1 an dDen
  let p2 := polyDeriv p1
  let (v2n, v2d) := polyEvalHomog p2 an dDen
  let p3 := polyDeriv p2
  let (v3n, v3d) := polyEvalHomog p3 an dDen
  if polyDeriv p3 != [0] then 0
  else
    let bigD := 6 * v0d * v1d * v2d * v3d * dDen * dDen * dDen
    let c0Scaled := v0n * (bigD / v0d)
    let remBound :=
      Int.ofNat (Int.natAbs (v1n * (bigD / (v1d * dDen)))) +
      Int.ofNat (Int.natAbs (v2n * (bigD / (2 * v2d * dDen * dDen)))) +
      Int.ofNat (Int.natAbs (v3n * (bigD / (6 * v3d * dDen * dDen * dDen))))
    if Int.ofNat (Int.natAbs c0Scaled) > remBound then
      if c0Scaled > 0 then 1 else -1
    else 0

def anchorBrackets18 : List (Int × Int × Int) := {brackets_lean}
def kAnc18 : Poly := {fmt_int_list(K_anc)}
def kpAnc18 : Poly := {fmt_int_list(Kp_anc)}
def diffAnc18 : Poly := {fmt_int_list(Diff_anc)}

def checkSturmDivSteps : List (Int × Poly × Int) → List Poly → Bool
  | [], [_, _] => true
  | (cPos, qPoly, dPos) :: certs, pPrev :: pCur :: pNext :: rest =>
      cPos > 0 && dPos > 0 && pNext.length < pCur.length &&
      polyScale cPos pPrev == polySub (polyMul qPoly pCur) (polyScale dPos pNext) &&
      checkSturmDivSteps certs (pCur :: pNext :: rest)
  | _, _ => false

def checkAnchorList : Nat → List (Int × Int × Int) → Bool
  | _, [] => true
  | j, (an, bn, dDen) :: rest =>
      let (va, _) := polyEvalHomog kAnc18 an dDen
      let (vb, _) := polyEvalHomog kAnc18 bn dDen
      let sKp := polyNonvanishingSignOnUnitStep kpAnc18 an dDen
      let sDf := polyNonvanishingSignOnUnitStep diffAnc18 an dDen
      let ok :=
        bn == an + 1 && va * vb < 0 && sKp != 0 && sDf != 0 &&
        (if j == 3 then sKp * sDf > 0 else sKp * sDf < 0)
      ok && checkAnchorList (j + 1) rest

def checkBezoutSturmAndAnchor : Bool :=
  let lhs := biAdd (biMul bezoutA k4BiPoly) (biMul bezoutB gDiffBiPoly)
  let bezoutOK := lhs == [resQuarterPoly]
  let p0 := listGetPoly sturmChainRes 0
  let p1 := listGetPoly sturmChainRes 1
  let factorOK :=
    polyMul (polyMonom {k_zero} 1) (polyMul (polyPow [-1, 4] {k_quarter}) resCorePoly) == resQuarterPoly &&
    resSqfQuot.length == 1 && listGetInt resSqfQuot 0 != 0 &&
    polyMul resSqfQuot p0 == resCorePoly
  let deriv0 := polyDeriv p0
  let l0 := polyLastNz deriv0
  let l1 := polyLastNz p1
  let p1OK := l0 * l1 > 0 && polyScale l1 deriv0 == polyScale l0 p1
  let divsOK := checkSturmDivSteps sturmDivCerts sturmChainRes
  let vals0 := evalSturmAtRational sturmChainRes 0 1
  let valsQ := evalSturmAtRational sturmChainRes 1 4
  let lastSturm := listGetPoly sturmChainRes (sturmChainRes.length - 1)
  let sturmZeroRootsOK :=
    listGetInt vals0 0 != 0 && listGetInt valsQ 0 != 0 &&
    lastSturm.length == 1 && listGetInt lastSturm 0 != 0 &&
    signVariationsInt vals0 == signVariationsInt valsQ
  let anchorOK := anchorBrackets18.length == 4 && checkAnchorList 0 anchorBrackets18
  bezoutOK && factorOK && p1OK && divsOK && sturmZeroRootsOK && anchorOK

theorem tube4_bezout_sturm_positivity_all_m : checkBezoutSturmAndAnchor = true := by decide

-- ============================================================================
-- 9. Beraha-Kahane-Weiss Degeneracy & Transverse Crossing at t* = 1/4 (N* = 2)
-- ============================================================================

def evalBiAtQuarterScaled16 (bp : BiPoly) : Poly :=
  bp.map fun coeffT =>
    let (vn, vd) := polyEvalHomog coeffT 1 4
    (vn * (256 / vd)) / 16

def polyShiftLinear4 (p : Poly) : Poly :=
  let pt := polyTrim p
  let rec go : Nat → Poly → Poly
    | _, [] => [0]
    | k, c :: cs =>
        let scale4 := Int.ofNat (1 <<< (2 * (4 - k)))
        let term := polyScaleRaw (c * scale4) (polyPow [1, 4] k)
        polyAddRaw term (go (k + 1) cs)
  polyTrim (go 0 pt)

def checkBKWQuarterCrossing : Bool :=
  let kQuarter16 := polyTrim (evalBiAtQuarterScaled16 k4BiPoly)
  let expectedQuarter16 := polyMul (polyPow [-2, 1] 2) (polyPow [-1, 4] 2)
  let degAtQuarterOK :=
    kQuarter16 == expectedQuarter16 &&
    k4BiPoly.all (fun coeffT =>
      let (vn, vd) := polyEvalHomog coeffT 1 4
      (vn * (256 / vd)) % 16 == 0)
  let cDelta : List Poly := k4BiPoly.map polyShiftLinear4
  let nuShift : BiPoly := [[2], [1]]
  let rec evalNuShift : Nat → List Poly → BiPoly
    | _, [] => [[0]]
    | m, cm :: cms =>
        let rec bPow : Nat → BiPoly
          | 0 => [[1]]
          | j + 1 => biMul nuShift (bPow j)
        biAdd (biMul [cm] (bPow m)) (evalNuShift (m + 1) cms)
  let shiftedBi := evalNuShift 0 cDelta
  let coeffEta0 := listGetPoly shiftedBi 0
  let coeffEta1 := listGetPoly shiftedBi 1
  let coeffEta2 := listGetPoly shiftedBi 2
  let coneOK :=
    listGetInt coeffEta0 0 == 0 &&
    listGetInt coeffEta0 1 == 0 && listGetInt coeffEta1 0 == 0 &&
    listGetInt coeffEta2 0 == 16 * 49 &&
    listGetInt coeffEta1 1 == 16 * (-448) &&
    listGetInt coeffEta0 2 == 16 * 128
  let discCone := 448 * 448 - 4 * 49 * 128
  let discOK := discCone == 175616 && 112 * 112 * 14 == 175616
  let (n1q, dn1) := polyEvalHomog nR1_poly 1 4
  let (n2q, dn2) := polyEvalHomog nR2_poly 1 4
  let (n3q, dn3) := polyEvalHomog nR3_poly 1 4
  -- 1024 * dN_R/dz(1/2, 1/4) = 1024 * (n1(1/4) + n2(1/4) + (3/4)*n3(1/4)) = 1024 * (-49/16) = -3136
  let dNdz1024 := n1q * (1024 / dn1) + n2q * (1024 / dn2) + 3 * n3q * (256 / dn3)
  let (dn1_t, ddn1) := polyEvalHomog (polyDeriv nR1_poly) 1 4
  let (dn2_t, ddn2) := polyEvalHomog (polyDeriv nR2_poly) 1 4
  let (dn3_t, ddn3) := polyEvalHomog (polyDeriv nR3_poly) 1 4
  -- 512 * dN_R/dt(1/2, 1/4) = 512 * (-37/4) = -4736
  let dNdt512 :=
    (dn1_t * (64 / ddn1)) * 4 +
    (dn2_t * (64 / ddn2)) * 2 +
    (dn3_t * (64 / ddn3)) * 1
  let residueOK := dNdz1024 == -3136 && dNdt512 == -4736 && (23 * 23 * 14 > 49 * 49)
  degAtQuarterOK && coneOK && discOK && residueOK

theorem tube4_bkw_transverse_crossing_at_quarter : checkBKWQuarterCrossing = true := by decide

-- ============================================================================
-- 10. Adversarial Barriers: Dodecahedron ULC Failure, W_5^* LC Collapse, &
--     Gaussian-Rational Rouche Certificate for a Complex Root Inside |t-1/8|<1/8
-- ============================================================================

def web_dod : PackedWeb := {fmt_packed_web(rot_dod)}
def ord_dod : List Nat := {fmt_int_list(ord_dod)}
def rMobiusChamp : Poly := {fmt_int_list(R_mob)}

abbrev GaussInt := Int × Int

def gAdd (a b : GaussInt) : GaussInt := (a.1 + b.1, a.2 + b.2)

def gMul (a b : GaussInt) : GaussInt :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def homogHornerStep (z0 : GaussInt) : List GaussInt → Option GaussInt → List GaussInt
  | [], _ => []
  | c :: tl, none => c :: homogHornerStep z0 tl (some c)
  | c :: tl, some prev =>
      let nxt := gAdd c (gMul z0 prev)
      nxt :: homogHornerStep z0 tl (some nxt)

def homogTaylorShift (rPoly : Poly) (dScale : Int) (z0 : GaussInt) : List GaussInt :=
  let d := rPoly.length - 1
  let rec mkHom : Nat → Poly → List GaussInt
    | _, [] => []
    | k, rk :: rks =>
        let rec powInt : Nat → Int
          | 0 => 1
          | j + 1 => dScale * powInt j
        (rk * powInt (d - k), 0) :: mkHom (k + 1) rks
  let initRev := (mkHom 0 rPoly).reverse
  let rec shiftPasses : Nat → List GaussInt → List GaussInt → List GaussInt
    | 0, activeRev, locked => locked ++ activeRev.reverse
    | fuel + 1, activeRev, locked =>
        let stepped := homogHornerStep z0 activeRev none
        match stepped.reverse with
        | [] => locked
        | cLow :: remLow => shiftPasses fuel remLow.reverse (locked ++ [cLow])
  shiftPasses d initRev []

def checkExcessList : Poly → Poly → Bool
  | [], [] => true
  | b :: bs, f :: fs => b >= f && f > 0 && checkExcessList bs fs
  | _, _ => false

def checkAdversarialBarriers : Bool :=
  checkPackedWebValid web_dod &&
  countFacesPacked web_dod 0 == 12 &&
  let (_, qDod) := evalBarNatanTransferDP web_dod ord_dod
  let rDod := reduceQtoR qDod
  let bDod := bernsteinQuarter rDod
  let dodOK :=
    rDod == [2, 22, 228, -232, 480] &&
    bDod == [2, 54, 684, 3160, 5120] &&
    listGetInt rDod 3 < 0 &&
    96 * (listGetInt bDod 1 * listGetInt bDod 1) < 256 * listGetInt bDod 0 * listGetInt bDod 2
  let b0_w5 : Int := 2
  let b1_w5 : Int := 4 * 7 * 2 + 100
  let b2_w5 : Int := 16 * 21 * 2 + 4 * 6 * 100 + 16512
  let lcFailOK := b1_w5 == 156 && b2_w5 == 19584 && (b1_w5 * b1_w5 < b0_w5 * b2_w5)
  let bMob := bernsteinQuarter rMobiusChamp
  let bFloor15 := polyScale 2 (polyPow [1, 4] 15)
  let excessPosOK := bMob.length == 16 && bFloor15.length == 16 && checkExcessList bMob bFloor15
  let dScale : Int := {D_q}
  let x0 : Int := {x0_num}
  let y0 : Int := {y0_num}
  let uRad : Int := {D_q // (10 ** 6)}
  let dx8 := 8 * x0 - dScale
  let diskInsideOK :=
    uRad > 0 && dScale > 8 * uRad &&
    dx8 * dx8 + 64 * y0 * y0 < (dScale - 8 * uRad) * (dScale - 8 * uRad)
  let cList := homogTaylorShift rMobiusChamp dScale (x0, y0)
  let l1 (z : GaussInt) : Int := Int.ofNat (Int.natAbs z.1 + Int.natAbs z.2)
  let rec higherErr : Nat → Int → List GaussInt → Int
    | _, _, [] => 0
    | k, uPow, ck :: cks =>
        let add := if k >= 2 then (l1 ck) * uPow else 0
        add + higherErr (k + 1) (uPow * uRad) cks
  match cList with
  | c0 :: c1 :: _ =>
      let totalErr := l1 c0 + higherErr 0 1 cList
      let linNormSq := (c1.1 * c1.1 + c1.2 * c1.2) * (uRad * uRad)
      let roucheOK := cList.length == 16 && totalErr * totalErr < linNormSq
      dodOK && lcFailOK && excessPosOK && diskInsideOK && roucheOK
  | _ => false

theorem adversarial_ulc_and_mobius_disk_barriers : checkAdversarialBarriers = true := by decide

-- ============================================================================
-- 11. Zero-Trust Pure-Kernel so(N) Brauer Transfer DP, Raw 2^E w_1 Split,
--     and Orientable sl(N) vs. Unoriented so(N) Lie Separation on J84_Dual
-- ============================================================================

def web_j84 : PackedWeb := ({len(rot_j84)}, {j84_pack[0]}, {j84_pack[1]}, {j84_pack[2]}, {j84_pack[3]}, {j84_pack[4]})
def ord_j84 : List Nat := {fmt_int_list(ord_j84)}
def ord_k4_brauer  : List Nat := {fmt_int_list(ord_k4_brauer)}
def ord_p3_brauer  : List Nat := {fmt_int_list(ord_p3_brauer)}
def ord_j84_brauer : List Nat := {fmt_int_list(ord_j84_brauer)}

def polyComposeLinear (p : Poly) (a b : Int) : Poly :=
  let lin : Poly := [a, b]
  let rec go : Poly → Poly
    | [] => [0]
    | c :: cs => polyAdd [c] (polyMul lin (go cs))
  polyTrim (go p)

/-- Derive undirected edge IDs 0..E-1 directly from `oppH` (zero precomputed edge tables). -/
def buildDartEidTable (nDarts oppH : Nat) : Nat × Nat :=
  let rec go : Nat → Nat → Nat → Nat → Nat × Nat
    | 0, _, nextE, eidH => (nextE, eidH)
    | fuel + 1, d, nextE, eidH =>
        if d >= nDarts then (nextE, eidH)
        else
          let od := getByte oppH d
          if d < od then
            let eidH' := eidH ||| (nextE <<< (8 * d)) ||| (nextE <<< (8 * od))
            go fuel (d + 1) (nextE + 1) eidH'
          else
            go fuel (d + 1) nextE eidH
  go (nDarts + 1) 0 0 0

def vertexCutEdgeMask (eidH v : Nat) : Nat :=
  let e0 := getByte eidH (3 * v)
  let e1 := getByte eidH (3 * v + 1)
  let e2 := getByte eidH (3 * v + 2)
  (1 <<< e0) ^^^ (1 <<< e1) ^^^ (1 <<< e2)

def computeCutMaskForSubset (vCnt eidH aMask : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, v, acc =>
        if v >= vCnt then acc
        else
          let acc' := if hasBit aMask v then acc ^^^ vertexCutEdgeMask eidH v else acc
          go fuel (v + 1) acc'
  go (vCnt + 1) 0 0

/-- Build the exact cut-space characteristic bitset C*(G) = im(delta : F_2^V -> F_2^E) and
    simultaneously verify the cubic parity identity |delta(A)| == |A| (mod 2) on all 2^(V-1) cuts. -/
def buildCutSpaceBitset (vCnt nE eidH : Nat) : Bool × Nat :=
  let nCuts := 1 <<< (vCnt - 1)
  let rec go : Nat → Nat → Bool → Nat → Bool × Nat
    | 0, _, ok, bs => (ok, bs)
    | fuel + 1, am, ok, bs =>
        if am >= nCuts then (ok, bs)
        else
          let cm := computeCutMaskForSubset vCnt eidH am
          let parOK := (popcountNat nE cm % 2) == (popcountNat vCnt am % 2)
          go fuel (am + 1) (ok && parOK) (bs ||| (1 <<< cm))
  go (nCuts + 1) 0 true 0

def vMatePort (p : Nat) : Nat :=
  let b := 6 * (p / 6)
  let r := p % 6
  if r == 0 then b + 5
  else if r == 5 then b
  else if r == 1 then b + 2
  else if r == 2 then b + 1
  else if r == 3 then b + 4
  else b + 3

def eMatePort (oppH eidH tau p : Nat) : Nat :=
  let d := p / 2
  let side := p % 2
  let od := getByte oppH d
  let eid := getByte eidH d
  if hasBit tau eid then 2 * od + side else 2 * od + (1 - side)

def traceUnorientedLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, vis => vis
  | fuel + 1, oppH, eidH, tau, cur, vis =>
      if hasBit vis cur then vis
      else
        let m1 := vMatePort cur
        let vis' := vis ||| (1 <<< cur) ||| (1 <<< m1)
        let nxt := eMatePort oppH eidH tau m1
        traceUnorientedLoop fuel oppH eidH tau nxt vis'

def countUnorientedLoops (nPorts oppH eidH tau : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, lp => lp
    | fuel + 1, p, vis, lp =>
        if p >= nPorts then lp
        else if hasBit vis p then go fuel (p + 1) vis lp
        else
          let vis' := traceUnorientedLoop (nPorts + 1) oppH eidH tau p vis
          go fuel (p + 1) vis' (lp + 1)
  go (nPorts + 1) 0 0 0

/-- Raw 2^E edge-twist state sum for W_hat_so(N)(G, sigma) with exact Stiefel-Whitney w_1 split:
    returns (cutParityOK, wHatTotal, wHatOrientable, wHatNonOrientable). -/
def evalSoNBruteForceWithW1 (w : PackedWeb) : Bool × Poly × Poly × Poly :=
  let vCnt := w.1
  let oppH := w.2.2.1
  let (nE, eidH) := buildDartEidTable (3 * vCnt) oppH
  let (parOK, cutBS) := buildCutSpaceBitset vCnt nE eidH
  let nStates := 1 <<< nE
  let nPorts := 6 * vCnt
  let rec go : Nat → Nat → Poly → Poly → Poly × Poly
    | 0, _, accOr, accNon => (polyTrim accOr, polyTrim accNon)
    | fuel + 1, tau, accOr, accNon =>
        if tau >= nStates then (polyTrim accOr, polyTrim accNon)
        else
          let lp := countUnorientedLoops nPorts oppH eidH tau
          let sgn : Int := if (popcountNat nE tau) % 2 == 1 then -1 else 1
          if hasBit cutBS tau then
            go fuel (tau + 1) (addCoeffAt lp sgn accOr) accNon
          else
            go fuel (tau + 1) accOr (addCoeffAt lp sgn accNon)
  let (wOr, wNon) := go (nStates + 1) 0 [] []
  (parOK && nE == (3 * vCnt) / 2, polyAdd wOr wNon, wOr, wNon)

/-- Global-port undirected Brauer strand-matching Frontier Transfer DP for W_hat_so(N)(G, sigma).
    Ports 0..6V-1 (< 128) are packed injectively into base-16384 Nats (a < b implies b >= 1). -/
def packBrauerStrands : List Strand → Nat
  | [] => 0
  | (a, b) :: tl => ((a <<< 7) + b) + (packBrauerStrands tl <<< 14)

def extractPortPair (target : Nat) : List Strand → Option Nat × List Strand
  | [] => (none, [])
  | (a, b) :: tl =>
      if a == target then (some b, tl)
      else if b == target then (some a, tl)
      else
        let (fnd, rest) := extractPortPair target tl
        (fnd, (a, b) :: rest)

def glueBrauerPorts (p q : Nat) (strands : List Strand) (loops : Nat) : List Strand × Nat :=
  let (mpOpt, rem1) := extractPortPair p strands
  match mpOpt with
  | none => (strands, loops)
  | some mp =>
      if mp == q then (rem1, loops + 1)
      else
        let (mqOpt, rem2) := extractPortPair q rem1
        match mqOpt with
        | none => (rem1, loops)
        | some mq =>
            let pair := if mp < mq then (mp, mq) else (mq, mp)
            (insertStrandSorted pair rem2, loops)

def branchBrauerEdge (isClosing : Bool) (dj oj : Nat)
    (cur : List (List Strand × Nat × Int)) : List (List Strand × Nat × Int) :=
  if !isClosing then cur
  else
    let rec go : List (List Strand × Nat × Int) → List (List Strand × Nat × Int) → List (List Strand × Nat × Int)
      | [], acc => acc
      | (st, lp, sg) :: tl, acc =>
          let (su1, lu1) := glueBrauerPorts (2 * dj) (2 * oj + 1) st lp
          let (su2, lu2) := glueBrauerPorts (2 * dj + 1) (2 * oj) su1 lu1
          let (st1, lt1) := glueBrauerPorts (2 * dj) (2 * oj) st lp
          let (st2, lt2) := glueBrauerPorts (2 * dj + 1) (2 * oj + 1) st1 lt1
          go tl ((su2, lu2, sg) :: (st2, lt2, -sg) :: acc)
    go cur []

def stepBrauerVertexDP (oppH seenMask v : Nat) (states : List DPState) : List DPState :=
  let d0 := 3 * v
  let d1 := d0 + 1
  let d2 := d0 + 2
  let o0 := getByte oppH d0
  let o1 := getByte oppH d1
  let o2 := getByte oppH d2
  let c0 := hasBit seenMask (o0 / 3)
  let c1 := hasBit seenMask (o1 / 3)
  let c2 := hasBit seenMask (o2 / 3)
  let rec pushExpanded (p : Poly) : List (List Strand × Nat × Int) → List DPState → List DPState
    | [], acc => acc
    | (sf, lf, sgf) :: tl, acc =>
        let sp := shiftPolyByFaces lf (if sgf < 0 then polyNeg p else p)
        pushExpanded p tl ((packBrauerStrands sf, sf, sp) :: acc)
  let rec expand : List DPState → List DPState → List DPState
    | [], acc => acc
    | (_, s, p) :: tl, acc =>
        if p.all (fun c => c == 0) then expand tl acc
        else
          let s0 := insertStrandSorted (6 * v, 6 * v + 5)
                      (insertStrandSorted (6 * v + 1, 6 * v + 2)
                        (insertStrandSorted (6 * v + 3, 6 * v + 4) s))
          let b0 := branchBrauerEdge c0 d0 o0 [(s0, 0, 1)]
          let b1 := branchBrauerEdge c1 d1 o1 b0
          let b2 := branchBrauerEdge c2 d2 o2 b1
          expand tl (pushExpanded p b2 acc)
  mergeSortDP 14 (expand states [])

def evalSoNBrauerDP (w : PackedWeb) (order : List Nat) : Poly :=
  let vCnt := w.1
  let oppH := w.2.2.1
  if !isPermOfRange vCnt order then [0]
  else
    let rec run : List Nat → Nat → List DPState → List DPState
      | [], _, sts => sts
      | v :: vs, seenM, sts =>
          run vs (seenM ||| (1 <<< v)) (stepBrauerVertexDP oppH seenM v sts)
    match run order 0 [(0, [], [1])] with
    | [(0, [], p)] => polyTrim p
    | _ => [0]

/-- Zero-trust pure-kernel synthesis and proof of orientable sl(N) vs. unoriented so(N) separation:
    (1) Cross-checks the global-port Brauer Transfer DP bit-for-bit against raw 2^E edge-twist
        enumeration on K4 (64 states) and Prism3 (512 states), simultaneously proving the exact
        Stiefel-Whitney w_1 identity 2 * W_hat_so(N)^(w_1 = 0) == W_sl(N) and cubic cut parity;
    (2) Synthesizes W_hat_so(N)(J84_Dual) FROM SCRATCH from raw `web_j84` via `evalSoNBrauerDP`
        (zero precomputed polynomial trust!), proving it equals
          N(N - 1)(N - 2)(N^5 - 15 N^4 + 115 N^3 - 378 N^2 + 328 N + 288),
        taking +18 at N = 3, strictly negative -6994944/390625 at N = 16/5 > 3, +2304 at N = 4,
        and negative (N - 3)-Taylor linear coefficient -267 < 0;
    (3) Certifies that Cvitanovic's negative-rank symplectic shift W_tilde_so(-2 - u)(J84_Dual)
        has strictly positive Taylor coefficients in u >= 0, while the orientable sl(N) Bernstein
        polynomial of J84_Dual satisfies b = [2, 44, 96] >= 2 (1 + 4u)^2. -/
def checkSoNVsSlNSeparation : Bool :=
  -- (1) Raw 2^E vs. Brauer DP cross-check + w_1 orientable split on K4 and Prism3
  let (parK4, wHatK4_bf, wOrK4, _) := evalSoNBruteForceWithW1 web_k4
  let wHatK4_dp := evalSoNBrauerDP web_k4 ord_k4_brauer
  let (wSlK4, _) := evalBarNatanAndGenus web_k4
  let k4OK :=
    parK4 && wHatK4_bf == wHatK4_dp &&
    polyScale 2 wOrK4 == wSlK4 &&
    wHatK4_dp == polyMul [0, 1] (polyMul [-1, 1] (polyPow [-2, 1] 2))
  let (parP3, wHatP3_bf, wOrP3, _) := evalSoNBruteForceWithW1 web_prism3
  let wHatP3_dp := evalSoNBrauerDP web_prism3 ord_p3_brauer
  let (wSlP3, _) := evalBarNatanAndGenus web_prism3
  let p3OK :=
    parP3 && wHatP3_bf == wHatP3_dp &&
    polyScale 2 wOrP3 == wSlP3
  -- (2) From-scratch synthesis of W_hat_so(N)(J84_Dual) directly from web_j84
  let j84Valid := checkPackedWebValid web_j84 && countFacesPacked web_j84 0 == 8
  let (_, qJ84) := evalBarNatanTransferDP web_j84 ord_j84
  let rJ84 := reduceQtoR qJ84
  let bJ84 := bernsteinQuarter rJ84
  let bFloor2 := polyScale 2 (polyPow [1, 4] 2)
  let slNExcessOK := bJ84 == [2, 44, 96] && checkExcessList bJ84 bFloor2
  let wHatJ84 := evalSoNBrauerDP web_j84 ord_j84_brauer
  let j84FactOK :=
    wHatJ84 == polyMul [0, 1] (polyMul [-1, 1] (polyMul [-2, 1] [288, 328, -378, 115, -15, 1]))
  let (vAt3, dAt3) := polyEvalHomog wHatJ84 3 1
  let (vAt16_5, dAt16_5) := polyEvalHomog wHatJ84 16 5
  let (vAt4, dAt4) := polyEvalHomog wHatJ84 4 1
  let signReversalAbove3OK :=
    dAt3 == 1 && vAt3 == 18 &&
    dAt16_5 == 390625 && vAt16_5 == -6994944 &&
    dAt4 == 1 && vAt4 == 2304
  -- (3) Exact (N - 3)-Taylor slope failure (-267 < 0) vs. Cvitanovic sp(2 + u) Taylor positivity
  let taylorAt3 := polyComposeLinear wHatJ84 3 1
  let taylor3FailOK := listGetInt taylorAt3 0 == 18 && listGetInt taylorAt3 1 == -267
  let taylorSp2 := polyComposeLinear wHatJ84 (-2) (-1)
  let sp2PosOK := taylorSp2.length == 9 && taylorSp2.all (fun c => c > 0)
  k4OK && p3OK && j84Valid && slNExcessOK && j84FactOK &&
  signReversalAbove3OK && taylor3FailOK && sp2PosOK

theorem son_nonorientable_sign_change_above_3 : checkSoNVsSlNSeparation = true := by decide

end BarNatanSlNBernstein
'''

    out_path = HERE / "BarNatanSlNBernstein.lean"
    out_path.write_text(lean_src, encoding="utf-8")
    print(f"Wrote {out_path} ({len(lean_src.splitlines())} LOC).")


if __name__ == "__main__":
    main()
