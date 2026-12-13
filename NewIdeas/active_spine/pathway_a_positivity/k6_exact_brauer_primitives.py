#!/usr/bin/env python3
"""
Torch-Free & NetworkX-Free Exact Integer / Rational Symplectic Brauer Primitives for k <= 6
(`NewIdeas/active_spine/pathway_a_positivity/k6_exact_brauer_primitives.py`)
===========================================================================================

Provides self-contained, zero-floating-point-trust combinatorial and linear-algebraic primitives
(depending ONLY on the Python standard library + `numpy`) for exact k-tangle Brauer evaluation,
antisymmetric 2-regular multigraph orbit bases B_k, fraction-free Bareiss symmetric inertia,
strict counter-clockwise disk-planarity verification, and USp(4) kernel extraction.
"""
from __future__ import annotations

from collections import defaultdict, deque
from fractions import Fraction
import math

import numpy as np

MODP1 = 1_000_000_007
MODP2 = 1_000_000_009


class CubicTangle:
    """
    Oriented cubic ribbon tangle with `n` internal trivalent vertices (darts 0..3n-1) and
    `k` boundary legs 0..k-1 in cyclic order around partial D^2.
    """

    def __init__(self, name: str, k: int, n: int, opp: list[int], is_planar: bool = True):
        self.name = name
        self.k = k
        self.n = n
        self.opp = list(opp)
        self.is_planar = is_planar
        assert len(self.opp) == 3 * n
        ext_dart = [-1] * k
        for d, o in enumerate(self.opp):
            if o < 0:
                s = -o - 1
                assert 0 <= s < k and ext_dart[s] == -1, f"Bad ext leg {s} in {name}"
                ext_dart[s] = d
            else:
                assert 0 <= o < 3 * n and o != d and self.opp[o] == d, f"Bad opp at {d} in {name}"
        assert all(d >= 0 for d in ext_dart), f"Missing ext leg in {name}"
        self.ext_dart = ext_dart

    def is_connected_and_internally_bridgeless(self) -> tuple[bool, bool]:
        if self.n == 0:
            return (self.k == 2, True)
        adj = [[] for _ in range(self.n)]
        int_edges = []
        for d, o in enumerate(self.opp):
            if o >= 0 and d < o:
                u, v = d // 3, o // 3
                eid = len(int_edges)
                int_edges.append((u, v))
                adj[u].append((v, eid))
                adj[v].append((u, eid))
        vis = [False] * self.n
        q = deque([0])
        vis[0] = True
        while q:
            u = q.popleft()
            for v, _ in adj[u]:
                if not vis[v]:
                    vis[v] = True
                    q.append(v)
        if not all(vis):
            return (False, False)
        ext_count = [0] * self.n
        for d in self.ext_dart:
            ext_count[d // 3] += 1
        for skip_eid, (eu, ev) in enumerate(int_edges):
            vis2 = [False] * self.n
            q2 = deque([eu])
            vis2[eu] = True
            e_cnt = 0
            while q2:
                u = q2.popleft()
                e_cnt += ext_count[u]
                for v, eid in adj[u]:
                    if eid != skip_eid and not vis2[v]:
                        vis2[v] = True
                        q2.append(v)
            if not vis2[ev]:
                other_cnt = self.k - e_cnt
                if e_cnt <= 1 or other_cnt <= 1:
                    return (True, False)
        return (True, True)


def verify_strict_ccw_disk_planar(t: CubicTangle) -> tuple[bool, int, int]:
    """Exact Euler spherical-capping certificate that `t` embeds cleanly in D^2 with CCW legs 0..k-1."""
    k, n = t.k, t.n
    tot_darts = 3 * n + k
    assert tot_darts % 2 == 0
    opp_cap = list(t.opp) + [0] * k
    for s in range(k):
        ed = t.ext_dart[s]
        opp_cap[ed] = 3 * n + s
        opp_cap[3 * n + s] = ed

    adj = [set() for _ in range(n + 1)]
    for d, o in enumerate(opp_cap):
        u = d // 3 if d < 3 * n else n
        w = o // 3 if o < 3 * n else n
        adj[u].add(w)
        adj[w].add(u)
    stack = [0]
    seen = {0}
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    if len(seen) != n + 1:
        return (False, -1, 0)

    vis = [False] * tot_darts
    faces = 0
    for d0 in range(tot_darts):
        if not vis[d0]:
            faces += 1
            cur = d0
            while not vis[cur]:
                vis[cur] = True
                o = opp_cap[cur]
                if o < 3 * n:
                    v, j = divmod(o, 3)
                    cur = 3 * v + ((j + 1) % 3)
                else:
                    s = o - 3 * n
                    cur = 3 * n + ((s - 1) % k)
    chi = (n + 1) - (tot_darts // 2) + faces
    assert (2 - chi) % 2 == 0
    genus = (2 - chi) // 2
    return (genus == 0, genus, faces)


def generate_perfect_matchings(n_ports: int) -> list[tuple[int, ...]]:
    """All (n_ports-1)!! perfect matchings of 0..n_ports-1 represented as involutions."""
    res: list[tuple[int, ...]] = []

    def rec(mate: list[int], first_free: int) -> None:
        while first_free < n_ports and mate[first_free] != -1:
            first_free += 1
        if first_free == n_ports:
            res.append(tuple(mate))
            return
        for partner in range(first_free + 1, n_ports):
            if mate[partner] == -1:
                mate[first_free] = partner
                mate[partner] = first_free
                rec(mate, first_free + 1)
                mate[partner] = -1
        mate[first_free] = -1

    rec([-1] * n_ports, 0)
    return res


def multigraph_cycle_partition(k: int, m: tuple[int, ...]) -> tuple[int, ...]:
    vis = [False] * k
    parts = []
    for s in range(k):
        if not vis[s]:
            cur_leg = s
            in_side = 1
            length = 0
            while not vis[cur_leg]:
                vis[cur_leg] = True
                length += 1
                out_port = 2 * cur_leg + (1 - in_side)
                nxt_port = m[out_port]
                cur_leg = nxt_port // 2
                in_side = nxt_port % 2
            parts.append(length)
    return tuple(sorted(parts, reverse=True))


def build_antisym_orbits(k: int):
    """Construct the canonical basis B_k of (Z_2)^k-antisymmetric Brauer orbits."""
    all_m = generate_perfect_matchings(2 * k)
    good_m = [m for m in all_m if all(m[2 * s] != 2 * s + 1 for s in range(k))]
    visited: set[tuple[int, ...]] = set()
    raw_orbits = []
    for m in good_m:
        if m in visited:
            continue
        orb: dict[tuple[int, ...], int] = {}
        for mask in range(1 << k):
            sgn = -1 if (bin(mask).count("1") & 1) else 1
            perm = [2 * s + (1 - side if ((mask >> s) & 1) else side) for s in range(k) for side in range(2)]
            mp = tuple(perm[m[perm[p]]] for p in range(2 * k))
            if mp in orb:
                assert orb[mp] == sgn
            orb[mp] = sgn
            visited.add(mp)
        ctype = multigraph_cycle_partition(k, m)
        raw_orbits.append((ctype, m, orb))

    raw_orbits.sort(key=lambda x: (x[0], x[1]))
    orbits = [(m, orb, ctype) for ctype, m, orb in raw_orbits]
    m_to_orb: dict[tuple[int, ...], tuple[int, int]] = {}
    for oid, (_m, orb, _ct) in enumerate(orbits):
        for mp, sgn in orb.items():
            m_to_orb[mp] = (oid, sgn)
    return orbits, m_to_orb


def build_orbit_gram_table(k: int, orbits) -> list[list[dict[int, int]]]:
    """Exact loop-count polynomial table for 2^k * G_k^{true}(N)."""
    r = len(orbits)
    table: list[list[dict[int, int]]] = [[{} for _ in range(r)] for _ in range(r)]
    for i, (_m1_rep, orb1, _ct1) in enumerate(orbits):
        for j in range(i, r):
            m2_rep, orb2, _ct2 = orbits[j]
            acc: dict[int, int] = defaultdict(int)
            for m1, sgn1 in orb1.items():
                vis = 0
                loops = 0
                for p in range(2 * k):
                    if not ((vis >> p) & 1):
                        loops += 1
                        cur1 = p
                        while not ((vis >> cur1) & 1):
                            vis |= 1 << cur1
                            nxt2 = m2_rep[cur1]
                            nxt1 = m1[nxt2]
                            vis |= 1 << nxt2
                            cur1 = nxt1
                acc[loops] += sgn1
            scale = len(orb2)
            clean = {lp: scale * c for lp, c in acc.items() if c != 0}
            table[i][j] = table[j][i] = clean
    return table


def eval_ktangle_brauer_soN(t: CubicTangle) -> dict[tuple[int, ...], dict[int, int]]:
    """Exact Brauer (2k-1)!!-matching vector v^{so}(T; N) in Z[N]."""
    k, n = t.k, t.n
    assert n >= 1
    opp = t.opp
    adj = [set() for _ in range(n)]
    for d, o in enumerate(opp):
        if o >= 0:
            adj[d // 3].add(o // 3)
    order: list[int] = []
    placed = [False] * n
    start_v = t.ext_dart[0] // 3
    order.append(start_v)
    placed[start_v] = True
    while len(order) < n:
        best_v, best_sc = -1, -(10 ** 9)
        for v in range(n):
            if not placed[v]:
                in_deg = sum(1 for u in adj[v] if placed[u])
                ext_deg = sum(1 for j in range(3) if opp[3 * v + j] < 0)
                sc = 10 * in_deg + ext_deg
                if sc > best_sc:
                    best_sc, best_v = sc, v
        order.append(best_v)
        placed[best_v] = True

    frontier: list[int] = []
    states: dict[tuple[int, ...], dict[int, int]] = {(): {0: 1}}
    for v in order:
        v_darts = (3 * v, 3 * v + 1, 3 * v + 2)
        v_toks = tuple(min(d, opp[d]) if opp[d] >= 0 else opp[d] for d in v_darts)
        f_map = {tok: idx for idx, tok in enumerate(frontier)}
        v_tok_set = set(v_toks)
        closing_j = [j for j in range(3) if v_toks[j] >= 0 and v_toks[j] in f_map]
        opening_j = [j for j in range(3) if v_toks[j] not in f_map]
        new_frontier = sorted([tok for tok in frontier if tok not in v_tok_set] + [v_toks[j] for j in opening_j])

        k_old, k_new = len(frontier), len(new_frontier)
        base_v = 2 * k_old
        n_ports = base_v + 6
        surv_ports: list[int] = []
        for tok in new_frontier:
            if tok in f_map:
                oi = f_map[tok]
                surv_ports.extend((2 * oi, 2 * oi + 1))
            else:
                jo = v_toks.index(tok)
                surv_ports.extend((base_v + 2 * jo, base_v + 2 * jo + 1))
        local_to_new = [-1] * n_ports
        for idx, lp in enumerate(surv_ports):
            local_to_new[lp] = idx
        internal_ports = tuple(p for p in range(n_ports) if local_to_new[p] == -1)

        twist_configs: list[tuple[int, tuple[int, ...]]] = []
        for tmask in range(1 << len(closing_j)):
            sgn = 1
            em = [-1] * n_ports
            for bi, jc in enumerate(closing_j):
                oi = f_map[v_toks[jc]]
                p0, p1 = 2 * oi, 2 * oi + 1
                q0, q1 = base_v + 2 * jc, base_v + 2 * jc + 1
                if (tmask >> bi) & 1:
                    em[p0], em[q0] = q0, p0
                    em[p1], em[q1] = q1, p1
                else:
                    sgn = -sgn
                    em[p0], em[q1] = q1, p0
                    em[p1], em[q0] = q0, p1
            twist_configs.append((sgn, tuple(em)))

        v_tail = (base_v + 5, base_v + 2, base_v + 1, base_v + 4, base_v + 3, base_v + 0)
        next_states: dict[tuple[int, ...], dict[int, int]] = {}
        k_new2 = 2 * k_new
        surv_t = tuple(surv_ports)
        l2n = tuple(local_to_new)

        for mate, poly in states.items():
            sv_mate = mate + v_tail
            p_items = tuple(poly.items())
            for sgn, em in twist_configs:
                vis = 0
                nmate = [0] * k_new2
                for ni in range(k_new2):
                    cur = sv_mate[surv_t[ni]]
                    nxt = em[cur]
                    while nxt != -1:
                        vis |= (1 << cur) | (1 << nxt)
                        cur = sv_mate[nxt]
                        nxt = em[cur]
                    nmate[ni] = l2n[cur]
                add_loops = 0
                for ip in internal_ports:
                    if not ((vis >> ip) & 1):
                        add_loops += 1
                        cur = ip
                        while not ((vis >> cur) & 1):
                            nxt = em[cur]
                            vis |= (1 << cur) | (1 << nxt)
                            cur = sv_mate[nxt]
                t_nm = tuple(nmate)
                dest = next_states.get(t_nm)
                if dest is None:
                    next_states[t_nm] = {lp + add_loops: sgn * cnt for lp, cnt in p_items}
                else:
                    for lp, cnt in p_items:
                        k2 = lp + add_loops
                        nv = dest.get(k2, 0) + sgn * cnt
                        if nv == 0:
                            dest.pop(k2, None)
                        else:
                            dest[k2] = nv
                    if not dest:
                        del next_states[t_nm]
        states = next_states
        frontier = new_frontier

    assert frontier == list(range(-k, 0))
    can_to_old = [2 * (k - 1 - s) + side for s in range(k) for side in range(2)]
    old_to_can = [0] * (2 * k)
    for cp, op in enumerate(can_to_old):
        old_to_can[op] = cp
    out: dict[tuple[int, ...], dict[int, int]] = {}
    for mate_raw, dpoly in states.items():
        mate_can = tuple(old_to_can[mate_raw[can_to_old[cp]]] for cp in range(2 * k))
        out[mate_can] = dpoly
    return out


def select_basis_modp(vecs: list[list[int]], modp: int = MODP1) -> list[int]:
    if not vecs:
        return []
    A = np.array([[x % modp for x in row] for row in vecs], dtype=np.int64).T
    rows, cols = A.shape
    rk = 0
    piv_cols = []
    for c in range(cols):
        piv = -1
        for r in range(rk, rows):
            if A[r, c] != 0:
                piv = r
                break
        if piv == -1:
            continue
        piv_cols.append(c)
        if piv != rk:
            A[[rk, piv]] = A[[piv, rk]]
        inv = pow(int(A[rk, c]), modp - 2, modp)
        A[rk] = (A[rk] * inv) % modp
        for r in range(rows):
            if r != rk and A[r, c] != 0:
                A[r] = (A[r] - A[r, c] * A[rk]) % modp
        rk += 1
    return piv_cols


def exact_symmetric_inertia_frac(M: list[list[Fraction]]) -> tuple[int, int, int]:
    """Exact inertia (n_pos, n_neg, n_zero) via fraction-free Bareiss integer congruence."""
    n = len(M)
    den = 1
    for i in range(n):
        for j in range(i, n):
            d = M[i][j].denominator
            if d != 1:
                den = (den * d) // math.gcd(den, d)
    A = [[int(M[i][j] * den) for j in range(n)] for i in range(n)]
    n_pos = n_neg = n_zero = 0
    prev_d = 1
    i = 0
    while i < n:
        piv = -1
        best_abs = None
        for j in range(i, n):
            val = A[j][j]
            if val != 0:
                av = abs(val)
                if best_abs is None or av < best_abs:
                    best_abs = av
                    piv = j
        if piv >= 0:
            if piv != i:
                A[i], A[piv] = A[piv], A[i]
                for r in range(n):
                    A[r][i], A[r][piv] = A[r][piv], A[r][i]
            d = A[i][i]
            if (d > 0) == (prev_d > 0):
                n_pos += 1
            else:
                n_neg += 1
            for r in range(i + 1, n):
                ari = A[r][i]
                Ar, Ai = A[r], A[i]
                for c in range(r, n):
                    num = d * Ar[c] - ari * Ai[c]
                    assert num % prev_d == 0
                    val = num // prev_d
                    Ar[c] = val
                    A[c][r] = val
                Ar[i] = 0
                Ai[r] = 0
            prev_d = d
            i += 1
        else:
            pair = None
            for p in range(i, n):
                for q in range(p + 1, n):
                    if A[p][q] != 0:
                        pair = (p, q)
                        break
                if pair is not None:
                    break
            if pair is None:
                n_zero += n - i
                break
            p, q = pair
            for c in range(i, n):
                A[p][c] += A[q][c]
            for r in range(i, n):
                A[r][p] += A[r][q]
            assert A[p][p] != 0
    return (n_pos, n_neg, n_zero)


def perm_orbit_matrix_int(perm_legs: tuple[int, ...], orbs6, m2o6, dtype=np.int64) -> np.ndarray:
    p_port = [0] * 12
    p_inv = [0] * 12
    for s in range(6):
        ts = perm_legs[s]
        p_port[2 * s], p_port[2 * s + 1] = 2 * ts, 2 * ts + 1
        p_inv[2 * ts], p_inv[2 * ts + 1] = 2 * s, 2 * s + 1
    M = np.zeros((130, 130), dtype=dtype)
    for j, (m_rep, _o, _ct) in enumerate(orbs6):
        mp = tuple(p_port[m_rep[p_inv[q]]] for q in range(12))
        oid, sgn = m2o6[mp]
        M[oid, j] = int(sgn)
    return M


def compute_exact_int_kernel_basis_115(H2_int: np.ndarray) -> np.ndarray:
    """Compute an exact primitive integer 130 x 15 basis K_15 of ker H_6^sp(2)."""
    piv115 = select_basis_modp(H2_int.tolist(), MODP1)
    assert len(piv115) == 115
    free15 = [c for c in range(130) if c not in set(piv115)]
    A_b = [[int(H2_int[r, c]) for c in piv115 + free15] for r in piv115]
    prev_p = 1
    for k in range(115):
        if A_b[k][k] == 0:
            for i in range(k + 1, 115):
                if A_b[i][k] != 0:
                    A_b[k], A_b[i] = A_b[i], A_b[k]
                    break
        pk = A_b[k][k]
        assert pk != 0
        for i in range(k + 1, 115):
            aik = A_b[i][k]
            row_i, row_k = A_b[i], A_b[k]
            for j in range(k + 1, 130):
                num = pk * row_i[j] - aik * row_k[j]
                assert num % prev_p == 0
                row_i[j] = num // prev_p
            row_i[k] = 0
        prev_p = pk
    det115 = A_b[114][114]
    assert det115 != 0
    K15_cols = []
    for f_idx in range(15):
        col_rhs = 115 + f_idx
        xs = [0] * 115
        for k in range(114, -1, -1):
            rhs = -A_b[k][col_rhs] * det115 - sum(A_b[k][j] * xs[j] for j in range(k + 1, 115))
            assert rhs % A_b[k][k] == 0
            xs[k] = rhs // A_b[k][k]
        vec = [0] * 130
        for idx_p, cp in enumerate(piv115):
            vec[cp] = xs[idx_p]
        vec[free15[f_idx]] = det115
        g = math.gcd(*[abs(v) for v in vec if v != 0])
        K15_cols.append([v // g for v in vec])
    K15_np = np.array(K15_cols, dtype=np.int64).T
    assert not np.any(H2_int @ K15_np)
    assert len(select_basis_modp(K15_cols, MODP1)) == 15
    assert len(select_basis_modp(K15_cols, MODP2)) == 15
    return K15_np


def make_all_6_planar_gadgets() -> tuple[list[tuple[str, CubicTangle]], list[tuple[str, CubicTangle]]]:
    """
    Construct all four 2-to-2 planar boundary gadgets (`R`, `TriL`, `TriR`, `Pent2`) and both
    3-to-3 planar boundary gadgets (`Hex33`, `Bipent33`) directly from cubic ribbon dart tables,
    verifying strict CCW disk planarity and internal bridgelessness on every gadget.
    """
    specs_2to2 = [
        ("R", "Gadget_HRung", 4, 2, [-1, -2, 3, 2, -3, -4]),
        ("TriL", "Gadget_TriL", 4, 4, [-1, 8, 10, 9, -3, -4, -2, 11, 1, 3, 2, 7]),
        ("TriR", "Gadget_TriR", 4, 4, [-1, -2, 3, 2, 8, 10, -3, 11, 4, -4, 5, 7]),
        ("Pent2", "Gadget_Pent2", 4, 6, [-1, 6, 3, 2, 11, 17, 1, -2, 9, 8, 12, 4, 10, -3, 15, 14, -4, 5]),
    ]
    specs_3to3 = [
        ("Hex33", "Gadget_Hex33", 6, 6, [-1, 5, 16, -2, 8, 1, -3, 11, 4, -4, 14, 7, -5, 17, 10, -6, 2, 13]),
        (
            "Bipent33",
            "Gadget_Bipent33",
            6,
            8,
            [5, 13, 22, -1, 8, 0, -2, 11, 4, -3, 14, 7, 17, 1, 10, -4, 20, 12, -5, 23, 16, -6, 2, 19],
        ),
    ]
    out_2: list[tuple[str, CubicTangle]] = []
    for prefix, name, k, n, opp in specs_2to2:
        g = CubicTangle(name, k, n, opp, is_planar=True)
        conn, bl = g.is_connected_and_internally_bridgeless()
        ok_pl, genus, _ = verify_strict_ccw_disk_planar(g)
        assert conn and bl and ok_pl and genus == 0, f"Gadget {name} failed planar/bridgeless audit"
        out_2.append((prefix, g))

    out_3: list[tuple[str, CubicTangle]] = []
    for prefix, name, k, n, opp in specs_3to3:
        g = CubicTangle(name, k, n, opp, is_planar=True)
        conn, bl = g.is_connected_and_internally_bridgeless()
        ok_pl, genus, _ = verify_strict_ccw_disk_planar(g)
        assert conn and bl and ok_pl and genus == 0, f"Gadget {name} failed planar/bridgeless audit"
        out_3.append((prefix, g))
    return out_2, out_3


def _contract_gadget_s0_poly_int(
    gadget: CubicTangle,
    orbs6,
    m2o6: dict[tuple[int, ...], tuple[int, int]],
    is_3to3: bool,
) -> np.ndarray:
    """Exact 12-port Brauer orbit contraction of a 2-to-2 or 3-to-3 planar gadget into Z[N]^{130x130x5}."""
    vg = eval_ktangle_brauer_soN(gadget)
    if not is_3to3:
        n_ports = 20
        surv_local = (14, 15, 16, 17, 4, 5, 6, 7, 8, 9, 10, 11)
        internal_ports = (0, 1, 2, 3, 12, 13, 18, 19)
        glue_pairs = ((0, 1, 12, 13), (2, 3, 18, 19))
    else:
        n_ports = 24
        surv_local = (14, 15, 16, 17, 18, 19, 6, 7, 8, 9, 10, 11)
        internal_ports = (0, 1, 2, 3, 4, 5, 12, 13, 22, 23, 20, 21)
        glue_pairs = ((0, 1, 12, 13), (2, 3, 22, 23), (4, 5, 20, 21))

    local_to_new = [-1] * n_ports
    for ni, lp in enumerate(surv_local):
        local_to_new[lp] = ni

    glues: list[tuple[int, tuple[int, ...]]] = []
    for tmask in range(1 << len(glue_pairs)):
        sgn = 1
        em = [-1] * n_ports
        for leg_i, (p0, p1, q0, q1) in enumerate(glue_pairs):
            if (tmask >> leg_i) & 1:
                em[p0], em[q0] = q0, p0
                em[p1], em[q1] = q1, p1
            else:
                sgn = -sgn
                em[p0], em[q1] = q1, p0
                em[p1], em[q0] = q0, p1
        glues.append((sgn, tuple(em)))

    A0 = np.zeros((130, 130, 5), dtype=np.int64)
    vg_items = [(mg, tuple(pg.items())) for mg, pg in vg.items()]
    for j, (m_rep, orb_j, _ct) in enumerate(orbs6):
        col_acc: dict[int, dict[int, int]] = {}
        for mg, pg_items in vg_items:
            sv = m_rep + tuple(12 + x for x in mg)
            for gsgn, em in glues:
                vis = 0
                nm = [0] * 12
                for ni in range(12):
                    cur = sv[surv_local[ni]]
                    nxt = em[cur]
                    while nxt != -1:
                        vis |= (1 << cur) | (1 << nxt)
                        cur = sv[nxt]
                        nxt = em[cur]
                    nm[ni] = local_to_new[cur]
                hit = m2o6.get(tuple(nm))
                if hit is None:
                    continue
                i_orb, osgn = hit
                add_loops = 0
                for ip in internal_ports:
                    if not ((vis >> ip) & 1):
                        add_loops += 1
                        cur = ip
                        while not ((vis >> cur) & 1):
                            nxt = em[cur]
                            vis |= (1 << cur) | (1 << nxt)
                            cur = sv[nxt]
                dest = col_acc.setdefault(i_orb, {})
                s_tot = gsgn * osgn
                for lp, c in pg_items:
                    nl = lp + add_loops
                    dest[nl] = dest.get(nl, 0) + s_tot * c
        stab_j = 64 // len(orb_j)
        for i_orb, poly in col_acc.items():
            stab_i = 64 // len(orbs6[i_orb][1])
            for lp, c in poly.items():
                if c != 0:
                    num = c * stab_i
                    assert num % stab_j == 0
                    A0[i_orb, j, lp] = num // stab_j
    return A0


def synthesize_all_36_operators_poly_int(
    orbs6,
    m2o6: dict[tuple[int, ...], tuple[int, int]],
    C_rot: np.ndarray,
) -> tuple[list[str], np.ndarray]:
    """
    Synthesize all 36 cyclic-planar 6-tangle transfer operator polynomial matrices in Z[N]^{36x130x130x5}
    directly from their 6 planar cubic ribbon gadgets via exact 12-port Brauer orbit contraction
    (zero torch, zero networkx).
    """
    g2, g3 = make_all_6_planar_gadgets()
    C_pows = [np.eye(130, dtype=np.int64)]
    for _ in range(5):
        C_pows.append(C_pows[-1] @ C_rot.astype(np.int64))

    names: list[str] = []
    mats: list[np.ndarray] = []
    for is_3to3, group in ((False, g2), (True, g3)):
        for prefix, gadget in group:
            A0 = _contract_gadget_s0_poly_int(gadget, orbs6, m2o6, is_3to3=is_3to3)
            for s in range(6):
                Cs = C_pows[s]
                Cs_inv = C_pows[(6 - s) % 6]
                As = np.zeros((130, 130, 5), dtype=np.int64)
                for d in range(5):
                    As[:, :, d] = Cs @ A0[:, :, d] @ Cs_inv
                names.append(f"{prefix}_{s}")
                mats.append(As)
    return names, np.stack(mats, axis=0)
