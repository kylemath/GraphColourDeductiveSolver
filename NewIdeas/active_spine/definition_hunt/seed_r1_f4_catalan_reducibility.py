#!/usr/bin/env python3
"""
Route 1 Seed: Characteristic-2 (F_2 / F_4) & Stepanov Polynomials on Configuration Boundary Rings.

Tests whether F_2 / F_4 algebra yields a genuinely new, sound, compact reducibility mechanism on
planar 4-coloring configuration patches (avoiding iterative BFS or collapsing TwoConeFarkas).

1. Ground-Truth Control Gauntlet (parsed read-only from FourColor/ & route3_steinberger_r14/):
   - W_4 (r=4, m=1), W_5 (r=5, m=1), W_6 (r=6, m=1),
   - Antiprism strips [5^2] (r=6, m=2), [5^3] (r=6, m=3), cf_0=Birkhoff=[5^4] (r=6, m=4),
     [5^5] (r=6, m=5), [5^6]_strip (r=6, m=6), S_8=[5^8] (r=6, m=8),
   - H_7=[6; 5^6] (r=6, m=7), T_6=[5^6]_G132 (r=6, m=6, 12 total vertices),
   - Birkhoff collars (5,5), (5,6), (6,6), cf_1 (r=7, m=4), cf_7 (r=8, m=6),
   - RSST D & C configurations across r=8, 9, 10 (all 31 at r=10) + r=14 (cid=109, 299, 315),
   - Non-RSST Pure-D controls (10758, 10759, 10760, 10771, 69).
   Independently verifies Gauss-Bonnet, Euler face count, |S_0|, Kempe closures D_2(S_0) & D_3(S_0),
   S_init subseteq D_2(S_0) for C-configs, rank_Q(P_r), and exact integer 1-cone ZK / ghost certs.

2. Test 1A (Char-2 Single-Cone Zero-Kempe P_r mod 2 — Existence & Soundness):
   Compares rank_{F_2}(P_r|_{S_0}) vs rank_Q(P_r|_{S_0}), tests all F_2 parity-Farkas variants,
   and demonstrates unsoundness via W_5 / W_6 / [5^2] false positives + explicit planar exterior
   M_even (W_6 + Octahedron face subdivision) with N_{M_even} == 0 (mod 4) identically.

3. Test 1B (F_4 Face-Coloring Ideal + Stepanov Polynomials modulo Non-Crossing & Kempe Cubes):
   Computes exact F_4 polynomial degree of I_{bad}(x) and birkhoffW1/W2, minimum degree d* for
   I_{bad} = w_1 + w_2 in (K_1^{surv})^perp + (K_2^{surv})^perp over F_4, compares
   dim_{F_2}(U_1 cap U_2) vs dim_Q(U_1 cap U_2) across all r<=10 controls + 1000 adversarial subsets,
   and measures Kempe depth t_ZK for 1-cone ZK collapse.

4. Test 1C (Tait-Flow F_4 vs Q(omega) Nullstellensatz on Interior Edges):
   Compares exact minimal (supp*, deg*) of 1 = sum A_f h_f mod (y_e^3 - 1) over F_4 vs Q(omega)
   across W_5, [5^2], [5^3], Birkhoff, T_6, H_7, S_8, cf_1, cid=3(C), cid=25(C), cid=299(C),
   and cid=315(C) (with S_0 adversarial controls and MUS analysis).
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import lru_cache
import itertools
import math
from pathlib import Path
import random
import re
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np
from scipy.optimize import linprog


REPO = Path(__file__).resolve().parents[3]
PSF_PATH = REPO / "FourColor/PlanarSpanFarkas.lean"
TCF_PATH = REPO / "FourColor/TwoConeFarkas.lean"
P5T_PATH = REPO / "FourColor/ZeroKempe/Pure5PhaseTransition.lean"
ZKO_PATH = REPO / "FourColor/ZeroKempeObstruction.lean"
DD633_PATH = REPO / "FourColor/Discharging/DischargingData633.lean"
FTD633_PATH = REPO / "FourColor/Tangles/FastTangleData633.lean"
PURED_BANK_PATH = (
    REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/unified_pured_r14_bank_alldeg.txt"
)


# =============================================================================
# 0. EXACT ARITHMETIC PRIMITIVES (F_2, F_4, Q(omega), Z / F_p / Fraction)
# =============================================================================

F4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
F4_INV = {1: 1, 2: 3, 3: 2}


def f4_scale_bits(b1: int, bw: int, c: int) -> Tuple[int, int]:
    if c == 0:
        return 0, 0
    if c == 1:
        return b1, bw
    if c == 2:
        return bw, b1 ^ bw
    if c == 3:
        return b1 ^ bw, b1
    raise ValueError(c)


def f2_pivots(bitmasks: Sequence[int]) -> Dict[int, int]:
    pivs: Dict[int, int] = {}
    for v in bitmasks:
        x = v
        while x:
            hb = x.bit_length() - 1
            pv = pivs.get(hb)
            if pv is None:
                pivs[hb] = x
                break
            x ^= pv
    return pivs


def f2_rank_bitmasks(bitmasks: Sequence[int]) -> int:
    return len(f2_pivots(bitmasks))


def f2_rank_matrix(mat: np.ndarray) -> int:
    bms = []
    for row in mat:
        x = 0
        for j, v in enumerate(row):
            if int(v) & 1:
                x |= 1 << j
        bms.append(x)
    return f2_rank_bitmasks(bms)


def f2_in_span_bitmasks(pivs: Dict[int, int], target: int) -> bool:
    x = target
    while x:
        hb = x.bit_length() - 1
        pv = pivs.get(hb)
        if pv is None:
            return False
        x ^= pv
    return True


def f2_in_span_rows(mat: np.ndarray, target_vec: Sequence[int]) -> bool:
    bms = []
    for row in mat:
        x = 0
        for j, v in enumerate(row):
            if int(v) & 1:
                x |= 1 << j
        bms.append(x)
    pivs = f2_pivots(bms)
    t = 0
    for j, v in enumerate(target_vec):
        if int(v) & 1:
            t |= 1 << j
    return f2_in_span_bitmasks(pivs, t)


def f2_null_basis_of_bitmasks(vecs: Sequence[int], n_cols: int) -> List[int]:
    """Return bitmask basis of {w in F_2^{n_cols} : w . v == 0 mod 2 for all v in vecs}."""
    pivs = f2_pivots(vecs)
    hbs = sorted(pivs.keys())
    rref = dict(pivs)
    for hb in hbs:
        row = rref[hb]
        for hb2 in hbs:
            if hb2 < hb and ((row >> hb2) & 1):
                row ^= rref[hb2]
        rref[hb] = row
    piv_set = set(hbs)
    out = []
    for fc in range(n_cols):
        if fc in piv_set:
            continue
        w = 1 << fc
        for hb, row in rref.items():
            if (row >> fc) & 1:
                w |= 1 << hb
        out.append(w)
    return out


def f2_zassenhaus_intersection(vecs1: Sequence[int], vecs2: Sequence[int], n_cols: int) -> List[int]:
    """Return bitmask basis of Span_{F_2}(vecs1) cap Span_{F_2}(vecs2)."""
    z_vecs = [(v | (v << n_cols)) for v in vecs1] + [(v << n_cols) for v in vecs2]
    pz = f2_pivots(z_vecs)
    return [v for hb, v in pz.items() if hb < n_cols]


def mod_p_pivots_sparse(
    bitmasks: Sequence[int],
    mod: int = 1_000_000_007,
    pivs: Optional[Dict[int, Dict[int, int]]] = None,
) -> Dict[int, Dict[int, int]]:
    """Exact sparse row-echelon pivots over F_p (popcount-ordered, min-column pivot) for 0/1 bitmask rows."""
    if pivs is None:
        pivs = {}
    rows: List[Dict[int, int]] = []
    for bm in bitmasks:
        row: Dict[int, int] = {}
        tmp = bm
        while tmp:
            lsb = tmp & -tmp
            tmp ^= lsb
            row[lsb.bit_length() - 1] = 1
        rows.append(row)
    rows.sort(key=len)
    for row in rows:
        while row:
            hb = min(row.keys())
            pv = pivs.get(hb)
            if pv is None:
                inv = pow(row[hb], mod - 2, mod)
                pivs[hb] = {k: (v * inv) % mod for k, v in row.items()}
                break
            fac = row[hb]
            for k, v in pv.items():
                nv = (row.get(k, 0) - fac * v) % mod
                if nv == 0:
                    row.pop(k, None)
                else:
                    row[k] = nv
    return pivs


def mod_p_rank_sparse(bitmasks: Sequence[int], mod: int = 1_000_000_007) -> int:
    """Exact rank over F_p of 0/1 rows encoded as bitmasks."""
    return len(mod_p_pivots_sparse(bitmasks, mod))


def exact_q_rank_dense(mat: np.ndarray) -> int:
    """Exact rank over Q using Fraction RREF (for small matrices) or dual-prime check for larger."""
    m_r, n_c = mat.shape
    if m_r == 0 or n_c == 0:
        return 0
    if m_r <= 300 and n_c <= 300:
        pivs: Dict[int, Dict[int, Fraction]] = {}
        for i in range(m_r):
            row = {j: Fraction(int(mat[i, j])) for j in range(n_c) if mat[i, j] != 0}
            while row:
                hb = max(row.keys())
                pv = pivs.get(hb)
                if pv is None:
                    inv = Fraction(1) / row[hb]
                    pivs[hb] = {k: v * inv for k, v in row.items()}
                    break
                fac = row[hb]
                for k, v in pv.items():
                    nv = row.get(k, Fraction(0)) - fac * v
                    if nv == 0:
                        row.pop(k, None)
                    else:
                        row[k] = nv
        return len(pivs)
    # Cross-check two large primes (10^9+7 and 998244353)
    bms = [sum((1 << j) for j in range(n_c) if mat[i, j] != 0) for i in range(m_r)]
    r1 = mod_p_rank_sparse(bms, 1_000_000_007)
    r2 = mod_p_rank_sparse(bms, 998_244_353)
    assert r1 == r2, f"Prime rank mismatch: {r1} vs {r2}"
    return r1


def round_to_exact_int_vector(vec: np.ndarray, max_denom: int = 100_000) -> List[int]:
    fracs = [Fraction(float(x)).limit_denominator(max_denom) for x in vec]
    lcm_val = 1
    for fr in fracs:
        lcm_val = math.lcm(lcm_val, fr.denominator)
    return [int(fr * lcm_val) for fr in fracs]


# =============================================================================
# 1. RING BASIS (Proper_4(C_r)/S_4, V_4Proper(r), NC_prop(r), KempeCube r theta)
# =============================================================================

def canonical_s4(coloring: Sequence[int]) -> Tuple[int, ...]:
    mp = [-1, -1, -1, -1]
    nxt = 0
    out = []
    for c in coloring:
        m = mp[c]
        if m == -1:
            m = nxt
            mp[c] = m
            nxt += 1
        out.append(m)
    return tuple(out)


def generate_s4_proper_orbits(r: int) -> List[Tuple[int, ...]]:
    orbits: List[Tuple[int, ...]] = []
    seq = [0] * r
    seq[0] = 0
    seq[1] = 1

    def dfs(pos: int, max_used: int) -> None:
        if pos == r:
            if seq[r - 1] != 0:
                orbits.append(tuple(seq))
            return
        prev = seq[pos - 1]
        for c in range(min(3, max_used + 1) + 1):
            if c == prev or (pos == r - 1 and c == 0):
                continue
            seq[pos] = c
            dfs(pos + 1, max(max_used, c))

    dfs(2, 1)
    expected = (3**r + 15) // 24 if r % 2 == 0 else (3**r - 3) // 24
    assert len(orbits) == expected
    return orbits


def generate_v4_proper(r: int) -> List[Tuple[int, ...]]:
    out: List[Tuple[int, ...]] = []
    seq = [0] * r
    seq[0] = 0

    def dfs(pos: int) -> None:
        if pos == r:
            if seq[r - 1] != 0:
                out.append(tuple(seq))
            return
        prev = seq[pos - 1]
        for c in range(4):
            if c != prev:
                seq[pos] = c
                dfs(pos + 1)

    dfs(1)
    expected = (3**r + (3 if r % 2 == 0 else -3)) // 4
    assert len(out) == expected
    return out


def proper_nc_partitions(r: int) -> List[Tuple[int, ...]]:
    @lru_cache(maxsize=None)
    def gen_sub(a: int, b: int) -> List[Dict[int, int]]:
        if a > b:
            return [{}]
        out = []
        max_j = b if a != 0 else min(b, r - 2)

        def choose(start: int, members: List[int]) -> None:
            pts = [a] + members + [b + 1]
            cur = [{x: a for x in [a] + members}]
            for k in range(len(pts) - 1):
                nxt = []
                for d2 in gen_sub(pts[k] + 1, pts[k + 1] - 1):
                    for d1 in cur:
                        nd = dict(d1)
                        nd.update(d2)
                        nxt.append(nd)
                cur = nxt
            out.extend(cur)
            for j in range(start, max_j + 1):
                choose(j + 2, members + [j])

        choose(a + 2, [])
        return out

    parts = [tuple(d[i] for i in range(r)) for d in gen_sub(0, r - 1)]
    R = [1, 0, 1]
    for n in range(3, r + 1):
        R.append(((n - 1) * (2 * R[n - 1] + 3 * R[n - 2])) // (n + 1))
    assert len(parts) == R[r]
    return sorted(parts)


def ncm(pts: List[int]) -> List[List[Tuple[int, int]]]:
    if not pts:
        return [[]]
    a = pts[0]
    rest = pts[1:]
    out = []
    for j in range(0, len(rest), 2):
        b = rest[j]
        for m1 in ncm(rest[:j]):
            for m2 in ncm(rest[j + 1 :]):
                out.append([(a, b)] + m1 + m2)
    return out


def arc_regions(n: int, M: List[Tuple[int, int]]) -> List[int]:
    def same_face(i: int, j: int) -> bool:
        return all((s <= i < t) == (s <= j < t) for s, t in M)

    reps: List[int] = []
    for k in range(n):
        if not any(same_face(rp, k) for rp in reps):
            reps.append(k)
    return [next(idx for idx, rp in enumerate(reps) if same_face(rp, j)) for j in range(n)]


_RING_BASIS_CACHE: Dict[int, dict] = {}


def get_ring_data(r: int) -> dict:
    if r in _RING_BASIS_CACHE:
        return _RING_BASIS_CACHE[r]
    s4_cols = generate_s4_proper_orbits(r)
    v4_cols = generate_v4_proper(r)
    parts = proper_nc_partitions(r)

    s4_idx = {c: i for i, c in enumerate(s4_cols)}
    v4_to_s4 = np.array([s4_idx[canonical_s4(c)] for c in v4_cols], dtype=np.int32)

    C_s4 = np.array(s4_cols, dtype=np.int8)
    P_s4 = np.zeros((len(s4_cols), len(parts)), dtype=np.int64)
    for j, rep in enumerate(parts):
        P_s4[np.all(C_s4 == C_s4[:, rep], axis=1), j] = 1

    # Also build V4-indexed P matrix (for checking V4 vs S4 consistency)
    P_v4 = P_s4[v4_to_s4]

    # Precompute Kempe cubes on V4Proper(r)
    v4_idx = {c: i for i, c in enumerate(v4_cols)}
    mt = {p: [(arc_regions(2 * p, M), p) for M in ncm(list(range(2 * p)))] for p in range(r // 2 + 1)}
    cubes_by_theta: Dict[int, List[Tuple[int, ...]]] = {1: [], 2: [], 3: []}
    seen = {1: set(), 2: set(), 3: set()}
    for th in (1, 2, 3):
        for idx, c in enumerate(v4_cols):
            T = [v for v in range(r) if (c[v] ^ c[(v + 1) % r]) not in (0, th)]
            p = len(T) // 2
            if p == 0:
                qk = (idx,)
                if qk not in seen[th]:
                    seen[th].add(qk)
                    cubes_by_theta[th].append(qk)
                continue
            arc_of = [((sum(1 for t in T if t < v) + len(T) - 1) % len(T)) for v in range(r)]
            for lab, K in mt[p]:
                g0 = lab[arc_of[0]]
                reg_verts: Dict[int, List[int]] = {}
                for v in range(r):
                    gv = lab[arc_of[v]]
                    if gv != g0:
                        reg_verts.setdefault(gv, []).append(v)
                regs = sorted(reg_verts.keys())
                corners = []
                for mask in range(1 << K):
                    cc = list(c)
                    for b_i, g in enumerate(regs):
                        if (mask >> b_i) & 1:
                            for v in reg_verts[g]:
                                cc[v] ^= th
                    corners.append(v4_idx[tuple(cc)])
                qk = tuple(sorted(corners))
                if qk not in seen[th]:
                    seen[th].add(qk)
                    cubes_by_theta[th].append(qk)
    cubes_sorted = {th: sorted(seen[th]) for th in (1, 2, 3)}
    kappa_cubes: Dict[Tuple[int, int], List[Tuple[int, ...]]] = {
        (i, th): [] for i in range(len(v4_cols)) for th in (1, 2, 3)
    }
    for th in (1, 2, 3):
        for q in cubes_sorted[th]:
            for idx in q:
                kappa_cubes[(idx, th)].append(q)

    data = {
        "r": r,
        "s4_cols": s4_cols,
        "v4_cols": v4_cols,
        "v4_to_s4": v4_to_s4,
        "parts": parts,
        "P_s4": P_s4,
        "P_v4": P_v4,
        "cubes": cubes_sorted,
        "kappa_cubes": kappa_cubes,
    }
    _RING_BASIS_CACHE[r] = data
    return data


# =============================================================================
# 2. PATCH REPRESENTATION & READ-ONLY PARSING FROM REPO
# =============================================================================

class PatchSpec:
    def __init__(
        self,
        name: str,
        category: str,
        r: int,
        m: int,
        ra: List[List[int]],
        ia: List[List[int]],
        tris: List[Tuple[Tuple[str, int], Tuple[str, int], Tuple[str, int]]],
        eq_r: Optional[List[Tuple[int, int]]] = None,
        eq_i: Optional[List[Tuple[int, int]]] = None,
    ) -> None:
        self.name = name
        self.category = category
        self.r = r
        self.m = m
        self.ra = ra
        self.ia = ia
        self.tris = sorted({tuple(sorted(t)) for t in tris})
        self.eq_r = eq_r
        self.eq_i = eq_i
        self._verify_topology()

    def _verify_topology(self) -> None:
        assert len(self.ra) == self.m and len(self.ia) == self.m
        assert len(self.tris) == 2 * self.m + self.r - 2, (
            f"{self.name}: |tris|={len(self.tris)} != 2*{self.m}+{self.r}-2={2*self.m+self.r-2}"
        )
        # Check Gauss-Bonnet directly from triangles!
        deg_int = [0] * self.m
        deg_ring = [2] * self.r  # start with 2 ring edges
        edge_cnt: Counter = Counter()
        for t in self.tris:
            assert len(set(t)) == 3
            for u, v in ((t[0], t[1]), (t[1], t[2]), (t[0], t[2])):
                edge_cnt[tuple(sorted((u, v)))] += 1
        for (u, v), cnt in edge_cnt.items():
            if u[0] == "R" and v[0] == "R":
                # Ring boundary edge (count 1)
                assert cnt == 1, f"{self.name}: chord on ring {u}-{v}!"
            else:
                assert cnt == 2, f"{self.name}: interior edge {u}-{v} appears in {cnt} triangles"
                for node in (u, v):
                    if node[0] == "I":
                        deg_int[node[1]] += 1
                    else:
                        deg_ring[node[1]] += 1
        # Each edge in deg_int counted twice? No, each edge counted once per endpoint!
        lhs = sum(4 - d for d in deg_ring)
        rhs = sum(6 - d for d in deg_int)
        assert lhs + rhs == 6, f"{self.name}: Gauss-Bonnet failed: {lhs} + {rhs} != 6"
        self.deg_int = deg_int
        self.deg_ring = deg_ring

    def extends(self, kappa: Sequence[int]) -> bool:
        ia_lt = [[b for b in self.ia[a] if b < a] for a in range(self.m)]
        cols_int = [0] * self.m

        def bt(a: int) -> bool:
            if a == self.m:
                return True
            forb = 0
            for t in self.ra[a]:
                forb |= 1 << kappa[t]
            for b in ia_lt[a]:
                forb |= 1 << cols_int[b]
            avail = 15 ^ forb
            while avail:
                bit = avail & -avail
                avail ^= bit
                cols_int[a] = bit.bit_length() - 1
                if bt(a + 1):
                    return True
            return False

        return bt(0)

    def extends_quotient(self, kappa: Sequence[int]) -> bool:
        """Exact S_init membership for C-reducible quotient (eq_r, eq_i)."""
        assert self.eq_r is not None and self.eq_i is not None
        n = self.m + self.r
        parent = list(range(n))

        def find(x: int) -> int:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def union(a: int, b: int) -> None:
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[rb] = ra

        for t, a in self.eq_r:
            union(a, self.m + t)
        for a, b in self.eq_i:
            union(a, b)

        # Build quotient constraints: ring vertices map to forced colors; interior classes must avoid self-loops and conflicts
        forced: Dict[int, int] = {}
        for t in range(self.r):
            rt = find(self.m + t)
            col = kappa[t]
            if rt in forced and forced[rt] != col:
                return False
            forced[rt] = col

        adj_q: Dict[int, Set[int]] = {}
        for a in range(self.m):
            ca = find(a)
            for t in self.ra[a]:
                ct = find(self.m + t)
                if ca == ct:
                    return False
                adj_q.setdefault(ca, set()).add(ct)
                adj_q.setdefault(ct, set()).add(ca)
            for b in self.ia[a]:
                cb = find(b)
                if ca == cb:
                    return False
                adj_q.setdefault(ca, set()).add(cb)
                adj_q.setdefault(cb, set()).add(ca)

        # Also check all ring-neighbor pairs in quotient? Ring is already proper in kappa, and forced checks eq_r!
        # Check forced-forced edges
        for u, col_u in forced.items():
            for v in adj_q.get(u, ()):
                if v in forced and forced[v] == col_u:
                    return False

        free_nodes = sorted({find(a) for a in range(self.m) if find(a) not in forced})
        cols_q = dict(forced)

        def bt(idx: int) -> bool:
            if idx == len(free_nodes):
                return True
            u = free_nodes[idx]
            forb = 0
            for v in adj_q.get(u, ()):
                if v in cols_q:
                    forb |= 1 << cols_q[v]
            avail = 15 ^ forb
            while avail:
                bit = avail & -avail
                avail ^= bit
                cols_q[u] = bit.bit_length() - 1
                if bt(idx + 1):
                    return True
            cols_q.pop(u, None)
            return False

        return bt(0)


def _parse_lean_nat_lists(text: str, name: str) -> List[List[int]]:
    m = re.search(rf"def {name}\s*:\s*List \(List ℕ\)\s*:=\s*(\[.*?\n?.*?\])(?=\n|$)", text, re.S)
    assert m, f"Missing {name}"
    body = m.group(1)
    # Match inner lists
    inner = re.findall(r"\[([^\[\]]*)\]", body)
    return [[int(x) for x in s.split(",") if x.strip()] for s in inner]


def _parse_lean_int_list(text: str, name: str) -> List[int]:
    m = re.search(rf"def {name}\s*:\s*List ℤ\s*:=\s*\[(.*?)\]", text, re.S)
    assert m, f"Missing {name}"
    return [int(x) for x in m.group(1).split(",") if x.strip()]


def build_triangles_from_ra_ia(
    r: int, m: int, ra: List[List[int]], ia: List[List[int]]
) -> List[Tuple[Tuple[str, int], Tuple[str, int], Tuple[str, int]]]:
    """Reconstruct exact triangulated planar disk faces from (r, m, RA, IA) via cyclic embedding."""
    # Vertices: ('R', 0..r-1), ('I', 0..m-1)
    adj: Dict[Tuple[str, int], Set[Tuple[str, int]]] = {("R", i): set() for i in range(r)}
    for i in range(r):
        adj[("R", i)].add(("R", (i + 1) % r))
        adj[("R", (i + 1) % r)].add(("R", i))
    for a in range(m):
        adj[("I", a)] = set()
    for a in range(m):
        for t in ra[a]:
            adj[("I", a)].add(("R", t))
            adj[("R", t)].add(("I", a))
        for b in ia[a]:
            if b != a:
                adj[("I", a)].add(("I", b))
                adj[("I", b)].add(("I", a))
    # Every interior triangle has 3 vertices mutually adjacent (no separating 3-cycles in these small patches? Wait: check!)
    # Actually better: for each interior vertex a, all its triangles come from 3-cliques containing a, EXCEPT if there is a separating 3-cycle!
    # For patches with separating 3-cycle (e.g. Collar55/56/66!), we MUST NOT take all 3-cliques blindly (a separating 3-cycle is NOT a face!).
    # Wait: in Collar55/56/66, Birkhoff's diamond has no separating 3-cycles, what about Collar55/56/66?
    # Check edge count vs 3-clique count!
    verts = sorted(adj.keys())
    tris = set()
    for u in verts:
        if u[0] != "I":
            continue
        nbs = sorted(adj[u])
        for i in range(len(nbs)):
            for j in range(i + 1, len(nbs)):
                v, w = nbs[i], nbs[j]
                if w in adj[v]:
                    tris.add(tuple(sorted((u, v, w))))
    if len(tris) == 2 * m + r - 2:
        return sorted(tris)
    # If separating 3-cycle exists, prune 3-cycles that separate! Or build directly from planar rotation / faces!
    raise ValueError(f"Could not uniquely extract {2*m+r-2} triangles (got {len(tris)})")


def build_control_gauntlet() -> Tuple[List[PatchSpec], Dict[str, dict]]:
    psf_text = PSF_PATH.read_text()
    tcf_text = TCF_PATH.read_text()
    p5t_text = P5T_PATH.read_text()
    zko_text = ZKO_PATH.read_text()
    dd_text = DD633_PATH.read_text()
    ftd_text = FTD633_PATH.read_text()
    bank_lines = [ln.strip() for ln in PURED_BANK_PATH.read_text().splitlines() if ln.strip()]

    # Parse cSpecs384 from FastTangleData633.lean
    c_specs: Dict[int, Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]] = {}
    for ln in ftd_text.splitlines():
        m_c = re.match(r"^\s*\((\d+),\s*(\[.*?\]),\s*(\[.*?\])\)", ln)
        if m_c:
            cid = int(m_c.group(1))
            eq_r = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", m_c.group(2))]
            eq_i = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", m_c.group(3))]
            c_specs[cid] = (eq_r, eq_i)
    assert len(c_specs) == 384

    # Parse all 633 RSST configs from DischargingData633.lean (exact cyclic rot -> triangles!)
    rsst_raw: Dict[int, Tuple[int, int, List[List[int]], List[List[int]], list]] = {}
    for cid_s, r_s, body in re.findall(r"mkCfg\s+(\d+)\s+(\d+)\s+#\[(.*)\]", dd_text):
        cid, r = int(cid_s), int(r_s)
        rows = re.findall(r"#\[(.*?)\]", body)
        ra, ia, tris = [], [], set()
        for a, row in enumerate(rows):
            toks = [(k, int(v)) for k, v in re.findall(r"([RI])\s+(\d+)", row)]
            ra.append([v for k, v in toks if k == "R"])
            ia.append([v for k, v in toks if k == "I"])
            for i in range(len(toks)):
                tris.add(tuple(sorted([("I", a), toks[i], toks[(i + 1) % len(toks)]])))
        rsst_raw[cid] = (r, len(rows), ra, ia, sorted(tris))
    assert len(rsst_raw) == 633

    # Parse Pure-D r<=14 bank (first few small + r=14 pd_69)
    n_bank = int(bank_lines[0])
    idx = 1
    pured_bank: Dict[int, Tuple[int, int, List[List[int]], List[List[int]], list]] = {}
    for _ in range(n_bank):
        cid, r, m = map(int, bank_lines[idx].split())
        idx += 1
        ra, ia, tris = [], [], set()
        for a in range(m):
            toks = list(map(int, bank_lines[idx].split()))
            idx += 1
            d = toks[0]
            vs = []
            r_row, i_row = [], []
            for j in range(d):
                kind, nb = toks[1 + 2 * j], toks[2 + 2 * j]
                if kind == 1:
                    r_row.append(nb)
                    vs.append(("R", nb))
                else:
                    i_row.append(nb)
                    vs.append(("I", nb))
            ra.append(r_row)
            ia.append(i_row)
            for j in range(d):
                tris.add(tuple(sorted([("I", a), vs[j], vs[(j + 1) % d]])))
        pured_bank[cid] = (r, m, ra, ia, sorted(tris))
    assert len(pured_bank) == 11667

    patches: List[PatchSpec] = []

    # 1. Core Lean patches (from PlanarSpanFarkas, Pure5PhaseTransition, ZeroKempeObstruction)
    w4_ra = _parse_lean_nat_lists(psf_text, "w4RA")
    w4_ia = _parse_lean_nat_lists(psf_text, "w4IA")
    patches.append(PatchSpec("W_4", "1-cone_ZK", 4, 1, w4_ra, w4_ia, build_triangles_from_ra_ia(4, 1, w4_ra, w4_ia)))

    # W_5 and W_6 wheels
    w5_tris = [(("I", 0), ("R", i), ("R", (i + 1) % 5)) for i in range(5)]
    patches.append(PatchSpec("W_5", "non-D", 5, 1, [[0, 1, 2, 3, 4]], [[]], w5_tris))
    w6_tris = [(("I", 0), ("R", i), ("R", (i + 1) % 6)) for i in range(6)]
    patches.append(PatchSpec("W_6", "non-D", 6, 1, [[0, 1, 2, 3, 4, 5]], [[]], w6_tris))

    # AntiprismCap(12) strips: [5^2] (1-rung), [5^3], [5^5], [5^6]_strip (3-rung)
    def extract_antiprism_strip(name: str, cat: str, i_verts: Set[int]) -> PatchSpec:
        n = 12
        a = lambda i: 2 + (i % n)
        b = lambda i: 2 + n + (i % n)
        faces = []
        for i in range(n):
            faces += [(0, a(i), a(i + 1)), (a(i + 1), a(i), b(i)), (a(i + 1), b(i), b(i + 1)), (1, b(i + 1), b(i))]
        sub_f = [f for f in faces if any(u in i_verts for u in f)]
        ef: Counter = Counter()
        for f in sub_f:
            for u, v in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0])):
                ef[frozenset((u, v))] += 1
        rv = {u for f in sub_f for u in f} - i_verts
        badj: Dict[int, List[int]] = {u: [] for u in rv}
        for e, c in ef.items():
            if c == 1:
                u, v = tuple(e)
                badj[u].append(v)
                badj[v].append(u)
        st = min(rv)
        ring = [st, min(badj[st])]
        while len(ring) < len(rv):
            u, prev = ring[-1], ring[-2]
            ring.append(badj[u][0] if badj[u][1] == prev else badj[u][1])
        ri = {v: i for i, v in enumerate(ring)}
        ilist = sorted(i_verts)
        ii = {u: i for i, u in enumerate(ilist)}
        tris = [tuple(sorted([("R", ri[x]) if x in ri else ("I", ii[x]) for x in f])) for f in sub_f]
        ra = [sorted({v[1] for t in tris for u in t for v in t if u == ("I", i) and v[0] == "R"}) for i in range(len(ilist))]
        ia = [sorted({v[1] for t in tris for u in t for v in t if u == ("I", i) and v[0] == "I" and v != u}) for i in range(len(ilist))]
        return PatchSpec(name, cat, len(ring), len(ilist), ra, ia, tris)

    a_idx = lambda i: 2 + (i % 12)
    b_idx = lambda i: 2 + 12 + (i % 12)
    patches.append(extract_antiprism_strip("[5^2]_1rung", "non-D", {a_idx(0), b_idx(0)}))
    patches.append(extract_antiprism_strip("[5^3]_tri", "non-D", {a_idx(0), a_idx(1), b_idx(0)}))

    # cf_0 = Birkhoff's Diamond (verify against PlanarSpanFarkas & DischargingData633 cid=0)
    birk_ra = _parse_lean_nat_lists(psf_text, "birkhoffRA")
    birk_ia = _parse_lean_nat_lists(psf_text, "birkhoffIA")
    assert birk_ra == rsst_raw[0][2] and birk_ia == rsst_raw[0][3]
    patches.append(PatchSpec("cf_0(Birkhoff)", "2-cone_D", 6, 4, birk_ra, birk_ia, rsst_raw[0][4]))

    patches.append(extract_antiprism_strip("[5^5]_strip", "2-cone_D", {a_idx(0), a_idx(1), a_idx(2), b_idx(0), b_idx(1)}))
    patches.append(extract_antiprism_strip("[5^6]_3rung", "2-cone_D", {a_idx(0), a_idx(1), a_idx(2), b_idx(0), b_idx(1), b_idx(2)}))

    # T_6 from ZeroKempeObstruction.lean (t6Triangles)
    m_t6 = re.search(r"def t6Triangles\s*:\s*List.*?\[(.*?)\]", zko_text, re.S)
    assert m_t6
    t6_raw = [(int(a), int(b), int(c)) for a, b, c in re.findall(r"\((\d+),\s*(\d+),\s*(\d+)\)", m_t6.group(1))]
    assert len(t6_raw) == 16
    t6_tris = [tuple(sorted([("R", x) if x < 6 else ("I", x - 6) for x in tri])) for tri in t6_raw]
    t6_ra = [sorted({v[1] for t in t6_tris for u in t for v in t if u == ("I", i) and v[0] == "R"}) for i in range(6)]
    t6_ia = [sorted({v[1] for t in t6_tris for u in t for v in t if u == ("I", i) and v[0] == "I" and v != u}) for i in range(6)]
    patches.append(PatchSpec("T_6(G132)", "ZK-obs_D", 6, 6, t6_ra, t6_ia, t6_tris))

    # H_7 and S_8 from Pure5PhaseTransition.lean
    h7_ra = _parse_lean_nat_lists(p5t_text, "h7RA")
    h7_ia = _parse_lean_nat_lists(p5t_text, "h7IA")
    patches.append(PatchSpec("H_7=[6;5^6]", "1-cone_ZK", 6, 7, h7_ra, h7_ia, build_triangles_from_ra_ia(6, 7, h7_ra, h7_ia)))

    s8_ra = _parse_lean_nat_lists(p5t_text, "s8RA")
    s8_ia = _parse_lean_nat_lists(p5t_text, "s8IA")
    patches.append(PatchSpec("S_8=[5^8]", "1-cone_ZK", 6, 8, s8_ra, s8_ia, build_triangles_from_ra_ia(6, 8, s8_ra, s8_ia)))

    # Birkhoff collars from PlanarSpanFarkas.lean (note collar55/56/66 have separating 4/5-cycles around Birkhoff; build triangles from Birkhoff + waist!)
    # Collar56: vertices 0..3 = Birkhoff? No: I5 is degree-5? Wait: let us reconstruct faces from planar embedding of Collar55/56/66 cleanly!
    # Actually let us check if build_triangles_from_ra_ia works for birkhoffCollar55, 56, 66:
    for cname, cr, r_name in [("Collar55", 5, "birkhoffCollar55RA"), ("Collar56", 6, "birkhoffCollar56RA"), ("Collar66", 7, "birkhoffCollar66RA")]:
        c_ra = _parse_lean_nat_lists(psf_text, r_name)
        c_ia = _parse_lean_nat_lists(psf_text, "birkhoffCollarIA")
        # Symmetrize c_ia (PlanarSpanFarkas stores lower-triangular b < a)
        c_ia_sym = [list(row) for row in c_ia]
        for a in range(6):
            for b in c_ia[a]:
                if a not in c_ia_sym[b]:
                    c_ia_sym[b].append(a)
        patches.append(PatchSpec(cname, "1-cone_ZK", cr, 6, c_ra, c_ia_sym, build_triangles_from_ra_ia(cr, 6, c_ra, c_ia_sym)))

    # cf_1 (Unique 7-Ring)
    sr_ra = _parse_lean_nat_lists(psf_text, "sevenRingRA")
    sr_ia = _parse_lean_nat_lists(psf_text, "sevenRingIA")
    assert sr_ra == rsst_raw[1][2] and sr_ia == rsst_raw[1][3]
    patches.append(PatchSpec("cf_1(7-ring)", "2-cone_D", 7, 4, sr_ra, sr_ia, rsst_raw[1][4]))

    # cf_7 (RSST cid=7)
    cf7_ra = _parse_lean_nat_lists(psf_text, "cf7RA")
    cf7_ia = _parse_lean_nat_lists(psf_text, "cf7IA")
    patches.append(PatchSpec("cf_7(RSST_7)", "1-cone_ZK", 8, 6, cf7_ra, cf7_ia, rsst_raw[7][4]))

    # RSST D & C controls across r=8, 9, 10, 14
    selected_rsst = [
        2, 3, 4, 23,             # r=8 (3 is C-only)
        5, 6, 11, 24, 25,        # r=9 (25 is C-only)
    ] + sorted(cid for cid in rsst_raw if rsst_raw[cid][0] == 10) + [
        109, 299, 315            # r=14 (299, 315 are C-only)
    ]
    for cid in selected_rsst:
        r, m, ra, ia, tris = rsst_raw[cid]
        if cid in c_specs:
            eq_r, eq_i = c_specs[cid]
            patches.append(PatchSpec(f"rsst_{cid}_C", "RSST_C", r, m, ra, ia, tris, eq_r, eq_i))
        else:
            patches.append(PatchSpec(f"rsst_{cid}_D", "RSST_D", r, m, ra, ia, tris))

    # Non-RSST Pure-D configs from unified_pured_r14_bank_alldeg.txt
    for cid in [10758, 10759, 10760, 10771, 69]:
        r, m, ra, ia, tris = pured_bank[cid]
        patches.append(PatchSpec(f"pured_{cid}", "Pure-D_bank", r, m, ra, ia, tris))

    lean_certs = {
        "birkhoffGhostY": _parse_lean_int_list(psf_text, "birkhoffGhostY"),
        "sevenRingGhostY": _parse_lean_int_list(psf_text, "sevenRingGhostY"),
        "cf7FarkasU": _parse_lean_int_list(psf_text, "cf7FarkasU"),
        "s8FarkasU": _parse_lean_int_list(p5t_text, "s8FarkasU"),
        "h7FarkasU": _parse_lean_int_list(p5t_text, "h7FarkasU"),
        "alpha6Coeffs": _parse_lean_int_list(zko_text, "alpha6Coeffs"),
        "birkhoffW1": _parse_lean_int_list(tcf_text, "birkhoffW1"),
        "birkhoffW2": _parse_lean_int_list(tcf_text, "birkhoffW2"),
        "sevenRingW1": _parse_lean_int_list(tcf_text, "sevenRingW1"),
        "sevenRingW2": _parse_lean_int_list(tcf_text, "sevenRingW2"),
    }
    return patches, lean_certs


# =============================================================================
# 3. GROUND-TRUTH BASIN, 1-CONE ZK SOLVER, & EXACT INTEGER CERTIFICATE AUDIT
# =============================================================================

def compute_kempe_basin(
    n_cols: int, s0_v4: np.ndarray, kappa_cubes: Dict[Tuple[int, int], List[Tuple[int, ...]]], thetas: Tuple[int, ...]
) -> Tuple[np.ndarray, int, List[int]]:
    basin = s0_v4.copy()
    levels = [int(basin.sum())]
    t = 0
    while True:
        added = [
            idx
            for idx in range(n_cols)
            if not basin[idx]
            and any(all(any(basin[c] for c in q) for q in kappa_cubes[(idx, th)]) for th in thetas)
        ]
        if not added:
            break
        for idx in added:
            basin[idx] = True
        t += 1
        levels.append(int(basin.sum()))
    return basin, t, levels


def _exact_sparse_basis_primal(P: np.ndarray, s0: np.ndarray) -> List[int]:
    """Extract an exact Q-rational simplex basis solution from highs-ds and clear denominators."""
    n_c, n_p = P.shape
    P_f = P.astype(np.float64)
    c_primal = np.where(s0, 0.0, 1.0)
    bnds_p = [(None, None) if s0[i] else (1.0, None) for i in range(n_c)]
    res = linprog(c=c_primal, A_eq=P_f.T, b_eq=np.zeros(n_p), bounds=bnds_p, method="highs-ds")
    assert res.success, "highs-ds fallback failed!"
    w_f = res.x
    free_cols = [
        i for i in range(n_c)
        if (not s0[i] and w_f[i] > 1.0 + 1e-8) or (s0[i] and abs(w_f[i]) > 1e-8)
    ]
    fixed_bad = [i for i in range(n_c) if not s0[i] and w_f[i] <= 1.0 + 1e-8]
    k = len(free_cols)
    rhs = [Fraction(-int(P[fixed_bad, j].sum())) for j in range(n_p)]
    rows: List[Dict[int, Fraction]] = []
    col_rows: Dict[int, Set[int]] = {idx: set() for idx in range(k)}
    for j in range(n_p):
        d = {}
        for idx, ci in enumerate(free_cols):
            if P[ci, j]:
                d[idx] = Fraction(1)
                col_rows[idx].add(j)
        rows.append(d)
    used_rows: Set[int] = set()
    piv_row_for_col: Dict[int, int] = {}
    order_cols: List[int] = []
    for _ in range(k):
        best_r = -1
        best_len = 10**9
        for r_idx in range(n_p):
            if r_idx in used_rows or not rows[r_idx]:
                continue
            ln = len(rows[r_idx])
            if ln < best_len:
                best_len = ln
                best_r = r_idx
                if ln == 1:
                    break
        if best_r == -1:
            break
        piv_col = min(rows[best_r].keys(), key=lambda c_i: len(col_rows[c_i]))
        piv_val = rows[best_r][piv_col]
        if piv_val != 1:
            for c_i in list(rows[best_r].keys()):
                rows[best_r][c_i] /= piv_val
            rhs[best_r] /= piv_val
        used_rows.add(best_r)
        piv_row_for_col[piv_col] = best_r
        order_cols.append(piv_col)
        for r_idx in list(col_rows[piv_col]):
            col_rows[piv_col].discard(r_idx)
            if r_idx == best_r or r_idx in used_rows or piv_col not in rows[r_idx]:
                continue
            factor = rows[r_idx].pop(piv_col)
            for c_i, v in rows[best_r].items():
                if c_i == piv_col:
                    continue
                nv = rows[r_idx].get(c_i, Fraction(0)) - factor * v
                if nv == 0:
                    rows[r_idx].pop(c_i, None)
                    col_rows[c_i].discard(r_idx)
                else:
                    rows[r_idx][c_i] = nv
                    col_rows[c_i].add(r_idx)
            rhs[r_idx] -= factor * rhs[best_r]
    assert len(order_cols) == k, f"Exact basis rank mismatch: {len(order_cols)} vs {k}"
    sol = [Fraction(0)] * k
    for piv_col in reversed(order_cols):
        r_idx = piv_row_for_col[piv_col]
        val = rhs[r_idx]
        for c_i, coef in rows[r_idx].items():
            if c_i != piv_col:
                val -= coef * sol[c_i]
        sol[piv_col] = val
    lcm_val = 1
    for fr in sol:
        lcm_val = math.lcm(lcm_val, fr.denominator)
    w_int = [0] * n_c
    for i in fixed_bad:
        w_int[i] = lcm_val
    for idx, ci in enumerate(free_cols):
        w_int[ci] = int(sol[idx] * lcm_val)
    return w_int


def solve_exact_1cone_zk(P: np.ndarray, s0: np.ndarray) -> Tuple[bool, Optional[List[int]], Optional[List[int]]]:
    """
    Solve 1-cone Zero-Kempe Farkas over Q and certify in 100% exact integer arithmetic:
      - If feasible: returns (True, w_int, None) with P.T @ w_int == 0 and min(w_int[~s0]) >= 1.
      - If infeasible: returns (False, None, alpha_int) with g = P @ alpha_int >= 0, g[s0] == 0, sum(g[~s0]) > 0.
    """
    n_c, n_p = P.shape
    if np.all(s0):
        return True, [0] * n_c, None
    P_f = P.astype(np.float64)
    c_primal = np.where(s0, 0.0, 1.0)
    bnds_p = [(None, None) if s0[i] else (1.0, None) for i in range(n_c)]
    res_p = linprog(c=c_primal, A_eq=P_f.T, b_eq=np.zeros(n_p), bounds=bnds_p, method="highs")
    if res_p.success:
        cols_nz = [np.flatnonzero(P[:, j]).tolist() for j in range(n_p)]
        w_int = round_to_exact_int_vector(res_p.x)
        if not (all(sum(w_int[i] for i in cols_nz[j]) == 0 for j in range(n_p))
                and min(w_int[i] for i in range(n_c) if not s0[i]) >= 1):
            w_int = _exact_sparse_basis_primal(P, s0)
        assert all(sum(w_int[i] for i in cols_nz[j]) == 0 for j in range(n_p)), "Exact integer w failed!"
        assert min(w_int[i] for i in range(n_c) if not s0[i]) >= 1
        return True, w_int, None

    # Dual ghost LP (L1-minimized for sparse exact rational ghost):
    # P[s0] @ alpha == 0, P[~s0] @ alpha >= 0, sum(P[~s0] @ alpha) == 1
    P_ext = P_f[s0]
    P_bad = P_f[~s0]
    norm_row = P_bad.sum(axis=0, keepdims=True)
    A_eq = np.vstack([P_ext, norm_row])
    b_eq = np.zeros(A_eq.shape[0])
    b_eq[-1] = 1.0
    res_d = linprog(
        c=np.ones(2 * n_p),
        A_ub=np.hstack([-P_bad, P_bad]),
        b_ub=np.zeros(P_bad.shape[0]),
        A_eq=np.hstack([A_eq, -A_eq]),
        b_eq=b_eq,
        bounds=(0.0, None),
        method="highs",
    )
    assert res_d.success, "Strong duality failed!"
    alpha_f = res_d.x[:n_p] - res_d.x[n_p:]
    alpha_int = round_to_exact_int_vector(alpha_f)
    rows_nz = [np.flatnonzero(P[i]).tolist() for i in range(n_c)]
    g = [sum(alpha_int[j] for j in rows_nz[i]) for i in range(n_c)]
    assert all(g[i] == 0 for i in range(n_c) if s0[i]), "Exact integer ghost failed on S0!"
    assert all(g[i] >= 0 for i in range(n_c) if not s0[i]), "Exact integer ghost negative on bad!"
    assert sum(g[i] for i in range(n_c) if not s0[i]) > 0, "Exact integer ghost sum not positive!"
    return False, None, alpha_int


# =============================================================================
# 4. PART 1 + TEST 1A + TEST 1B + TEST 1C RUNNERS
# =============================================================================

def verify_control_gauntlet(patches: List[PatchSpec], lean_certs: Dict[str, List[int]]) -> Dict[str, dict]:
    print("=" * 116)
    print("PART 1: VERIFIED GROUND-TRUTH CONTROL GAUNTLET (EXACT S_4, V_4, D_2, D_3, rank_Q(P_r), EXACT Z 1-CONE ZK)")
    print("=" * 116)
    results: Dict[str, dict] = {}
    for pt in patches:
        if pt.r > 10:
            # r=14 patches: exact S_0 + S_init sampling over 2000 proper colorings
            rng = random.Random(202600 + pt.r + pt.m)
            n_samp = 2000
            n_ext = 0
            n_init = 0
            n_init_not_ext = 0
            for _ in range(n_samp):
                c = [0, 1]
                for pos in range(2, pt.r):
                    forb = {c[-1]} | ({c[0]} if pos == pt.r - 1 else set())
                    c.append(rng.choice([x for x in range(4) if x not in forb]))
                ex = pt.extends(c)
                if ex:
                    n_ext += 1
                if pt.eq_r is not None:
                    ini = pt.extends_quotient(c)
                    if ini:
                        n_init += 1
                        if not ex:
                            n_init_not_ext += 1
            results[pt.name] = {"patch": pt, "r_gt_10": True}
            q_str = f" | S_init~{n_init}/{n_samp} (need Kempe={n_init_not_ext})" if pt.eq_r is not None else ""
            print(
                f"  {pt.name:<16} [{pt.category:<9}] r={pt.r:2d} m={pt.m:2d} | tris={len(pt.tris):2d} | "
                f"S0_sample={n_ext:4d}/{n_samp}{q_str}"
            )
            continue

        rd = get_ring_data(pt.r)
        s4_cols, v4_cols = rd["s4_cols"], rd["v4_cols"]
        P_s4 = rd["P_s4"]
        s0_s4 = np.array([pt.extends(c) for c in s4_cols], dtype=bool)
        s0_v4 = s0_s4[rd["v4_to_s4"]]

        d2_v4, t2, lv2 = compute_kempe_basin(len(v4_cols), s0_v4, rd["kappa_cubes"], (1, 2))
        d3_v4, t3, lv3 = compute_kempe_basin(len(v4_cols), s0_v4, rd["kappa_cubes"], (1, 2, 3))
        is_d2 = int(d2_v4.sum()) == len(v4_cols)
        is_d3 = int(d3_v4.sum()) == len(v4_cols)

        if pt.eq_r is not None:
            s_init_s4 = np.array([pt.extends_quotient(c) for c in s4_cols], dtype=bool)
            s_init_v4 = s_init_s4[rd["v4_to_s4"]]
            assert np.all(s_init_v4 <= d2_v4), f"{pt.name}: C-quotient S_init not in D_2(S_0)!"
            c_info = f"S_init={int(s_init_s4.sum())}/{len(s4_cols)} subset D2!"
        else:
            s_init_v4 = None
            c_info = ""

        rk_P_q = exact_q_rank_dense(P_s4)
        assert rk_P_q == P_s4.shape[1]
        rk_S0_q = exact_q_rank_dense(P_s4[s0_s4])
        zk_ok, w_int, alpha_int = solve_exact_1cone_zk(P_s4, s0_s4)

        results[pt.name] = {
            "patch": pt,
            "r_gt_10": False,
            "s0_s4": s0_s4,
            "s0_v4": s0_v4,
            "d2_v4": d2_v4,
            "t2": t2,
            "d3_v4": d3_v4,
            "t3": t3,
            "is_d2": is_d2,
            "is_d3": is_d3,
            "rk_P_q": rk_P_q,
            "rk_S0_q": rk_S0_q,
            "zk_ok": zk_ok,
            "w_int": w_int,
            "alpha_int": alpha_int,
            "s_init_v4": s_init_v4,
        }
        d_str = f"D(t2={t2},t3={t3})" if (is_d2 and is_d3) else f"nonD(D2={int(d2_v4.sum())}/{len(v4_cols)})"
        zk_str = "1-ZK:YES" if zk_ok else f"1-ZK:NO(ghost_gap={rk_P_q - rk_S0_q})"
        print(
            f"  {pt.name:<16} [{pt.category:<9}] r={pt.r:2d} m={pt.m:2d} | "
            f"S0_S4={int(s0_s4.sum()):4d}/{len(s4_cols):<4} | rkQ(P|S0)={rk_S0_q:3d}/{rk_P_q:<3} | "
            f"{zk_str:<21} | {d_str:<19} {c_info}"
        )

    # Cross-check hardcoded Lean certificates from FourColor/
    print("\n  [Cross-Checking Lean Baseline Certificates Against Exact Ground Truth]")
    r6 = get_ring_data(6)
    r7 = get_ring_data(7)
    r8 = get_ring_data(8)

    # 1. birkhoffGhostY
    g_birk = r6["P_s4"] @ np.array(lean_certs["birkhoffGhostY"], dtype=np.int64)
    assert np.all(g_birk[results["cf_0(Birkhoff)"]["s0_s4"]] == 0) and np.any(g_birk != 0)
    # 2. alpha6Coeffs (T_6)
    g_t6 = r6["P_s4"] @ np.array(lean_certs["alpha6Coeffs"], dtype=np.int64)
    assert np.all(g_t6[results["T_6(G132)"]["s0_s4"]] == 0)
    assert np.all(g_t6[~results["T_6(G132)"]["s0_s4"]] == 1)
    # 3. s8FarkasU, h7FarkasU, cf7FarkasU
    for lname, pname, rd_x in [
        ("s8FarkasU", "S_8=[5^8]", r6),
        ("h7FarkasU", "H_7=[6;5^6]", r6),
        ("cf7FarkasU", "cf_7(RSST_7)", r8),
    ]:
        u = np.array(lean_certs[lname], dtype=np.int64)
        assert np.all(rd_x["P_s4"].T @ u == 0)
        assert np.all(u[~results[pname]["s0_s4"]] > 0)
    # 4. birkhoffW1/W2 and sevenRingW1/W2
    for w1_name, w2_name, pname, rd_x in [
        ("birkhoffW1", "birkhoffW2", "cf_0(Birkhoff)", r6),
        ("sevenRingW1", "sevenRingW2", "cf_1(7-ring)", r7),
    ]:
        w1 = lean_certs[w1_name]
        w2 = lean_certs[w2_name]
        w3 = [-(a + b) for a, b in zip(w1, w2)]
        s0_v4 = results[pname]["s0_v4"]
        for th, wv in [(1, w1), (2, w2), (3, w3)]:
            for q in rd_x["cubes"][th]:
                if all(not s0_v4[c] for c in q):
                    assert sum(wv[c] for c in q) > 0
    print("  [OK] All Lean 4 certificates (birkhoffGhostY, alpha6Coeffs, s8/h7/cf7FarkasU, birkhoff/sevenRing W1/W2) verified!")
    return results


def build_even_planar_exterior_c6() -> Tuple[np.ndarray, int]:
    """
    Construct an explicit valid 4-colorable triangulated planar exterior M_even around C_6:
      Start with W_6 (1 exterior vertex v_0 adjacent to R_0..R_5, 6 triangles),
      then subdivide triangle (v_0, R_0, R_1) by inserting an Octahedron 3-cycle (p, q, r)
      with triangles (v_0, R_0, p), (R_0, R_1, q), (R_1, v_0, r), (p, q, R_0), (q, r, R_1), (r, p, v_0), (p, q, r).
    Wait: check Euler: V = 6 + 4 = 10, triangles inside M_even = 5 + 7 = 12 (plus outer C_6 face -> 13 faces, E = 21).
    Every proper 4-coloring of (v_0, R_0, R_1) extends to (p, q, r) in EXACTLY 4 ways (Octahedron!),
    so N_{M_even}(kappa) = 4 * N_{W_6}(kappa) == 0 (mod 4) identically for ALL kappa!
    """
    rd = get_ring_data(6)
    s4_cols = rd["s4_cols"]
    # Vertices: R_0..R_5, int 0=v_0, 1=p, 2=q, 3=r
    # Adjacencies among {v_0, p, q, r} and R_0..R_5:
    # v_0: R_0..R_5, p, r
    # p: v_0, R_0, q, r
    # q: R_0, R_1, p, r
    # r: R_1, v_0, p, q
    counts = np.zeros(len(s4_cols), dtype=np.int64)
    for idx, k in enumerate(s4_cols):
        cnt = 0
        for v0 in range(4):
            if v0 in k:
                continue
            for p in range(4):
                if p in (v0, k[0]):
                    continue
                for q in range(4):
                    if q in (k[0], k[1], p):
                        continue
                    for r in range(4):
                        if r in (k[1], v0, p, q):
                            continue
                        cnt += 1
        counts[idx] = cnt
    return counts, 10


def run_test_1a(results: Dict[str, dict]) -> None:
    print("\n" + "=" * 116)
    print("TEST 1A: CHAR-2 SINGLE-CONE ZERO-KEMPE (P_r mod 2) — EXISTENCE & ADVERSARIAL SOUNDNESS AUDIT")
    print("=" * 116)
    rank_mismatches = 0
    fp_free_s0 = []
    fn_free_s0 = []

    for name, res in results.items():
        if res["r_gt_10"]:
            continue
        pt: PatchSpec = res["patch"]
        rd = get_ring_data(pt.r)
        P_s4 = rd["P_s4"]
        s0_s4 = res["s0_s4"]
        bad = ~s0_s4

        rk_P_f2 = f2_rank_matrix(P_s4)
        rk_S0_f2 = f2_rank_matrix(P_s4[s0_s4])
        if rk_P_f2 != res["rk_P_q"] or rk_S0_f2 != res["rk_S0_q"]:
            rank_mismatches += 1

        # Variant (i): w|_{S0} = 0, w|_{bad} = 1, P^T w == 0 mod 2
        v_zero_all1 = bool(np.all(P_s4[bad].sum(axis=0) % 2 == 0))
        # Variant (ii): dim {w : w|_{S0} = 0, P^T w == 0 mod 2}
        # = |bad| - rk_{F2}(P_s4[bad])
        dim_zero_any = int(bad.sum()) - f2_rank_matrix(P_s4[bad])
        # Variant (iii): w|_{S0} free, w|_{bad} = 1, P^T w == 0 mod 2
        v_free_all1 = f2_in_span_rows(P_s4[s0_s4], P_s4[bad].sum(axis=0) % 2)

        # Also check on V_4Proper(r)
        P_v4 = rd["P_v4"]
        s0_v4 = res["s0_v4"]
        v4_free_all1 = f2_in_span_rows(P_v4[s0_v4], P_v4[~s0_v4].sum(axis=0) % 2)

        if v_free_all1 and not res["is_d3"]:
            fp_free_s0.append(name)
        if (not v_free_all1) and res["is_d3"]:
            fn_free_s0.append(name)

        rk_tag = "==rkQ" if rk_S0_f2 == res["rk_S0_q"] else f"rkQ={res['rk_S0_q']}"
        assert rk_P_f2 == res["rk_P_q"], f"{name}: P_r rank mismatch F2={rk_P_f2} vs Q={res['rk_P_q']}"
        print(
            f"  {name:<16} (r={pt.r:2d}): rkF2(P|S0)={rk_S0_f2:3d}/{rk_P_f2:<3} ({rk_tag:<7}) | "
            f"[w_S0=0,w_bad=1]={str(v_zero_all1):5s}, dim(w_bad!=0)={dim_zero_any:3d}, "
            f"[w_S0=free,w_bad=1]={str(v_free_all1):5s} (V4:{str(v4_free_all1):5s})"
        )

    print(f"\n  [1A.1] Exact rank comparison across all r<=10 controls: rkF2(P_r)==rkQ(P_r) always, while rkF2(P_r|S0)<rkQ(P_r|S0) mismatches = {rank_mismatches}")
    print(f"  [1A.2] Variant [w_S0=free, w_bad=1] false positives on NON-D-reducible patches: {fp_free_s0}")
    print(f"  [1A.3] Variant [w_S0=free, w_bad=1] false negatives on D-reducible patches: {fn_free_s0}")

    # Explicit Soundness Counterexample M_even
    counts, nv_ext = build_even_planar_exterior_c6()
    r6 = get_ring_data(6)
    P6 = r6["P_s4"]
    # Verify counts in Col_Z(P_6) via Fraction solve
    # Check least-squares -> exact integer
    y_est, *_ = np.linalg.lstsq(P6.astype(float), counts.astype(float), rcond=None)
    y_int = round_to_exact_int_vector(y_est)
    # Fix scaling
    scale = int(counts[0] // (P6[0] @ np.array(y_int, dtype=np.int64))) if (P6[0] @ np.array(y_int, dtype=np.int64)) != 0 else 1
    # Direct exact solve via numpy + rounding since P6 has rank 15!
    # Pick 15 independent rows of P6
    pivs_rows = []
    bm_list = [sum(int(P6[i, j]) << j for j in range(15)) for i in range(31)]
    piv_map: Dict[int, int] = {}
    for i, bm in enumerate(bm_list):
        x = bm
        while x:
            hb = x.bit_length() - 1
            if hb not in piv_map:
                piv_map[hb] = x
                pivs_rows.append(i)
                break
            x ^= piv_map[hb]
    assert len(pivs_rows) == 15
    y_sol = np.linalg.solve(P6[pivs_rows].astype(float), counts[pivs_rows].astype(float))
    y_int = [int(round(v)) for v in y_sol]
    assert np.all(P6 @ np.array(y_int, dtype=np.int64) == counts), "M_even not in Col_Z(P_6)!"
    assert np.all(counts % 4 == 0)
    # Specifically on W_6:
    s0_w6 = results["W_6"]["s0_s4"]
    assert np.all(counts[~s0_w6] == 0) and np.all(counts[s0_w6] > 0)
    print("  [1A.4 SOUNDNESS REFUTATION] Explicit planar triangulated exterior M_even (W_6 + Octahedron face, V=10):")
    print(f"        N_{{M_even}} in Col_Z(P_6) verified exact (y_int = {y_int});")
    print(f"        N_{{M_even}}(kappa) in {sorted(set(int(x) for x in counts))} == 0 (mod 4) for ALL 31 orbits!")
    print("        Therefore ANY P_r^T w == 0 (mod 2) parity condition satisfies w^T N_M == 0 (mod 2) trivially")
    print("        even on positive planar exteriors, and is UNSOUND for certifying N_M > 0.")
    print("  [TEST 1A VERDICT]: NOTHING SURVIVES — char-2 P_r mod 2 gives zero new sound D-reducibility.")


# =============================================================================
# 5. TEST 1B: F_4 FACE-COLORING IDEAL + STEPANOV POLYNOMIALS & 2-CONE CUBES
# =============================================================================

def eval_mon_f4(exps: Tuple[int, ...], x: Tuple[int, ...]) -> int:
    res = 1
    for e, xi in zip(exps, x):
        if e == 0:
            continue
        if xi == 0:
            return 0
        v = xi
        for _ in range(e - 1):
            v = F4_MUL[v][xi]
        res = F4_MUL[res][v]
    return res


def min_f4_poly_deg_and_nnz(pts: List[Tuple[int, ...]], vals: List[int]) -> Tuple[int, int, int]:
    """
    Find exact minimum F_4 polynomial degree d* agreeing with vals on pts,
    plus exact rank of Poly_{<=d*} on pts and a monomial sparsity check at d*.
    """
    k = len(pts[0])
    mons = sorted(itertools.product(range(4), repeat=k), key=lambda e: (sum(e), e))
    pivs: Dict[int, Tuple[int, int]] = {}
    piv_coeffs: Dict[int, Dict[int, int]] = {}
    t1 = sum(((v & 1) << i) for i, v in enumerate(vals))
    tw = sum((((v >> 1) & 1) << i) for i, v in enumerate(vals))

    def solve_in_span(x1: int, xw: int) -> Optional[Dict[int, int]]:
        used: Dict[int, int] = {}
        while True:
            hb = max(x1.bit_length(), xw.bit_length()) - 1
            if hb < 0:
                return used
            pv = pivs.get(hb)
            if pv is None:
                return None
            coeff = ((x1 >> hb) & 1) | (((xw >> hb) & 1) << 1)
            s1, sw = f4_scale_bits(pv[0], pv[1], coeff)
            x1 ^= s1
            xw ^= sw
            for m_idx, mc in piv_coeffs[hb].items():
                nv = used.get(m_idx, 0) ^ F4_MUL[coeff][mc]
                if nv == 0:
                    used.pop(m_idx, None)
                else:
                    used[m_idx] = nv

    cur_d = -1
    for m_idx, exps in enumerate(mons):
        d = sum(exps)
        if d > cur_d:
            if cur_d >= 0:
                sol = solve_in_span(t1, tw)
                if sol is not None:
                    return cur_d, len(pivs), len(sol)
            cur_d = d
        x1, xw = 0, 0
        for i, pt in enumerate(pts):
            v = eval_mon_f4(exps, pt)
            if v & 1:
                x1 |= 1 << i
            if v & 2:
                xw |= 1 << i
        comb: Dict[int, int] = {m_idx: 1}
        while True:
            hb = max(x1.bit_length(), xw.bit_length()) - 1
            if hb < 0:
                break
            pv = pivs.get(hb)
            if pv is None:
                coeff = ((x1 >> hb) & 1) | (((xw >> hb) & 1) << 1)
                inv = F4_INV[coeff]
                pivs[hb] = f4_scale_bits(x1, xw, inv)
                piv_coeffs[hb] = {k2: F4_MUL[inv][v2] for k2, v2 in comb.items()}
                break
            coeff = ((x1 >> hb) & 1) | (((xw >> hb) & 1) << 1)
            s1, sw = f4_scale_bits(pv[0], pv[1], coeff)
            x1 ^= s1
            xw ^= sw
            for k2, v2 in piv_coeffs[hb].items():
                nv = comb.get(k2, 0) ^ F4_MUL[coeff][v2]
                if nv == 0:
                    comb.pop(k2, None)
                else:
                    comb[k2] = nv
    sol = solve_in_span(t1, tw)
    if sol is not None:
        return cur_d, len(pivs), len(sol)
    return -1, len(pivs), -1


def min_deg_2cone_f4_decomp(
    pts: List[Tuple[int, ...]], s0_mask: np.ndarray, surv1: List[Tuple[int, ...]], surv2: List[Tuple[int, ...]]
) -> List[Tuple[int, int, int, int, bool]]:
    """
    For each degree d = 1..max_deg, check if I_bad(x) = w_1(x) + w_2(x) over F_4
    where w_1 in Poly_{<=d} cap (K_1^surv)^perp and w_2 in Poly_{<=d} cap (K_2^surv)^perp.
    """
    n_pts = len(pts)
    k = len(pts[0])
    mons = sorted(itertools.product(range(4), repeat=k), key=lambda e: (sum(e), e))
    max_deg = 3 * k
    E_all = np.zeros((len(mons), n_pts), dtype=np.uint8)
    for j, e in enumerate(mons):
        for i, pt in enumerate(pts):
            E_all[j, i] = eval_mon_f4(e, pt)

    t1 = sum((1 << i) for i in range(n_pts) if not s0_mask[i])
    rows_out = []
    pivs: Dict[int, Tuple[int, int]] = {}
    basis_d: List[Tuple[int, int]] = []
    m_ptr = 0
    for d in range(1, max_deg + 1):
        while m_ptr < len(mons) and sum(mons[m_ptr]) <= d:
            x1 = sum(((int(E_all[m_ptr, i]) & 1) << i) for i in range(n_pts))
            xw = sum((((int(E_all[m_ptr, i]) >> 1) & 1) << i) for i in range(n_pts))
            while True:
                hb = max(x1.bit_length(), xw.bit_length()) - 1
                if hb < 0:
                    break
                pv = pivs.get(hb)
                if pv is None:
                    coeff = ((x1 >> hb) & 1) | (((xw >> hb) & 1) << 1)
                    pivs[hb] = f4_scale_bits(x1, xw, F4_INV[coeff])
                    basis_d.append(pivs[hb])
                    break
                coeff = ((x1 >> hb) & 1) | (((xw >> hb) & 1) << 1)
                s1, sw = f4_scale_bits(pv[0], pv[1], coeff)
                x1 ^= s1
                xw ^= sw
            m_ptr += 1

        rk = len(basis_d)
        B = np.zeros((rk, n_pts), dtype=np.uint8)
        for r_i, (b1, bw) in enumerate(basis_d):
            for i in range(n_pts):
                B[r_i, i] = ((b1 >> i) & 1) | (((bw >> i) & 1) << 1)

        def f4_null_vecs(surv_list: List[Tuple[int, ...]]) -> List[Tuple[int, int]]:
            pivs_n: Dict[int, Tuple[int, int]] = {}
            for q in surv_list:
                row = np.zeros(rk, dtype=np.uint8)
                for c in q:
                    row ^= B[:, c]
                x1 = sum(((int(v) & 1) << j) for j, v in enumerate(row))
                xw = sum((((int(v) >> 1) & 1) << j) for j, v in enumerate(row))
                while True:
                    hb = max(x1.bit_length(), xw.bit_length()) - 1
                    if hb < 0:
                        break
                    pv = pivs_n.get(hb)
                    if pv is None:
                        coeff = ((x1 >> hb) & 1) | (((xw >> hb) & 1) << 1)
                        pivs_n[hb] = f4_scale_bits(x1, xw, F4_INV[coeff])
                        break
                    coeff = ((x1 >> hb) & 1) | (((xw >> hb) & 1) << 1)
                    s1, sw = f4_scale_bits(pv[0], pv[1], coeff)
                    x1 ^= s1
                    xw ^= sw
            hbs = sorted(pivs_n.keys())
            rref = dict(pivs_n)
            for hb in hbs:
                p1, pw = rref[hb]
                for hb2 in hbs:
                    if hb2 < hb:
                        c2 = ((p1 >> hb2) & 1) | (((pw >> hb2) & 1) << 1)
                        if c2:
                            s1, sw = f4_scale_bits(rref[hb2][0], rref[hb2][1], c2)
                            p1 ^= s1
                            pw ^= sw
                rref[hb] = (p1, pw)
            p_set = set(hbs)
            out_vecs = []
            for fc in range(rk):
                if fc in p_set:
                    continue
                v1, vw = 0, 0
                for i in range(n_pts):
                    if B[fc, i] & 1:
                        v1 ^= 1 << i
                    if B[fc, i] & 2:
                        vw ^= 1 << i
                for hb, (p1, pw) in rref.items():
                    cf = ((p1 >> fc) & 1) | (((pw >> fc) & 1) << 1)
                    if cf:
                        for i in range(n_pts):
                            val = F4_MUL[cf][B[hb, i]]
                            if val & 1:
                                v1 ^= 1 << i
                            if val & 2:
                                vw ^= 1 << i
                out_vecs.append((v1, vw))
            return out_vecs

        v1s = f4_null_vecs(surv1)
        v2s = f4_null_vecs(surv2)
        piv_tot: Dict[int, Tuple[int, int]] = {}
        for x1, xw in v1s + v2s:
            while True:
                hb = max(x1.bit_length(), xw.bit_length()) - 1
                if hb < 0:
                    break
                pv = piv_tot.get(hb)
                if pv is None:
                    coeff = ((x1 >> hb) & 1) | (((xw >> hb) & 1) << 1)
                    piv_tot[hb] = f4_scale_bits(x1, xw, F4_INV[coeff])
                    break
                coeff = ((x1 >> hb) & 1) | (((xw >> hb) & 1) << 1)
                s1, sw = f4_scale_bits(pv[0], pv[1], coeff)
                x1 ^= s1
                xw ^= sw
        x1, xw = t1, 0
        ok_bad = False
        while True:
            hb = max(x1.bit_length(), xw.bit_length()) - 1
            if hb < 0:
                ok_bad = True
                break
            pv = piv_tot.get(hb)
            if pv is None:
                ok_bad = False
                break
            coeff = ((x1 >> hb) & 1) | (((xw >> hb) & 1) << 1)
            s1, sw = f4_scale_bits(pv[0], pv[1], coeff)
            x1 ^= s1
            xw ^= sw
        rows_out.append((d, rk, len(v1s), len(v2s), ok_bad))
        if ok_bad:
            break
    return rows_out


def run_test_1b(results: Dict[str, dict], lean_certs: Dict[str, List[int]]) -> None:
    print("\n" + "=" * 116)
    print("TEST 1B: F_4 FACE-COLORING IDEAL + STEPANOV POLYNOMIALS MODULO NON-CROSSING & KEMPE CUBES")
    print("=" * 116)

    # 3a. Polynomial degree & sparsity of I_bad(x) and birkhoffW1/W2 over F_4[x]/I_prop
    r6 = get_ring_data(6)
    cols6_v4 = r6["v4_cols"]
    pts6_v4 = [c[1:] for c in cols6_v4]
    pin_idx6 = [i for i, c in enumerate(cols6_v4) if c[1] == 1]
    pts6_pin = [cols6_v4[i][2:] for i in pin_idx6]

    print("  [1B.1] Minimal F_4 polynomial degree & sparsity of I_bad(x) (and birkhoffW1/W2 mod 2) on r=6:")
    w1_deg, _, w1_nnz = min_f4_poly_deg_and_nnz(pts6_v4, [x % 2 for x in lean_certs["birkhoffW1"]])
    w2_deg, _, w2_nnz = min_f4_poly_deg_and_nnz(pts6_v4, [x % 2 for x in lean_certs["birkhoffW2"]])
    print(f"    birkhoffW1 (Z: nnz=34, max|w|=15) -> F_4 mod 2: deg*={w1_deg}, mon_nnz={w1_nnz}")
    print(f"    birkhoffW2 (Z: nnz=32, max|w|= 9) -> F_4 mod 2: deg*={w2_deg}, mon_nnz={w2_nnz}")

    for pname in ["W_6", "[5^2]_1rung", "[5^3]_tri", "cf_0(Birkhoff)", "[5^6]_3rung", "T_6(G132)", "H_7=[6;5^6]", "S_8=[5^8]"]:
        s0_v4 = results[pname]["s0_v4"]
        vals_v4 = [0 if s0_v4[i] else 1 for i in range(len(cols6_v4))]
        vals_pin = [0 if s0_v4[i] else 1 for i in pin_idx6]
        d_v4, rk_v4, nnz_v4 = min_f4_poly_deg_and_nnz(pts6_v4, vals_v4)
        d_pin, rk_pin, nnz_pin = min_f4_poly_deg_and_nnz(pts6_pin, vals_pin)
        print(
            f"    {pname:<16}: V4(183) deg*={d_v4:2d} (rk={rk_v4:3d}, mon_nnz={nnz_v4:3d}) | "
            f"Pinned61(x0=0,x1=1) deg*={d_pin:2d} (rk={rk_pin:2d}, mon_nnz={nnz_pin:2d})"
        )

    # 3b. Minimal F_4 degree d* for 2-cone decomposition I_bad = w_1 + w_2 in (K_1^surv)^perp + (K_2^surv)^perp
    print("\n  [1B.2] Minimal F_4 polynomial degree d* for I_bad(x) = w_1(x) + w_2(x) in (K_1^surv)^perp + (K_2^surv)^perp:")
    for pname in ["cf_0(Birkhoff)", "T_6(G132)", "H_7=[6;5^6]", "S_8=[5^8]"]:
        s0_v4 = results[pname]["s0_v4"]
        surv1 = [q for q in r6["cubes"][1] if all(not s0_v4[c] for c in q)]
        surv2 = [q for q in r6["cubes"][2] if all(not s0_v4[c] for c in q)]
        hist = min_deg_2cone_f4_decomp(pts6_v4, s0_v4, surv1, surv2)
        print(f"    {pname:<16}: d*={hist[-1][0]} (dim={hist[-1][1]}/183) | trace(d, rk, dimK1p, dimK2p, ok)={hist}")

    # 3c. Compare Span_{F_2}(K_1^surv) cap Span_{F_2}(K_2^surv) vs Span_Q and 1_bad in U1^perp + U2^perp mod 2
    print("\n  [1B.3] 2-Cone Kempe-Cube Subspace Intersection Span(K_1^surv) cap Span(K_2^surv) over F_2 vs Q (all r<=10):")
    fp_decomp = []
    fn_int0 = []
    for name, res in results.items():
        if res["r_gt_10"]:
            continue
        pt = res["patch"]
        rd = get_ring_data(pt.r)
        n_c = len(rd["v4_cols"])
        s0_v4 = res["s0_v4"]
        bad_bm = sum((1 << i) for i in range(n_c) if not s0_v4[i])
        surv = {
            th: [sum(1 << c for c in q) for q in rd["cubes"][th] if all(not s0_v4[c] for c in q)]
            for th in (1, 2, 3)
        }
        d1_f2 = f2_rank_bitmasks(surv[1])
        d2_f2 = f2_rank_bitmasks(surv[2])
        d12_f2 = f2_rank_bitmasks(surv[1] + surv[2])
        int_f2 = d1_f2 + d2_f2 - d12_f2

        # Compute Q rank incrementally via sparse F_p RREF (dual-prime checked for r>=8)
        p1_q = mod_p_pivots_sparse(surv[1])
        d1_q = len(p1_q)
        d2_q = len(mod_p_pivots_sparse(surv[2]))
        d12_q = len(mod_p_pivots_sparse(surv[2], pivs=p1_q))
        int_q = d1_q + d2_q - d12_q
        if pt.r >= 8:
            assert mod_p_rank_sparse(surv[1] + surv[2], 998_244_353) == d12_q

        # Check 1_bad in U1^perp + U2^perp (mod 2) <=> 1_bad . v == 0 (mod 2) for all v in U1 cap U2!
        u12_basis = f2_zassenhaus_intersection(surv[1], surv[2], n_c)
        assert len(u12_basis) == int_f2
        in_perp_sum = all(((bad_bm & v).bit_count() if hasattr(int, "bit_count") else bin(bad_bm & v).count("1")) % 2 == 0 for v in u12_basis)
        if in_perp_sum and not res["is_d2"]:
            fp_decomp.append(name)
        if int_f2 > 0 and res["is_d2"]:
            fn_int0.append((name, int_f2, int_q))

        # Print key controls + all non-zero intersections + summary
        if pt.r <= 9 or pt.category == "RSST_C" or int_f2 > 0 or pt.name in ("rsst_8_D", "rsst_44_D", "rsst_76_D", "rsst_110_D"):
            print(
                f"    {name:<16} (r={pt.r:2d}, D2={str(res['is_d2']):5s}): "
                f"F2_int={int_f2:2d} (U1={d1_f2:4d}, U2={d2_f2:4d}) | Q_int={int_q:2d} | "
                f"1_bad in U1^p+U2^p(F2)={in_perp_sum}"
            )

    print(f"\n  [1B.4] Soundness check on 1_bad in U1^perp + U2^perp (F_2): FALSE POSITIVES on non-D patches = {fp_decomp}")
    print(f"  [1B.5] Completeness check on dim(U1 cap U2) == 0: D-reducible patches with dim > 0 = {fn_int0}")

    # Verify Birkhoff exact integer zero-inequality 2-cone equality certificate (since dim_Q(U1 cap U2) == 0)!
    s0_b = results["cf_0(Birkhoff)"]["s0_v4"]
    surv1_b = [q for q in r6["cubes"][1] if all(not s0_b[c] for c in q)]
    surv2_b = [q for q in r6["cubes"][2] if all(not s0_b[c] for c in q)]
    M1 = np.zeros((len(surv1_b), 183), dtype=float)
    for r_i, q in enumerate(surv1_b):
        for c in q:
            M1[r_i, c] = 1.0
    M2 = np.zeros((len(surv2_b), 183), dtype=float)
    for r_i, q in enumerate(surv2_b):
        for c in q:
            M2[r_i, c] = 1.0
    # Solve M1 @ w1 == 0 and M2 @ (1_bad - w1) == 0 via L1-sparse highs-ds LP -> exact Z scale=1!
    A_sys = np.vstack([M1, M2])
    b_sys = np.array([0.0] * len(surv1_b) + [float(sum(1 for c in q if not s0_b[c])) for q in surv2_b])
    res_eq = linprog(
        c=np.ones(366),
        A_eq=np.hstack([A_sys, -A_sys]),
        b_eq=b_sys,
        bounds=(0.0, None),
        method="highs-ds",
    )
    assert res_eq.success, "Exact Birkhoff equality TwoConeFarkas LP failed!"
    w1_eq = res_eq.x[:183] - res_eq.x[183:]
    fr_eq = [Fraction(float(x)).limit_denominator(10000) for x in w1_eq]
    lcm_eq = 1
    for fr in fr_eq:
        lcm_eq = math.lcm(lcm_eq, fr.denominator)
    w1_ex = [int(fr * lcm_eq) for fr in fr_eq]
    w2_ex = [int(lcm_eq if not s0_b[i] else 0) - w1_ex[i] for i in range(183)]
    assert all(sum(w1_ex[c] for c in q) == 0 for q in surv1_b)
    assert all(sum(w2_ex[c] for c in q) == 0 for q in surv2_b)
    assert all(w1_ex[i] + w2_ex[i] == (lcm_eq if not s0_b[i] else 0) for i in range(183))
    print(f"  [1B.6] Birkhoff exact integer EQUALITY TwoConeFarkas (sum_Q w_theta == 0 on ALL surviving cubes!):")
    print(f"        scale={lcm_eq}, max|w1|={max(abs(x) for x in w1_ex)}, max|w2|={max(abs(x) for x in w2_ex)}, nnz=({sum(x!=0 for x in w1_ex)}, {sum(x!=0 for x in w2_ex)})")

    # 3d. Adversarial random subsets on r=6 + Kempe depth t_ZK for 1-cone ZK collapse
    rng = random.Random(202612)
    s4_groups: Dict[Tuple[int, ...], List[int]] = {}
    for i, c in enumerate(cols6_v4):
        s4_groups.setdefault(canonical_s4(c), []).append(i)
    orbs6 = list(s4_groups.values())
    d_but_f2_pos, nond_f2_zero = 0, 0
    for _ in range(300):
        chosen = rng.sample(orbs6, rng.randint(5, 25))
        s0_t = np.zeros(183, dtype=bool)
        for g in chosen:
            for idx in g:
                s0_t[idx] = True
        b2_t, _, _ = compute_kempe_basin(183, s0_t, r6["kappa_cubes"], (1, 2))
        s1_t = [sum(1 << c for c in q) for q in r6["cubes"][1] if all(not s0_t[c] for c in q)]
        s2_t = [sum(1 << c for c in q) for q in r6["cubes"][2] if all(not s0_t[c] for c in q)]
        i_t = f2_rank_bitmasks(s1_t) + f2_rank_bitmasks(s2_t) - f2_rank_bitmasks(s1_t + s2_t)
        is_d_t = int(b2_t.sum()) == 183
        if is_d_t and i_t > 0:
            d_but_f2_pos += 1
        if (not is_d_t) and i_t == 0:
            nond_f2_zero += 1
    print(f"  [1B.7] 300 adversarial random S_4-subsets on r=6: D_but_F2>0={d_but_f2_pos}, nonD_but_F2=0={nond_f2_zero}")

    # Kempe depth t_ZK for 1-cone ZK
    print("\n  [1B.8] Kempe depth t_ZK at which P_r[D_3^{(t)}(S_0)] collapses to 1-cone Zero-Kempe:")
    for pname in ["cf_0(Birkhoff)", "[5^5]_strip", "[5^6]_3rung", "T_6(G132)", "H_7=[6;5^6]", "S_8=[5^8]", "cf_1(7-ring)", "rsst_2_D", "rsst_4_D", "cf_7(RSST_7)"]:
        res = results[pname]
        pt = res["patch"]
        rd = get_ring_data(pt.r)
        basin = res["s0_v4"].copy()
        t = 0
        t_zk = None
        while True:
            s4_m = np.zeros(len(rd["s4_cols"]), dtype=bool)
            for i, b in enumerate(basin):
                if b:
                    s4_m[rd["v4_to_s4"][i]] = True
            ok, _, _ = solve_exact_1cone_zk(rd["P_s4"], s4_m)
            if ok and t_zk is None:
                t_zk = t
                break
            if int(basin.sum()) == len(rd["v4_cols"]):
                break
            added = [
                idx for idx in range(len(rd["v4_cols"]))
                if not basin[idx] and any(all(any(basin[c] for c in q) for q in rd["kappa_cubes"][(idx, th)]) for th in (1, 2, 3))
            ]
            if not added:
                break
            for idx in added:
                basin[idx] = True
            t += 1
        print(f"    {pname:<16}: t_ZK = {t_zk} / t_full = {res['t3']}")


# =============================================================================
# 6. TEST 1C: TAIT-FLOW F_4 vs Q(omega) NULLSTELLENSATZ ON INTERIOR EDGES
# =============================================================================

def solve_f4_edge_ns(
    r: int,
    tris: List[Tuple[Tuple[str, int], Tuple[str, int], Tuple[str, int]]],
    kappa: Sequence[int],
    max_supp: int,
    max_deg: int,
) -> Tuple[bool, int, int, int, int, float]:
    ring_edges = {tuple(sorted([("R", i), ("R", (i + 1) % r)])) for i in range(r)}
    int_edges = sorted({
        tuple(sorted([tri[i], tri[j]]))
        for tri in tris
        for i, j in ((0, 1), (1, 2), (0, 2))
        if tuple(sorted([tri[i], tri[j]])) not in ring_edges
    })
    eid = {e: i for i, e in enumerate(int_edges)}
    eqs = []
    for tri in tris:
        es = []
        cst = 0
        for i, j in ((0, 1), (1, 2), (0, 2)):
            e = tuple(sorted([tri[i], tri[j]]))
            if e in ring_edges:
                cst ^= kappa[e[0][1]] ^ kappa[e[1][1]]
            else:
                es.append(eid[e])
        eqs.append((es, cst))

    m = len(int_edges)
    pow3 = [3**i for i in range(m)]
    pivs: Dict[int, Tuple[int, int]] = {}
    col_map: Dict[int, int] = {0: 0}
    next_col = 1
    t0 = time.perf_counter()

    for d in range(0, max_deg + 1):
        for sw in range(0, min(d, max_supp) + 1):
            for idxs in itertools.combinations(range(m), sw):
                for vals in itertools.product((1, 2), repeat=sw):
                    if sum(vals) != d:
                        continue
                    mc = sum(v * pow3[i] for i, v in zip(idxs, vals))
                    for es, cst in eqs:
                        b1, bw = 0, 0
                        if cst:
                            bi_mc = col_map.get(mc)
                            if bi_mc is None:
                                bi_mc = next_col
                                col_map[mc] = bi_mc
                                next_col += 1
                            if cst & 1:
                                b1 ^= 1 << bi_mc
                            if cst & 2:
                                bw ^= 1 << bi_mc
                        for ei in es:
                            p = pow3[ei]
                            dig = (mc // p) % 3
                            cc = (mc - 2 * p) if dig == 2 else (mc + p)
                            bi = col_map.get(cc)
                            if bi is None:
                                bi = next_col
                                col_map[cc] = bi
                                next_col += 1
                            b1 ^= 1 << bi
                        while True:
                            hb = max(b1.bit_length(), bw.bit_length()) - 1
                            if hb <= 0:
                                if (b1 & 1) or (bw & 1):
                                    return True, sw, d, len(pivs), m, time.perf_counter() - t0
                                break
                            pv = pivs.get(hb)
                            if pv is None:
                                coeff = ((b1 >> hb) & 1) | (((bw >> hb) & 1) << 1)
                                pivs[hb] = f4_scale_bits(b1, bw, F4_INV[coeff])
                                break
                            coeff = ((b1 >> hb) & 1) | (((bw >> hb) & 1) << 1)
                            s1, sw_ = f4_scale_bits(pv[0], pv[1], coeff)
                            b1 ^= s1
                            bw ^= sw_
    return False, -1, -1, len(pivs), m, time.perf_counter() - t0


def solve_qomega_edge_ns(
    r: int,
    tris: List[Tuple[Tuple[str, int], Tuple[str, int], Tuple[str, int]]],
    kappa: Sequence[int],
    max_supp: int,
    max_deg: int,
) -> Tuple[bool, int, int, int]:
    """Exact Nullstellensatz over Q(omega) (char 0, omega^2 + omega + 1 = 0)."""
    ring_edges = {tuple(sorted([("R", i), ("R", (i + 1) % r)])) for i in range(r)}
    int_edges = sorted({
        tuple(sorted([tri[i], tri[j]]))
        for tri in tris
        for i, j in ((0, 1), (1, 2), (0, 2))
        if tuple(sorted([tri[i], tri[j]])) not in ring_edges
    })
    eid = {e: i for i, e in enumerate(int_edges)}
    f4_to_qw = {1: (Fraction(1), Fraction(0)), 2: (Fraction(0), Fraction(1)), 3: (Fraction(-1), Fraction(-1))}
    eqs = []
    for tri in tris:
        es = []
        cst = (Fraction(0), Fraction(0))
        for i, j in ((0, 1), (1, 2), (0, 2)):
            e = tuple(sorted([tri[i], tri[j]]))
            if e in ring_edges:
                a, b = f4_to_qw[kappa[e[0][1]] ^ kappa[e[1][1]]]
                cst = (cst[0] + a, cst[1] + b)
            else:
                es.append(eid[e])
        eqs.append((es, cst))

    def qmul(x: Tuple[Fraction, Fraction], y: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        a, b = x
        c, d = y
        return (a * c - b * d, a * d + b * c - b * d)

    def qinv(x: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        a, b = x
        den = a * a - a * b + b * b
        return ((a - b) / den, -b / den)

    m = len(int_edges)
    pow3 = [3**i for i in range(m)]
    pivs: Dict[int, Dict[int, Tuple[Fraction, Fraction]]] = {}
    for d in range(0, max_deg + 1):
        for sw in range(0, min(d, max_supp) + 1):
            for idxs in itertools.combinations(range(m), sw):
                for vals in itertools.product((1, 2), repeat=sw):
                    if sum(vals) != d:
                        continue
                    mc = sum(v * pow3[i] for i, v in zip(idxs, vals))
                    for es, cst in eqs:
                        row: Dict[int, Tuple[Fraction, Fraction]] = {}
                        if cst[0] or cst[1]:
                            row[mc] = cst
                        for ei in es:
                            p = pow3[ei]
                            dig = (mc // p) % 3
                            cc = (mc - 2 * p) if dig == 2 else (mc + p)
                            cur = row.get(cc, (Fraction(0), Fraction(0)))
                            nv = (cur[0] + 1, cur[1])
                            if nv[0] == 0 and nv[1] == 0:
                                row.pop(cc, None)
                            else:
                                row[cc] = nv
                        while row:
                            lead = max(row.keys())
                            if lead == 0:
                                return True, sw, d, len(pivs)
                            pv = pivs.get(lead)
                            if pv is None:
                                inv = qinv(row[lead])
                                pivs[lead] = {k: qmul(v, inv) for k, v in row.items()}
                                break
                            fac = row[lead]
                            for k, v in pv.items():
                                pr = qmul(fac, v)
                                cur = row.get(k, (Fraction(0), Fraction(0)))
                                nv = (cur[0] - pr[0], cur[1] - pr[1])
                                if nv[0] == 0 and nv[1] == 0:
                                    row.pop(k, None)
                                else:
                                    row[k] = nv
    return False, -1, -1, len(pivs)


def mus_vertices(pt: PatchSpec, kappa: Sequence[int]) -> List[int]:
    active = list(range(pt.m))

    def ext_sub(sub: List[int]) -> bool:
        ss = set(sub)
        mp = {v: i for i, v in enumerate(sub)}
        sub_ra = [pt.ra[v] for v in sub]
        sub_ia = [[mp[b] for b in pt.ia[v] if b in ss] for v in sub]
        ia_lt = [[b for b in sub_ia[a] if b < a] for a in range(len(sub))]
        cols_int = [0] * len(sub)

        def bt(a: int) -> bool:
            if a == len(sub):
                return True
            forb = 0
            for t in sub_ra[a]:
                forb |= 1 << kappa[t]
            for b in ia_lt[a]:
                forb |= 1 << cols_int[b]
            avail = 15 ^ forb
            while avail:
                bit = avail & -avail
                avail ^= bit
                cols_int[a] = bit.bit_length() - 1
                if bt(a + 1):
                    return True
            return False

        return bt(0)

    for v in list(active):
        cand = [x for x in active if x != v]
        if not ext_sub(cand):
            active = cand
    return active


def run_test_1c(results: Dict[str, dict]) -> None:
    print("\n" + "=" * 116)
    print("TEST 1C: TAIT-FLOW F_4 vs Q(omega) NULLSTELLENSATZ ON INTERIOR EDGES (1 = sum A_f h_f mod y_e^3 - 1)")
    print("=" * 116)

    # 1. Adversarial S_0 controls (MUST ALL return False!)
    print("  [1C.1] Adversarial S_0 controls (extendable colorings must NEVER refute):")
    for pname, lim_s, lim_d in [("W_5", 4, 4), ("[5^2]_1rung", 3, 3), ("cf_0(Birkhoff)", 3, 3), ("T_6(G132)", 2, 2), ("S_8=[5^8]", 2, 2)]:
        res = results[pname]
        pt = res["patch"]
        rd = get_ring_data(pt.r)
        s0_cols = [c for c, ok in zip(rd["s4_cols"], res["s0_s4"]) if ok]
        for k in s0_cols[:3]:
            ok, _, _, _, _, _ = solve_f4_edge_ns(pt.r, pt.tris, k, lim_s, lim_d)
            assert not ok, f"BUG: S_0 coloring {k} refuted on {pname}!"
        print(f"    {pname:<16}: 3/3 S_0 controls returned False at (supp<={lim_s}, deg<={lim_d}) [PASS]")

    # 2. Bidirectional Char-2 (F_4) vs Char-0 (Q(omega)) comparison on W_5, [5^2], [5^3], Birkhoff
    print("\n  [1C.2] Exact F_4 (char 2) vs Q(omega) (char 0) Nullstellensatz comparison:")
    for pname, max_s, max_d, limit_q in [("W_5", 5, 5, 5), ("[5^2]_1rung", 4, 4, 18), ("[5^3]_tri", 4, 4, 6), ("cf_0(Birkhoff)", 3, 4, 3)]:
        res = results[pname]
        pt = res["patch"]
        rd = get_ring_data(pt.r)
        bad_cols = [c for c, ok in zip(rd["s4_cols"], res["s0_s4"]) if not ok]
        f4_hist: Counter = Counter()
        comp_rows = []
        for idx, k in enumerate(bad_cols):
            ok4, sw4, d4, piv4, e_int, _ = solve_f4_edge_ns(pt.r, pt.tris, k, max_s, max_d)
            assert ok4
            f4_hist[(sw4, d4)] += 1
            if idx < limit_q:
                okq, swq, dq, pivq = solve_qomega_edge_ns(pt.r, pt.tris, k, max_s, max_d)
                assert okq
                comp_rows.append((k, (sw4, d4, piv4), (swq, dq, pivq)))
        print(f"    {pname:<16} (bad={len(bad_cols):2d}, E_int={len(pt.tris)*3//2 - pt.r//2 if False else e_int:2d}): F_4 (supp*,deg*) hist = {dict(sorted(f4_hist.items()))}")
        for k, r4, rq in comp_rows[:4]:
            winner = "F_4_WINS" if (r4[1], r4[0]) < (rq[1], rq[0]) else ("Q(w)_WINS" if (rq[1], rq[0]) < (r4[1], r4[0]) else "TIE")
            print(f"      {k}: F_4=(supp={r4[0]},deg={r4[1]},piv={r4[2]}) vs Q(w)=(supp={rq[0]},deg={rq[1]},piv={rq[2]}) -> {winner}")

    # 3. F_4 scaling across Birkhoff, cf_1, T_6, H_7, S_8, rsst_3_C, rsst_25_C, cid=299, cid=315
    print("\n  [1C.3] F_4 Nullstellensatz scaling & MUS analysis across Birkhoff, cf_1, T_6, H_7, S_8, & C-only RSST:")
    for pname, max_s, max_d, max_test in [
        ("cf_0(Birkhoff)", 3, 4, 15),
        ("cf_1(7-ring)", 3, 4, 52),
        ("T_6(G132)", 3, 4, 11),
        ("H_7=[6;5^6]", 3, 4, 4),
        ("S_8=[5^8]", 3, 4, 7),
    ]:
        res = results[pname]
        pt = res["patch"]
        rd = get_ring_data(pt.r)
        bad_cols = [c for c, ok in zip(rd["s4_cols"], res["s0_s4"]) if not ok]
        hist: Counter = Counter()
        mus_hist: Counter = Counter()
        e_int = 3 * pt.m + pt.r - 3
        for k in bad_cols[:max_test]:
            mus_hist[len(mus_vertices(pt, k))] += 1
            ok, sw, d, piv, e_cnt, _ = solve_f4_edge_ns(pt.r, pt.tris, k, max_s, max_d)
            assert e_cnt == e_int
            hist[(sw, d) if ok else (f">{max_s}", f">{max_d}")] += 1
        print(
            f"    {pname:<16} (m={pt.m:2d}, E_int={e_int:2d}, tested={min(len(bad_cols), max_test)}/{len(bad_cols)}): "
            f"MUS_m={dict(sorted(mus_hist.items()))}, F_4(supp*,deg*)={dict(sorted(hist.items(), key=lambda x: str(x[0])))}"
        )

    # Compare kappa in D(S_0)\S_0 vs kappa notin D(S_0) for C-only rsst_3_C (r=8) and rsst_25_C (r=9)
    for cname, sample_lim in [("rsst_3_C", 10), ("rsst_25_C", 6)]:
        res = results[cname]
        pt = res["patch"]
        rd = get_ring_data(pt.r)
        s0_v4 = res["s0_v4"]
        d3_v4 = res["d3_v4"]
        in_d_bad = [rd["v4_cols"][i] for i in range(len(rd["v4_cols"])) if d3_v4[i] and not s0_v4[i]]
        out_d_bad = [rd["v4_cols"][i] for i in range(len(rd["v4_cols"])) if not d3_v4[i]]
        rng = random.Random(99)
        for label, pool in [("in_D(S0)\\S0", in_d_bad), ("notin_D(S0)", out_d_bad)]:
            picks = rng.sample(pool, min(sample_lim, len(pool)))
            h: Counter = Counter()
            mh: Counter = Counter()
            for k in picks:
                mh[len(mus_vertices(pt, k))] += 1
                ok, sw, d, _, e_cnt, _ = solve_f4_edge_ns(pt.r, pt.tris, k, 3, 3)
                h[(sw, d) if ok else (">3", ">3")] += 1
            print(
                f"    {cname:<10} [{label:<11}] (pool={len(pool):4d}, samp={len(picks):2d}, E_int={3*pt.m+pt.r-3}): "
                f"MUS_m={dict(sorted(mh.items()))}, F_4(<=3,<=3)={dict(sorted(h.items(), key=lambda x: str(x[0])))}"
            )

    # r=14 RSST C-only cid=299 and D-reducible cid=109, cid=315: MUS distribution + (2,2) & (3,3) tests
    rng = random.Random(202614)
    for cname in ["rsst_109_D", "rsst_299_C", "rsst_315_D"]:
        pt = results[cname]["patch"]
        bad_samp = []
        s_init_bad_samp = []
        for _ in range(300):
            c = [0, 1]
            for pos in range(2, pt.r):
                forb = {c[-1]} | ({c[0]} if pos == pt.r - 1 else set())
                c.append(rng.choice([x for x in range(4) if x not in forb]))
            if not pt.extends(c):
                bad_samp.append(tuple(c))
                if pt.eq_r is not None and pt.extends_quotient(c):
                    s_init_bad_samp.append(tuple(c))
        mh: Counter = Counter()
        for k in bad_samp[:80]:
            mh[len(mus_vertices(pt, k))] += 1
        # Test F_4 at (2,2) across [min-MUS, max-MUS, S_init] and (3,3) on key representatives
        test_picks = sorted(bad_samp[:30], key=lambda k: len(mus_vertices(pt, k)))
        probes = [test_picks[0], test_picks[-1]] + (s_init_bad_samp[:1] if s_init_bad_samp else [])
        res_22 = []
        for k in probes:
            ms_sz = len(mus_vertices(pt, k))
            ok, sw, d, piv, _, dt = solve_f4_edge_ns(pt.r, pt.tris, k, 2, 2)
            res_22.append(f"(MUS={ms_sz}: ok={ok}, piv={piv}, {dt:.2f}s)")
        deep_probes = [test_picks[0]] + (s_init_bad_samp[:1] if s_init_bad_samp else [])
        res_33 = []
        for k in deep_probes:
            ms_sz = len(mus_vertices(pt, k))
            ok, sw, d, piv, _, dt = solve_f4_edge_ns(pt.r, pt.tris, k, 3, 3)
            res_33.append(f"(MUS={ms_sz}: ok={ok}, sw={sw}, d={d}, piv={piv}, {dt:.1f}s)")
        print(
            f"    {cname:<12} (r=14, m={pt.m:2d}, E_int={3*pt.m+pt.r-3:2d}): MUS_m(80)={dict(sorted(mh.items()))}\n"
            f"      F4(<=2,<=2): {'; '.join(res_22)}\n"
            f"      F4(<=3,<=3): {'; '.join(res_33)}"
        )


def main() -> None:
    t0 = time.perf_counter()
    patches, lean_certs = build_control_gauntlet()
    results = verify_control_gauntlet(patches, lean_certs)
    run_test_1a(results)
    run_test_1b(results, lean_certs)
    run_test_1c(results)

    print("\n" + "=" * 116)
    print(f"END-TO-END RUN COMPLETE (runtime = {time.perf_counter() - t0:.2f}s) — SEE VERDICT BLOCKS ABOVE")
    print("=" * 116)


if __name__ == "__main__":
    main()
