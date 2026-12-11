#!/usr/bin/env python3
"""
Route 2 Adversarial Breaker (R2) — Counterexample Hunt Against Bernstein [0, 1/4] Positivity & Root Floor
========================================================================================================

Strict Alpöge Section B.6 adversarial search attempting to FALSIFY:
  (H1) Bernstein positivity b_k(G) >= 0 (or b_k(G) > 0) for
           B_G(u) = (1 + 4u)^d R_G(u / (1 + 4u)) = sum_{k=0}^d b_k(G) u^k,
       where Q_G(t) = (1 - t) R_G(t), d = deg R_G.
  (H2) Zero-free interval [0, 1/4]: push smallest positive real root t_min^+(G) of R_G(t)
       below R1's 0.3209808... record, below 0.30, and ideally <= 1/4 = 0.25.

NUMERICAL SAFETY & ZERO-TRUST CROSS-VERIFICATION:
  - All searches strictly keep V <= 70 (max |R_g| <= 2^70 << 2^127, preventing probe_7b __int128 overflow).
  - R_G(t) is batch-evaluated via `./probe_7b_fast_transfer_dp -v`, and b_k(G) is ALWAYS recomputed in
    100% exact arbitrary-precision Python BigInt (`bernstein_quarter_bigint`).
  - Top champions across all objectives are independently re-verified from scratch with pure-Python
    `probe_7_bernstein_and_transfer_dp.compute_Q_transfer_dp` (zero C++ trust!) + exact integer/Fraction
    Sturm root counting on [0, 1/4] + exact Fraction root bracketing of t_min^+(G) to <= 2^{-50}.

FAMILIES & OBJECTIVES:
  - Family 2 (Structured Extremal Triangulation Duals):
      * Generalized Watermelons W_{m, p} (parallel, 5-connected alternating-ladder, zigzag, twisted);
      * Apollonian / iterated Kleetopes (K(K_4), K^2(K_4), K(Oct), K(Ico), K(Cube), K(TruncTet)=C28*,
        K(Cuboctahedron), K(RhombicDodecahedron), K(TruncCube)=T30, K(Prism_k), and flipped Kleetopes);
      * High-hub I6C spheres (G_28, AntiprismCap(n) n=5..16, HelicalAntiprism / Fullerenes C20..C60);
      * Bipartite Eulerian triangulation duals (8 | #Tait: TruncOct, Prisms, Batagelj family + Eulerian SA).
  - Family 1 (Multi-Scale Pachner Diagonal-Flip SA + Progressive Vertex-Split Growth, V_T in {16..30}):
      * Both 4-connected triangulations (min_deg >= 4, sep3 == 0) AND general simple 3-connected triangulations;
      * Separate optimization across 4 distinct objectives:
          (b)  smallest positive real root t_min^+(G) of R_G(t);
          (a1) min_{1 <= k <= d} (b_k / b_{k-1});
          (a2) normalized interior Bernstein amplitude min_{1 <= k <= d-1} c_k (c_k = b_k / (C(d,k)*4^k))
               and interior valley ratio min_{1 <= k <= d-1} c_k / min(c_{k-1}, c_{k+1});
          (a3) Obrechkoff spectral root-angle ratio min_i |arg(u_i)| / (pi / d) (d >= 2).
"""
from __future__ import annotations

from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import reduce
import json
import math
from math import comb, gcd, lcm
from pathlib import Path
import random
import subprocess
import sys
import time
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from gauntlet import build_gauntlet, build_web, dual_cubic_from_oriented_triangulation
from probe_2_genus_poly import compute_Q_poly, make_extra_planar_cubics
from probe_7_bernstein_and_transfer_dp import compute_Q_transfer_dp, greedy_min_cutwidth_order
from seed_e2_stepanov_2adic import batagelj_eulerian_step, is_bipartite_cubic

BIN_7B = HERE / "probe_7b_fast_transfer_dp"
OUT_JSON = HERE / "breaker_r2_records.json"

# Known R1 champions for seeding & baseline comparison
ROOT_VT16_FACES = [
    (5, 1, 4), (3, 6, 0), (5, 4, 7), (11, 0, 6), (6, 12, 1), (2, 7, 8), (8, 9, 15),
    (15, 10, 2), (7, 2, 5), (11, 5, 14), (7, 4, 3), (11, 1, 5), (8, 0, 11), (12, 3, 4),
    (12, 4, 1), (6, 1, 11), (12, 6, 3), (0, 7, 3), (10, 14, 5), (8, 7, 0), (13, 15, 9),
    (14, 9, 11), (5, 2, 10), (10, 13, 14), (2, 8, 15), (11, 9, 8), (13, 10, 15), (9, 14, 13),
]
ROOT_VT19_FACES = [
    (4, 5, 16), (4, 7, 2), (0, 6, 16), (2, 7, 8), (8, 9, 15), (15, 10, 2), (2, 5, 4),
    (11, 5, 14), (7, 4, 1), (5, 11, 16), (1, 3, 7), (1, 12, 3), (12, 6, 3), (3, 6, 18),
    (10, 14, 5), (13, 15, 9), (14, 9, 11), (5, 2, 10), (10, 13, 14), (2, 8, 15), (11, 9, 8),
    (13, 10, 15), (9, 14, 13), (16, 1, 4), (16, 11, 17), (16, 6, 12), (16, 12, 1),
    (17, 0, 16), (17, 11, 8), (17, 8, 7), (18, 6, 0), (18, 0, 17), (18, 17, 7), (18, 7, 3),
]
ICO_FACES = [
    (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
    (1, 6, 2), (2, 7, 3), (3, 8, 4), (4, 9, 5), (5, 10, 1),
    (6, 7, 2), (7, 8, 3), (8, 9, 4), (9, 10, 5), (10, 6, 1),
    (11, 7, 6), (11, 8, 7), (11, 9, 8), (11, 10, 9), (11, 6, 10),
]
OCT_FACES = [
    (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 1),
    (5, 2, 1), (5, 3, 2), (5, 4, 3), (5, 1, 4),
]
TET_FACES = [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]


# ==================================================================================================
# 1. EXACT POLYNOMIAL, BERNSTEIN, STURM & GRAPH TOPOLOGY UTILITIES
# ==================================================================================================

def poly_trim(p: list[int] | list[Fraction]) -> list:
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def bernstein_quarter_bigint(R: list[int]) -> list[int]:
    """Exact Python BigInt Bernstein coefficients b_0..b_d of B_G(u) = (1+4u)^d R_G(u/(1+4u))."""
    c = poly_trim(R)
    d = len(c) - 1
    b = [0] * (d + 1)
    for g, rg in enumerate(c):
        m = d - g
        for j in range(m + 1):
            b[g + j] += rg * comb(m, j) * (1 << (2 * j))
    return b


def eval_poly_frac(coeffs: list[int], t: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * t + c
    return acc


def _poly_prim(p: list[int]) -> list[int]:
    p = poly_trim([int(x) for x in p])
    g = reduce(gcd, (abs(c) for c in p if c != 0), 0)
    return [c // g for c in p] if g > 1 else p


def _poly_divmod_frac(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    a = poly_trim(a)
    b = poly_trim(b)
    if len(a) < len(b):
        return [Fraction(0)], a
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    rem = list(a)
    lb = b[-1]
    for k in range(len(a) - len(b), -1, -1):
        coef = rem[k + len(b) - 1] / lb
        q[k] = coef
        if coef != 0:
            for j in range(len(b)):
                rem[k + j] -= coef * b[j]
    return q, poly_trim(rem)


def build_sturm_chain(R: list[int]) -> list[list[int]]:
    """Build exact integer squarefree Sturm chain for R(t)."""
    p = [Fraction(x) for x in poly_trim(R)]
    if len(p) <= 1:
        return [_poly_prim([int(p[0])])]
    dp = [i * p[i] for i in range(1, len(p))]
    a, b = list(p), list(dp)
    while len(b) > 1 or b[0] != 0:
        _, r = _poly_divmod_frac(a, b)
        a, b = b, r
    if len(a) > 1:
        p, _ = _poly_divmod_frac(p, a)
    den = 1
    for c in p:
        den = lcm(den, c.denominator)
    p0 = _poly_prim([int(c * den) for c in p])
    if p0[-1] < 0:
        p0 = [-c for c in p0]
    p1 = _poly_prim([i * p0[i] for i in range(1, len(p0))])
    chain = [p0, p1]
    while len(chain[-1]) > 1:
        _, r = _poly_divmod_frac([Fraction(x) for x in chain[-2]], [Fraction(x) for x in chain[-1]])
        if len(r) == 1 and r[0] == 0:
            break
        den = 1
        for c in r:
            den = lcm(den, c.denominator)
        chain.append(_poly_prim([-int(c * den) for c in r]))
    return chain


def _sign_variations(vals: list[Fraction]) -> int:
    nz = [1 if v > 0 else -1 for v in vals if v != 0]
    return sum(1 for i in range(len(nz) - 1) if nz[i] != nz[i + 1])


def sturm_count_closed_interval(chain: list[list[int]], a: Fraction, b: Fraction) -> int:
    """Exact count of distinct real roots of chain[0] in closed interval [a, b] (for a < b)."""
    p0 = chain[0]
    if len(p0) <= 1:
        return 1 if p0[0] == 0 else 0
    # Shift endpoints slightly if either is an exact root, or handle explicitly:
    cnt = 0
    a_is_root = (eval_poly_frac(p0, a) == 0)
    b_is_root = (eval_poly_frac(p0, b) == 0)
    if a_is_root:
        cnt += 1
    # If a or b is a root, divide out (t - a) or (t - b) or nudge endpoint to safe interior fraction
    if a_is_root or b_is_root:
        # Exact polynomial division by (t - r) for exact boundary roots
        rem_p = [Fraction(x) for x in p0]
        if a_is_root:
            rem_p, _ = _poly_divmod_frac(rem_p, [-a, Fraction(1)])
        if b_is_root:
            cnt += 1
            rem_p, _ = _poly_divmod_frac(rem_p, [-b, Fraction(1)])
        den = 1
        for c in rem_p:
            den = lcm(den, c.denominator)
        sub_chain = build_sturm_chain([int(c * den) for c in rem_p])
        if len(sub_chain[0]) <= 1:
            return cnt
        va = _sign_variations([eval_poly_frac(p, a) for p in sub_chain])
        vb = _sign_variations([eval_poly_frac(p, b) for p in sub_chain])
        return cnt + (va - vb)
    va = _sign_variations([eval_poly_frac(p, a) for p in chain])
    vb = _sign_variations([eval_poly_frac(p, b) for p in chain])
    return va - vb


def exact_min_pos_root_bracket(R: list[int], tol_bits: int = 50) -> tuple[bool, Fraction | None, Fraction | None]:
    """
    Use exact integer Sturm chain + Fraction bisection to find whether R has any positive real root,
    and if so isolate the smallest positive real root t_min^+ in [lo, hi] with hi - lo <= 2^{-tol_bits}.
    Returns (has_pos_root, lo, hi).
    """
    R = poly_trim(R)
    if len(R) <= 1:
        return False, None, None
    chain = build_sturm_chain(R)
    # Cauchy bound on positive roots: 1 + max_{k < d} |R_k| / |R_d|
    upper_int = 2 + max(abs(c) for c in R[:-1]) // abs(R[-1])
    if sturm_count_closed_interval(chain, Fraction(0), Fraction(upper_int)) == 0:
        return False, None, None
    lo, hi = Fraction(0), Fraction(upper_int)
    # Shrink upper bound first if roots exist in smaller dyadic intervals
    for p2 in (Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4), Fraction(8)):
        if p2 < hi and sturm_count_closed_interval(chain, Fraction(0), p2) > 0:
            hi = p2
            break
    while hi - lo > Fraction(1, 1 << tol_bits):
        mid = (lo + hi) / 2
        if eval_poly_frac(R, mid) == 0 and sturm_count_closed_interval(chain, lo, mid) == 1:
            return True, mid, mid
        c_left = sturm_count_closed_interval(chain, lo, mid)
        if c_left > 0:
            hi = mid
        else:
            lo = mid
    return True, lo, hi


def faces_to_dual_rot(faces: list[tuple[int, int, int]], n_tri_v: int | None = None) -> list[tuple[int, int, int]]:
    """Verify simple consistently oriented spherical triangulation and return exact CCW cubic dual."""
    dir_to_f: dict[tuple[int, int], int] = {}
    undir: set[tuple[int, int]] = set()
    verts: set[int] = set()
    for fi, (a, b, c) in enumerate(faces):
        assert len({a, b, c}) == 3, f"Degenerate face {faces[fi]}"
        verts.update((a, b, c))
        for u, v in ((a, b), (b, c), (c, a)):
            assert (u, v) not in dir_to_f, f"Duplicate/inconsistent directed edge {(u, v)}"
            dir_to_f[(u, v)] = fi
            undir.add((min(u, v), max(u, v)))
    vt = len(verts)
    if n_tri_v is not None:
        assert vt == n_tri_v, f"Expected V_T={n_tri_v}, got {vt}"
    assert len(undir) == 3 * vt - 6 and len(faces) == 2 * vt - 4
    assert all((v, u) in dir_to_f for (u, v) in dir_to_f)
    return [(dir_to_f[(b, a)], dir_to_f[(c, b)], dir_to_f[(a, c)]) for (a, b, c) in faces]


def check_triangulation_connectivity(faces: list[tuple[int, int, int]], vt: int) -> dict[str, object]:
    """Return min_deg, max_deg, deg_dist, n_sep3, n_sep4, is_4conn, is_bipartite_dual."""
    adj = [set() for _ in range(vt)]
    fset = {frozenset(f) for f in faces}
    for a, b, c in faces:
        for u, v in ((a, b), (b, c), (c, a)):
            adj[u].add(v)
            adj[v].add(u)
    degs = [len(s) for s in adj]
    n_sep3 = 0
    for u in range(vt):
        for v in adj[u]:
            if v <= u:
                continue
            for w in (adj[u] & adj[v]):
                if w > v and frozenset((u, v, w)) not in fset:
                    n_sep3 += 1
    n_sep4 = 0
    for u in range(vt):
        for v in adj[u]:
            if v <= u:
                continue
            for w in adj[v]:
                if w <= u or w in adj[u]:
                    continue
                for x in (adj[u] & adj[w]):
                    if x > v and x not in adj[v]:
                        n_sep4 += 1
    return {
        "min_deg": min(degs),
        "max_deg": max(degs),
        "deg_dist": dict(sorted(Counter(degs).items())),
        "n_sep3": n_sep3,
        "n_sep4": n_sep4,
        "is_4conn": (min(degs) >= 4 and n_sep3 == 0),
        "is_eulerian_bipartite_dual": all(d % 2 == 0 for d in degs),
    }


def has_cw_le(rot: list[tuple[int, int, int]] | list[list[int]], limit: int = 10, all_starts: bool = False) -> bool:
    """Fast early-exit greedy cutwidth check (returns True iff some seed achieves max_cut <= limit)."""
    n = len(rot)
    starts = range(n) if all_starts else sorted({0, n // 4, n // 3, n // 2, (2 * n) // 3, (3 * n) // 4})
    for s in starts:
        in_S = [False] * n
        in_deg = [0] * n
        in_S[s] = True
        for nb in rot[s]:
            in_deg[nb] += 1
        cur_cut = 3
        max_cut = 3
        for _ in range(1, n):
            best_u = -1
            best_d = -1
            best_sec = -1
            for u in range(n):
                if in_S[u] or in_deg[u] == 0:
                    continue
                d = in_deg[u]
                if d > best_d:
                    best_d = d
                    best_u = u
                    best_sec = sum(in_deg[w] for w in rot[u] if not in_S[w])
                elif d == best_d:
                    sec = sum(in_deg[w] for w in rot[u] if not in_S[w])
                    if sec > best_sec:
                        best_sec = sec
                        best_u = u
            if best_u == -1:
                for u in range(n):
                    if not in_S[u]:
                        best_u = u
                        break
            in_S[best_u] = True
            cur_cut += 3 - 2 * in_deg[best_u]
            if cur_cut > max_cut:
                max_cut = cur_cut
                if max_cut > limit:
                    break
            for nb in rot[best_u]:
                if not in_S[nb]:
                    in_deg[nb] += 1
        if max_cut <= limit:
            return True
    return False


def run_probe_7b_safe(batch: list[tuple[str, list[tuple[int, int, int]] | list[list[int]]]]) -> dict[str, tuple[list[int], list[int], int]]:
    """
    Call `./probe_7b_fast_transfer_dp -v` with V <= 70 guard and recompute Bernstein b_k(G)
    in 100% exact arbitrary-precision Python BigInt! Returns {name: (R, b_bigint, cw)}.
    """
    if not batch:
        return {}
    lines = []
    for name, rot in batch:
        assert len(rot) <= 70, f"Safety guard: {name} has V={len(rot)} > 70!"
        lines.append(f"{name} {len(rot)} " + " ".join(f"{a} {b} {c}" for a, b, c in rot))
    proc = subprocess.run(
        [str(BIN_7B), "-v"],
        input="\n".join(lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    out: dict[str, tuple[list[int], list[int], int]] = {}
    cur_name: str | None = None
    cur_cw = -1
    for line in proc.stdout.splitlines():
        if "SKIPPED" in line:
            raise RuntimeError(f"probe_7b skipped: {line}")
        if not line.startswith("  "):
            parts = line.split()
            cur_name = parts[0]
            cw_tok = next(tok for tok in parts if tok.startswith("cw="))
            cur_cw = int(cw_tok.split("=")[1])
        elif line.startswith("  R=["):
            assert cur_name is not None
            R = [int(x) for x in line.split("R=[")[1].split("]")[0].split(",")]
            out[cur_name] = (R, bernstein_quarter_bigint(R), cur_cw)
    return out


def analyze_poly_metrics(R: list[int], b: list[int]) -> dict[str, float]:
    """Compute all adversarial metrics from R and exact BigInt b."""
    d = len(R) - 1
    min_b = min(b)
    if d == 0:
        return {
            "d": 0, "min_b": float(min_b), "min_raw_ratio": 999.0,
            "min_c": 2.0, "min_c_int": 999.0, "min_c_ratio": 999.0,
            "min_c_valley": 999.0, "min_b_over_max": 1.0,
            "min_arg_ratio": 999.0, "max_re_u": -999.0, "min_pos_root": 999.0,
        }
    max_b = max(b)
    min_raw_ratio = min(b[k] / b[k - 1] for k in range(1, d + 1)) if min_b > 0 else float(min_b)
    c = [b[k] / (comb(d, k) * (1 << (2 * k))) for k in range(d + 1)]
    min_c = min(c)
    min_c_int = min(c[1:d]) if d >= 2 else float(c[0])
    min_c_ratio = min(c[k] / c[k - 1] for k in range(1, d + 1)) if min_b > 0 else float(min_b)
    min_c_valley = (
        min(c[k] / min(c[k - 1], c[k + 1]) for k in range(1, d))
        if (d >= 2 and min_b > 0) else (float(min_b) if min_b <= 0 else 999.0)
    )
    min_b_over_max = (min(b[1:d]) / max_b) if (d >= 2 and max_b > 0) else (b[1] / max_b if max_b > 0 else 0.0)

    rts_u = np.roots(b[::-1])
    min_arg_ratio = min(abs(float(np.angle(z))) for z in rts_u) / (math.pi / d)
    max_re_u = max(float(z.real) for z in rts_u)

    rts_t = np.roots(R[::-1])
    pos_t = [float(z.real) for z in rts_t if abs(z.imag) < 1e-7 and z.real > 0]
    min_pos_root = min(pos_t) if pos_t else 999.0

    return {
        "d": d,
        "min_b": float(min_b),
        "min_raw_ratio": float(min_raw_ratio),
        "min_c": float(min_c),
        "min_c_int": float(min_c_int),
        "min_c_ratio": float(min_c_ratio),
        "min_c_valley": float(min_c_valley),
        "min_b_over_max": float(min_b_over_max),
        "min_arg_ratio": float(min_arg_ratio),
        "max_re_u": float(max_re_u),
        "min_pos_root": float(min_pos_root),
    }


# ==================================================================================================
# 2. PACHNER FLIPS & 4-CONNECTED VERTEX/EDGE SPLITS
# ==================================================================================================

def faces_canonical_key(fs: list[tuple[int, int, int]]) -> tuple[tuple[int, int, int], ...]:
    return tuple(sorted(tuple(sorted(f)) for f in fs))


def make_random_triangulation(vt: int, rng: random.Random, require_4conn: bool = False) -> list[tuple[int, int, int]]:
    if require_4conn:
        fs = list(OCT_FACES)
        for nv in range(6, vt):
            cands = edge_splits_4conn(fs, nv)
            fs = rng.choice(cands)
        for _ in range(vt * 25):
            flips = legal_flips(fs, vt, require_4conn=True)
            if flips:
                fs = rng.choice(flips)
        return fs
    fs = list(TET_FACES)
    for nv in range(4, vt):
        a, b, c = fs.pop(rng.randrange(len(fs)))
        fs.extend([(nv, a, b), (nv, b, c), (nv, c, a)])
    for _ in range(vt * 25):
        nfs = random_flip_fast(fs, vt, rng, require_4conn=False)
        if nfs is not None:
            fs = nfs
    return fs


def random_flip_fast(fs: list[tuple[int, int, int]], vt: int, rng: random.Random,
                     require_4conn: bool = True) -> list[tuple[int, int, int]] | None:
    ef: dict[tuple[int, int], list[int]] = {}
    adj = [0] * vt
    deg = [0] * vt
    for fi, (a, b, c) in enumerate(fs):
        for u, v in ((a, b), (b, c), (c, a)):
            if not (adj[u] & (1 << v)):
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
                deg[u] += 1
                deg[v] += 1
            ef.setdefault((min(u, v), max(u, v)), []).append(fi)
    edges = list(ef.keys())
    rng.shuffle(edges)
    for u, v in edges[:18]:
        if require_4conn and (deg[u] <= 4 or deg[v] <= 4):
            continue
        f1, f2 = ef[(u, v)]
        x = next(w for w in fs[f1] if w not in (u, v))
        y = next(w for w in fs[f2] if w not in (u, v))
        if x == y or (adj[x] & (1 << y)):
            continue
        if require_4conn and (adj[x] & adj[y]) != ((1 << u) | (1 << v)):
            continue
        nfs = list(fs)
        t1 = fs[f1]
        if (u, v) in ((t1[0], t1[1]), (t1[1], t1[2]), (t1[2], t1[0])):
            nfs[f1], nfs[f2] = (u, y, x), (v, x, y)
        else:
            nfs[f1], nfs[f2] = (u, x, y), (v, y, x)
        return nfs
    return None


def legal_flips(fs: list[tuple[int, int, int]], vt: int, require_4conn: bool = True) -> list[list[tuple[int, int, int]]]:
    ef: dict[tuple[int, int], list[int]] = {}
    adj = [0] * vt
    deg = [0] * vt
    for fi, (a, b, c) in enumerate(fs):
        for u, v in ((a, b), (b, c), (c, a)):
            if not (adj[u] & (1 << v)):
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
                deg[u] += 1
                deg[v] += 1
            ef.setdefault((min(u, v), max(u, v)), []).append(fi)
    out = []
    for (u, v), (f1, f2) in ef.items():
        if require_4conn and (deg[u] <= 4 or deg[v] <= 4):
            continue
        x = next(w for w in fs[f1] if w not in (u, v))
        y = next(w for w in fs[f2] if w not in (u, v))
        if x == y or (adj[x] & (1 << y)):
            continue
        if require_4conn and (adj[x] & adj[y]) != ((1 << u) | (1 << v)):
            continue
        nfs = list(fs)
        t1 = fs[f1]
        if (u, v) in ((t1[0], t1[1]), (t1[1], t1[2]), (t1[2], t1[0])):
            nfs[f1], nfs[f2] = (u, y, x), (v, x, y)
        else:
            nfs[f1], nfs[f2] = (u, x, y), (v, y, x)
        out.append(nfs)
    return out


def edge_splits_4conn(fs: list[tuple[int, int, int]], nv: int) -> list[list[tuple[int, int, int]]]:
    ef: dict[tuple[int, int], list[int]] = {}
    adj = [0] * nv
    for fi, (a, b, c) in enumerate(fs):
        for u, v in ((a, b), (b, c), (c, a)):
            adj[u] |= (1 << v)
            adj[v] |= (1 << u)
            ef.setdefault((min(u, v), max(u, v)), []).append(fi)
    out = []
    for (u, v), (f1, f2) in ef.items():
        t1, t2 = fs[f1], fs[f2]
        if (u, v) not in ((t1[0], t1[1]), (t1[1], t1[2]), (t1[2], t1[0])):
            u, v = v, u
        x = next(w for w in t1 if w not in (u, v))
        y = next(w for w in t2 if w not in (u, v))
        if adj[x] & (1 << y):
            continue
        nfs = list(fs)
        nfs[f1] = (u, nv, x)
        nfs[f2] = (v, x, nv)
        nfs.append((v, nv, y))
        nfs.append((u, y, nv))
        out.append(nfs)
    return out


def vertex_splits_4conn(fs: list[tuple[int, int, int]], nv: int) -> list[list[tuple[int, int, int]]]:
    cands = edge_splits_4conn(fs, nv)
    cyc_next = [dict() for _ in range(nv)]
    for a, b, c in fs:
        cyc_next[a][b] = c
        cyc_next[b][c] = a
        cyc_next[c][a] = b
    for w in range(nv):
        if len(cyc_next[w]) < 6:
            continue
        s0 = next(iter(cyc_next[w]))
        ring = [s0]
        cur = cyc_next[w][s0]
        while cur != s0:
            ring.append(cur)
            cur = cyc_next[w][cur]
        d = len(ring)
        for i in range(d):
            for step in range(2, d - 1):
                if d - step < 2:
                    continue
                j = (i + step) % d
                if j <= i and step == d - step:
                    continue
                a, b = ring[i], ring[j]
                nfs = [f for f in fs if w not in f]
                for off in range(step):
                    nfs.append((w, ring[(i + off) % d], ring[(i + off + 1) % d]))
                nfs.append((w, b, nv))
                nfs.append((w, nv, a))
                for off in range(d - step):
                    nfs.append((nv, ring[(j + off) % d], ring[(j + off + 1) % d]))
                cands.append(nfs)
    return cands


# ==================================================================================================
# 3. FAMILY 2 — STRUCTURED EXTREMAL TRIANGULATION DUALS
# ==================================================================================================

def build_kleetope_from_poly_faces(poly_faces: list[tuple[int, ...]] | list[list[int]], n_v: int) -> tuple[int, list[tuple[int, int, int]]]:
    tri: list[tuple[int, int, int]] = []
    nxt = n_v
    for f in poly_faces:
        if len(f) == 3:
            tri.append((f[0], f[1], f[2]))
        else:
            h = nxt
            nxt += 1
            k = len(f)
            for i in range(k):
                tri.append((h, f[i], f[(i + 1) % k]))
    return nxt, tri


def kleetope_all_tris(faces: list[tuple[int, int, int]], n_v: int) -> tuple[int, list[tuple[int, int, int]]]:
    out = []
    nxt = n_v
    for a, b, c in faces:
        out.extend([(nxt, a, b), (nxt, b, c), (nxt, c, a)])
        nxt += 1
    return nxt, out


def build_gen_watermelon(p: int, m: int, variant: str = "parallel") -> tuple[int, list[tuple[int, int, int]]]:
    """
    Generalized Watermelons W_{m, p}:
      - 'parallel': p equatorial hubs (deg ~2m), p deg-4 meridian chains of length m.
      - 'zigzag':   2 poles N, S + p meridian zigzag ribs of length m.
      - 'alt5':     p equatorial hubs + p double-ladder 5-connected bands of length m (min_deg >= 5!).
      - 'twisted':  2p staggered North/South hubs joined by an antiprism-twisted equatorial band!
    """
    if variant == "parallel":
        b = lambda s, i: p + (s % p) * m + i
        fs: list[tuple[int, int, int]] = []
        if p == 3:
            fs.append((b(0, 0), b(1, 0), b(2, 0)))
            n_off = 0
        else:
            N = p + p * m
            for s in range(p):
                fs.append((N, b(s, 0), b((s + 1) % p, 0)))
            n_off = 1
        for s in range(p):
            h = (s + 1) % p
            fs.append((h, b(h, 0), b(s, 0)))
            for i in range(m - 1):
                u, v = b(s, i), b(s, i + 1)
                fs.extend([(s, v, u), (h, u, v)])
            fs.append((h, b(s, m - 1), b(h, m - 1)))
        if p == 3:
            fs.append((b(0, m - 1), b(2, m - 1), b(1, m - 1)))
            return p + p * m, fs
        S = p + p * m + n_off
        for s in range(p):
            fs.append((S, b((s + 1) % p, m - 1), b(s, m - 1)))
        return p + p * m + n_off + 1, fs

    if variant == "zigzag":
        N, S = 0, 1
        g = lambda s, i: 2 + (s % p) * m + i
        fs = []
        for s in range(p):
            ns = (s + 1) % p
            fs.append((N, g(s, 0), g(ns, 0)))
            for i in range(m - 1):
                if (i + s) % 2 == 0:
                    fs.append((g(s, i), g(s, i + 1), g(ns, i)))
                    fs.append((g(ns, i), g(s, i + 1), g(ns, i + 1)))
                else:
                    fs.append((g(s, i), g(s, i + 1), g(ns, i + 1)))
                    fs.append((g(s, i), g(ns, i + 1), g(ns, i)))
            fs.append((S, g(ns, m - 1), g(s, m - 1)))
        return 2 + p * m, fs

    if variant == "alt5":
        # p equatorial hubs 0..p-1, each strip s has 2 columns L(s,i), R(s,i) of length m
        L = lambda s, i: p + 2 * (s % p) * m + i
        R = lambda s, i: p + (2 * (s % p) + 1) * m + i
        N = p + 2 * p * m
        S = N + 1
        fs = []
        for s in range(p):
            h = (s + 1) % p
            # Top cap around N: ring L(0,0), R(0,0), L(1,0), R(1,0), ...
            fs.append((N, L(s, 0), R(s, 0)))
            fs.append((N, R(s, 0), L(h, 0)))
            fs.append((h, L(h, 0), R(s, 0)))
            for i in range(m - 1):
                fs.append((s, L(s, i + 1), L(s, i)))
                fs.append((L(s, i), L(s, i + 1), R(s, i)))
                fs.append((R(s, i), L(s, i + 1), R(s, i + 1)))
                fs.append((h, R(s, i), R(s, i + 1)))
            fs.append((h, R(s, m - 1), L(h, m - 1)))
            fs.append((S, R(s, m - 1), L(s, m - 1)))
            fs.append((S, L(h, m - 1), R(s, m - 1)))
        return S + 1, fs

    if variant == "twisted":
        # Helical / antiprism-twisted m-layer cylinder capped at poles N=0, S=1
        v = lambda i, s: 2 + i * p + (s % p)
        fs = [(0, v(0, s), v(0, s + 1)) for s in range(p)]
        for i in range(m - 1):
            for s in range(p):
                fs.append((v(i, s + 1), v(i, s), v(i + 1, s)))
                fs.append((v(i, s + 1), v(i + 1, s), v(i + 1, s + 1)))
        for s in range(p):
            fs.append((1, v(m - 1, s + 1), v(m - 1, s)))
        return 2 + m * p, fs

    raise ValueError(f"Unknown variant {variant}")


def build_tube4_family(m: int, top_mode: str = "apex", bot_mode: str = "diag") -> tuple[int, list[tuple[int, int, int]]]:
    """
    4-ring hexagonal antiprism tube family (cw=6 for all m):
      - 'apex'/'diag': V_T = 4m + 1, V = 8m - 2, deg_dist = {4: 3, 5: 6, 6: 4m-8}, #Tait = 3 * 2^m.
      - 'diag'/'diag': V_T = 4m,     V = 8m - 4, deg_dist = {4: 4, 5: 4, 6: 4m-8}.
    """
    v = lambda i, s: i * 4 + (s % 4)
    fs: list[tuple[int, int, int]] = []
    for i in range(m - 1):
        for s in range(4):
            fs.append((v(i, s + 1), v(i, s), v(i + 1, s)))
            fs.append((v(i, s + 1), v(i + 1, s), v(i + 1, s + 1)))
    nxt = m * 4
    if top_mode == "apex":
        N = nxt
        nxt += 1
        for s in range(4):
            fs.append((N, v(0, s), v(0, s + 1)))
    else:
        fs.extend([(v(0, 0), v(0, 1), v(0, 2)), (v(0, 0), v(0, 2), v(0, 3))])
    if bot_mode == "apex":
        S = nxt
        nxt += 1
        for s in range(4):
            fs.append((S, v(m - 1, s + 1), v(m - 1, s)))
    else:
        fs.extend([(v(m - 1, 0), v(m - 1, 2), v(m - 1, 1)), (v(m - 1, 0), v(m - 1, 3), v(m - 1, 2))])
    return nxt, fs


def build_g28_faces() -> tuple[int, list[tuple[int, int, int]]]:
    base_faces = [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]
    e2f = {(u, v): fi for fi, (a, b, c) in enumerate(base_faces) for u, v in ((a, b), (b, c), (c, a))}
    t6_tris = [
        (6, 7, 8), (6, 9, 7), (7, 10, 8), (8, 11, 6),
        (0, 11, 6), (0, 6, 9), (2, 9, 7), (2, 7, 10), (4, 10, 8), (4, 8, 11),
        (0, 1, 9), (1, 2, 9), (2, 3, 10), (3, 4, 10), (4, 5, 11), (5, 0, 11),
    ]
    raw = []
    for fi, (A, B, C) in enumerate(base_faces):
        base = 4 + 6 * fi
        def opp_w(u: int, v: int) -> int:
            fj = e2f[(v, u)]
            Aj, Bj, Cj = base_faces[fj]
            bj = 4 + 6 * fj
            return bj + (3 if (Aj, Bj) == (v, u) else 4 if (Bj, Cj) == (v, u) else 5)
        verts = [A, opp_w(A, B), B, opp_w(B, C), C, opp_w(C, A)] + list(range(base, base + 6))
        for x, y, z in t6_tris:
            raw.append((verts[x], verts[y], verts[z]))
    seen = set()
    uniq = []
    for t in raw:
        fs = frozenset(t)
        if fs not in seen:
            seen.add(fs)
            uniq.append(t)
    return 28, uniq


def run_family2_structured_sweep(rng: random.Random) -> tuple[list[dict], list[tuple[str, int, list[tuple[int, int, int]], list[tuple[int, int, int]]]]]:
    print("\n" + "=" * 100)
    print("FAMILY 2: STRUCTURED EXTREMAL TRIANGULATION DUALS (V <= 70)")
    print("=" * 100)
    gauntlet = {w.name: w for w in build_gauntlet()}
    extras = {w.name: w for w in make_extra_planar_cubics()}

    candidates: list[tuple[str, str, int | None, list[tuple[int, int, int]] | None, list[tuple[int, int, int]] | list[list[int]]]] = []

    # 1. Generalized Watermelons W_{m, p}
    for p in range(3, 13):
        for m in range(2, 12):
            vt, fs = build_gen_watermelon(p, m, "parallel")
            if 2 * vt - 4 <= 68:
                candidates.append((f"WM_par_p{p}_m{m}_V{2*vt-4}", "watermelon_par", vt, fs, faces_to_dual_rot(fs, vt)))
    for p in range(3, 11):
        for m in range(2, 9):
            vt, fs = build_gen_watermelon(p, m, "zigzag")
            if 2 * vt - 4 <= 68:
                candidates.append((f"WM_zz_p{p}_m{m}_V{2*vt-4}", "watermelon_zz", vt, fs, faces_to_dual_rot(fs, vt)))
    for p in range(3, 8):
        for m in range(2, 6):
            vt, fs = build_gen_watermelon(p, m, "alt5")
            if 2 * vt - 4 <= 68:
                candidates.append((f"WM_alt5_p{p}_m{m}_V{2*vt-4}", "watermelon_alt5", vt, fs, faces_to_dual_rot(fs, vt)))
    for p in range(4, 12):
        for m in range(2, 7):
            vt, fs = build_gen_watermelon(p, m, "twisted")
            if 2 * vt - 4 <= 68:
                candidates.append((f"WM_tw_p{p}_m{m}_V{2*vt-4}", "watermelon_tw_antiprism", vt, fs, faces_to_dual_rot(fs, vt)))

    # 2. Apollonian / Iterated Kleetopes & Archimedean Kleetopes
    vt_kk4, fs_kk4 = kleetope_all_tris(TET_FACES, 4)
    candidates.append((f"K_K4_V{2*vt_kk4-4}", "apollonian", vt_kk4, fs_kk4, faces_to_dual_rot(fs_kk4, vt_kk4)))
    vt_k2k4, fs_k2k4 = kleetope_all_tris(fs_kk4, vt_kk4)
    candidates.append((f"K2_K4_V{2*vt_k2k4-4}", "apollonian", vt_k2k4, fs_k2k4, faces_to_dual_rot(fs_k2k4, vt_k2k4)))
    vt_koct, fs_koct = kleetope_all_tris(OCT_FACES, 6)
    candidates.append((f"K_Oct_V{2*vt_koct-4}", "apollonian", vt_koct, fs_koct, faces_to_dual_rot(fs_koct, vt_koct)))
    vt_kico, fs_kico = kleetope_all_tris(ICO_FACES, 12)
    candidates.append((f"K_Ico_V{2*vt_kico-4}", "apollonian", vt_kico, fs_kico, faces_to_dual_rot(fs_kico, vt_kico)))

    # Flipped Kleetopes (break deg-3 invariance via Pachner flips)
    for base_nm, base_vt, base_fs in [("K_Oct_flip", vt_koct, fs_koct), ("K2_K4_flip", vt_k2k4, fs_k2k4), ("K_Ico_flip", vt_kico, fs_kico)]:
        cur = list(base_fs)
        for _ in range(12):
            nfs = random_flip_fast(cur, base_vt, rng, require_4conn=False)
            if nfs is not None:
                cur = nfs
        candidates.append((f"{base_nm}_V{2*base_vt-4}", "flipped_kleetope", base_vt, cur, faces_to_dual_rot(cur, base_vt)))

    cube_sq = [(0, 1, 3, 2), (4, 6, 7, 5), (0, 4, 5, 1), (2, 3, 7, 6), (0, 2, 6, 4), (1, 5, 7, 3)]
    vt_kc, fs_kc = build_kleetope_from_poly_faces(cube_sq, 8)
    candidates.append((f"K_Cube_V{2*vt_kc-4}", "kleetope_4conn", vt_kc, fs_kc, faces_to_dual_rot(fs_kc, vt_kc)))

    # K(TruncTet) = C28(Td)*
    tt_w = extras["TruncTet"]
    vt_ktt, fs_ktt = build_kleetope_from_poly_faces(tt_w.faces, tt_w.n)
    w_ktt = dual_cubic_from_oriented_triangulation(f"K_TruncTet_C28_V{2*vt_ktt-4}", "kleetope_4conn", vt_ktt, fs_ktt, compute_tait=False)
    candidates.append((w_ktt.name, "kleetope_4conn", vt_ktt, w_ktt.dual_tri_faces, w_ktt.rot))

    # K(Cuboctahedron)
    cube_e = [(0, 1), (1, 3), (3, 2), (2, 0), (4, 5), (5, 7), (7, 6), (6, 4), (0, 4), (1, 5), (3, 7), (2, 6)]
    eidx = {tuple(sorted(e)): i for i, e in enumerate(cube_e)}
    cube_v_cyc = [
        [(0, 1), (0, 2), (0, 4)], [(1, 5), (1, 3), (1, 0)], [(2, 0), (2, 3), (2, 6)], [(3, 1), (3, 7), (3, 2)],
        [(4, 0), (4, 6), (4, 5)], [(5, 4), (5, 7), (5, 1)], [(6, 2), (6, 7), (6, 4)], [(7, 5), (7, 6), (7, 3)],
    ]
    co_faces = [[eidx[tuple(sorted(e))] for e in vc] for vc in cube_v_cyc]
    for sq in cube_sq:
        co_faces.append([eidx[tuple(sorted((sq[i], sq[(i + 1) % 4])))] for i in range(4)])
    vt_co, fs_co = build_kleetope_from_poly_faces(co_faces, 12)
    w_co = dual_cubic_from_oriented_triangulation(f"K_Cubocta_V{2*vt_co-4}", "kleetope_4conn", vt_co, fs_co, compute_tait=False)
    candidates.append((w_co.name, "kleetope_4conn", vt_co, w_co.dual_tri_faces, w_co.rot))

    # K(Rhombic Dodecahedron)
    edge_faces = {}
    for fi, sq in enumerate(cube_sq):
        for k in range(4):
            edge_faces[(sq[k], sq[(k + 1) % 4])] = 8 + fi
    rd_quads = [(u, edge_faces[(u, v)], v, edge_faces[(v, u)])
                for u in range(8) for v in range(u + 1, 8)
                if (u, v) in edge_faces and (v, u) in edge_faces]
    vt_krd, fs_krd = build_kleetope_from_poly_faces(rd_quads, 14)
    w_krd = dual_cubic_from_oriented_triangulation(f"K_RhombDod_V{2*vt_krd-4}", "kleetope_4conn", vt_krd, fs_krd, compute_tait=False)
    candidates.append((w_krd.name, "kleetope_4conn", vt_krd, w_krd.dual_tri_faces, w_krd.rot))

    # 3. High-Hub I6C Spheres (T30_Dual, G28_Dual, AntiprismCaps n=5..16 already in tw m=2)
    candidates.append(("T30_Dual_V56", "i6c_sphere", 30, gauntlet["T30_Dual"].dual_tri_faces, gauntlet["T30_Dual"].rot))
    vt_g28, fs_g28 = build_g28_faces()
    w_g28 = dual_cubic_from_oriented_triangulation("G28_Dual_V52", "i6c_sphere", vt_g28, fs_g28, compute_tait=False)
    candidates.append(("G28_Dual_V52", "i6c_sphere", vt_g28, w_g28.dual_tri_faces, w_g28.rot))
    candidates.append(("V19_Dual_V34", "i6c_sphere", 19, gauntlet["V19_Dual"].dual_tri_faces, gauntlet["V19_Dual"].rot))
    candidates.append(("Dodecahedron_V20", "i6c_sphere", 12, ICO_FACES, gauntlet["Dodecahedron"].rot))

    # 3b. 4-Ring Closed Hexagonal Tubes (Tube4_apex_diag & Tube4_diag_diag, cw=6)
    for m in range(3, 10):
        vt_t, fs_t = build_tube4_family(m, "apex", "diag")
        if 2 * vt_t - 4 <= 70:
            candidates.append((f"Tube4_apdiag_m{m}_V{2*vt_t-4}", "tube4_apex_diag", vt_t, fs_t, faces_to_dual_rot(fs_t, vt_t)))
    for m in range(4, 10):
        vt_t, fs_t = build_tube4_family(m, "diag", "diag")
        if 2 * vt_t - 4 <= 70:
            candidates.append((f"Tube4_diag_m{m}_V{2*vt_t-4}", "tube4_diag_diag", vt_t, fs_t, faces_to_dual_rot(fs_t, vt_t)))

    # 4. Bipartite Eulerian Triangulation Duals (all even degrees >= 4, 8 | #Tait)
    for idx in range(36):
        fs_e = list(OCT_FACES)
        nv_e = 6
        for _ in range(1 + (idx % 10)):
            fs_e, nv_e = batagelj_eulerian_step(fs_e, nv_e, rng)
        if 2 * nv_e - 4 <= 64:
            w_e = dual_cubic_from_oriented_triangulation(f"Eul_Bat{idx}_V{2*nv_e-4}", "eulerian_bipartite", nv_e, fs_e, compute_tait=False)
            assert is_bipartite_cubic(w_e)
            candidates.append((w_e.name, "eulerian_bipartite", nv_e, w_e.dual_tri_faces, w_e.rot))

    # Filter cw <= 10 (exhaustive starts for Family 2) and batch-evaluate
    eval_batch = []
    meta = {}
    skipped = []
    for nm, fam, vt, fs, rot in candidates:
        if len(rot) > 70:
            skipped.append((nm, len(rot), "V>70"))
            continue
        if not has_cw_le(rot, 10, all_starts=True):
            skipped.append((nm, len(rot), "cw>10"))
            continue
        eval_batch.append((nm, rot))
        meta[nm] = (fam, vt, fs, rot)

    print(f"  Evaluating {len(eval_batch)} structured duals (skipped {len(skipped)} high-cw/large, e.g. G54 V=104 > 70)...")
    t0 = time.time()
    res = run_probe_7b_safe(eval_batch)
    dt = time.time() - t0
    print(f"  Solved {len(res)} structured duals in {dt:.2f}s.")

    records = []
    for nm, rot in eval_batch:
        R, b, cw = res[nm]
        m = analyze_poly_metrics(R, b)
        fam, vt, fs, _ = meta[nm]
        conn = check_triangulation_connectivity(fs, vt) if fs is not None else {}
        records.append({
            "name": nm,
            "family": fam,
            "V_T": vt,
            "V": len(rot),
            "cw": cw,
            "R": R,
            "b": b,
            "metrics": m,
            "conn": conn,
            "faces": fs,
            "rot": [list(r) for r in rot],
        })

    # Verify exact Apollonian / K(K4), K(Oct), K(Ico) invariance predictions
    by_nm = {r["name"]: r for r in records}
    assert by_nm["K_K4_V12"]["R"] == [2]
    assert by_nm["K2_K4_V36"]["R"] == [2]
    assert by_nm["K_Oct_V24"]["R"] == [2, 24]
    assert by_nm["K_Ico_V60"]["R"] == by_nm["Dodecahedron_V20"]["R"]
    print("  [VERIFIED] Apollonian deg-3 invariance: K(K4), K^2(K4) == [2]; K(Oct) == R_Cube; K(Ico) == R_Dod!")

    # Summarize extremes across Family 2
    d2_recs = [r for r in records if r["metrics"]["d"] >= 2]
    top_root = sorted(d2_recs, key=lambda r: r["metrics"]["min_pos_root"])[:5]
    top_raw = sorted(d2_recs, key=lambda r: r["metrics"]["min_raw_ratio"])[:5]
    top_arg = sorted(d2_recs, key=lambda r: r["metrics"]["min_arg_ratio"])[:5]
    top_cint = sorted(d2_recs, key=lambda r: r["metrics"]["min_c_int"])[:5]

    print("  Top 5 Family 2 by smallest positive root t_min^+:")
    for r in top_root:
        print(f"    {r['name']:24s} ({r['family']:18s}) d={r['metrics']['d']:2d} t_min+={r['metrics']['min_pos_root']:.6f} min_b={int(r['metrics']['min_b'])}")
    print("  Top 5 Family 2 by min_{k>=1} (b_k/b_{k-1}):")
    for r in top_raw:
        print(f"    {r['name']:24s} ({r['family']:18s}) d={r['metrics']['d']:2d} min_raw={r['metrics']['min_raw_ratio']:.5f} min_c_int={r['metrics']['min_c_int']:.3f}")
    print("  Top 5 Family 2 by Obrechkoff spectral angle |arg(u)|/(pi/d):")
    for r in top_arg:
        print(f"    {r['name']:24s} ({r['family']:18s}) d={r['metrics']['d']:2d} arg/(pi/d)={r['metrics']['min_arg_ratio']:.4f} max_Re_u={r['metrics']['max_re_u']:+.5f}")
    print("  Top 5 Family 2 by interior normalized c_k:")
    for r in top_cint:
        print(f"    {r['name']:24s} ({r['family']:18s}) d={r['metrics']['d']:2d} min_c_int={r['metrics']['min_c_int']:.4f} c_val={r['metrics']['min_c_valley']:.4f}")

    # Return seed triangulations from interesting Family 2 witnesses for SA seeding
    seeds = []
    for r in (top_arg[:3] + top_root[:2]):
        if r["faces"] is not None and r["V_T"] <= 30:
            seeds.append((r["name"], r["V_T"], r["faces"], r["rot"]))
    return records, seeds


# ==================================================================================================
# 4. FAMILY 1 — MULTI-SCALE PACHNER FLIP SIMULATED ANNEALING & PROGRESSIVE BEAM GROWTH
# ==================================================================================================

def objective_score(R: list[int], b: list[int], mode: str) -> float:
    m = analyze_poly_metrics(R, b)
    d = m["d"]
    if m["min_b"] <= 0:
        return -1e6 + m["min_b"]
    if mode == "root":
        if m["min_pos_root"] < 100.0:
            return m["min_pos_root"]
        if d == 0:
            return 20.0
        # Smooth guidance when no positive real root exists yet: min value of R(t)/R(0) on [0.15, 2.5]
        vals = [sum(R[g] * ((0.15 + 0.1 * j) ** g) for g in range(d + 1)) / R[0] for j in range(24)]
        return 2.0 + max(0.0, min(vals)) * 0.01
    if d <= 1:
        return 999.0
    if mode == "raw_ratio":
        return m["min_raw_ratio"]
    if mode == "c_interior":
        # Combines interior normalized amplitude min_{1..d-1} c_k and valley ratio
        return m["min_c_int"] + 0.5 * m["min_c_valley"]
    if mode == "arg_u":
        return m["min_arg_ratio"]
    raise ValueError(mode)


def run_progressive_4conn_growth(mode: str, start_seeds: list[tuple[int, list[tuple[int, int, int]]]],
                                target_max_vt: int, beam_w: int, flip_rounds: int,
                                rng: random.Random, cw_limit: int = 10) -> dict:
    """Progressive vertex/edge-split + full-neighborhood 4-connected beam search from V_T <= 19 up to target_max_vt."""
    best_rec = None
    best_score = 1e18
    by_vt_best = {}

    # Initialize beam at smallest seed vt
    min_vt = min(vt for vt, _ in start_seeds)
    init_batch = []
    init_fs = []
    for i, (vt, fs) in enumerate(start_seeds):
        if vt == min_vt:
            rot = faces_to_dual_rot(fs, vt)
            if has_cw_le(rot, cw_limit):
                init_batch.append((f"init{i}", rot))
                init_fs.append(fs)
    res0 = run_probe_7b_safe(init_batch)
    beam = []
    for i, fs in enumerate(init_fs):
        R, b, cw = res0[f"init{i}"]
        sc = objective_score(R, b, mode)
        beam.append((sc, fs, R, b, cw))
    beam.sort(key=lambda x: x[0])
    beam = beam[:beam_w]

    for vt in range(min_vt, target_max_vt + 1):
        seen = {faces_canonical_key(x[1]) for x in beam}
        if vt > min_vt:
            # Expand top-4 beam via 4-conn edge & deg>=6 vertex splits
            sp_cands = []
            for _, fs, _, _, _ in beam[:4]:
                for nfs in vertex_splits_4conn(fs, vt - 1):
                    k = faces_canonical_key(nfs)
                    if k in seen:
                        continue
                    seen.add(k)
                    rot = faces_to_dual_rot(nfs, vt)
                    if has_cw_le(rot, cw_limit):
                        sp_cands.append((nfs, rot))
            if len(sp_cands) > 200:
                rng.shuffle(sp_cands)
                sp_cands = sp_cands[:200]
            # Always preserve injected start_seeds matching this vt AFTER truncation
            for svt, sfs in start_seeds:
                if svt == vt:
                    k = faces_canonical_key(sfs)
                    if k not in seen:
                        seen.add(k)
                        rot = faces_to_dual_rot(sfs, vt)
                        if has_cw_le(rot, cw_limit):
                            sp_cands.append((sfs, rot))
            next_beam = []
            for ch in range(0, len(sp_cands), 180):
                sub = sp_cands[ch:ch + 180]
                res = run_probe_7b_safe([(f"sp{i}", rot) for i, (_, rot) in enumerate(sub)])
                for i, (nfs, _) in enumerate(sub):
                    R, b, cw = res[f"sp{i}"]
                    next_beam.append((objective_score(R, b, mode), nfs, R, b, cw))
            next_beam.sort(key=lambda x: x[0])
            beam = next_beam[:beam_w]

        # Full-neighborhood beam + random 2-flip kick escape rounds
        for rd in range(flip_rounds):
            cands = []
            for _, fs, _, _, _ in beam:
                flips = legal_flips(fs, vt, require_4conn=True)
                if len(flips) > 30:
                    rng.shuffle(flips)
                    flips = flips[:30]
                for nfs in flips:
                    k = faces_canonical_key(nfs)
                    if k in seen:
                        continue
                    seen.add(k)
                    rot = faces_to_dual_rot(nfs, vt)
                    if has_cw_le(rot, cw_limit):
                        cands.append((nfs, rot))
            # Occasional 2-flip perturbation from top-2 beam to escape local basins
            if rd >= 2:
                for _, fs, _, _, _ in beam[:2]:
                    for _ in range(10):
                        f1 = random_flip_fast(fs, vt, rng, require_4conn=True)
                        if f1 is not None:
                            f2 = random_flip_fast(f1, vt, rng, require_4conn=True)
                            if f2 is not None:
                                k = faces_canonical_key(f2)
                                if k not in seen:
                                    seen.add(k)
                                    rot = faces_to_dual_rot(f2, vt)
                                    if has_cw_le(rot, cw_limit):
                                        cands.append((f2, rot))
            if not cands:
                break
            if len(cands) > 240:
                rng.shuffle(cands)
                cands = cands[:240]
            cand_pool = list(beam)
            for ch in range(0, len(cands), 180):
                sub = cands[ch:ch + 180]
                res = run_probe_7b_safe([(f"fl{i}", rot) for i, (_, rot) in enumerate(sub)])
                for i, (nfs, _) in enumerate(sub):
                    R, b, cw = res[f"fl{i}"]
                    cand_pool.append((objective_score(R, b, mode), nfs, R, b, cw))
            cand_pool.sort(key=lambda x: x[0])
            beam = cand_pool[:beam_w]

        sc0, fs0, R0, b0, cw0 = beam[0]
        m0 = analyze_poly_metrics(R0, b0)
        by_vt_best[vt] = {"score": sc0, "V": 2 * vt - 4, "cw": cw0, "metrics": m0}
        if sc0 < best_score:
            best_score = sc0
            best_rec = {
                "mode": mode, "strategy": "progressive_4conn_beam",
                "V_T": vt, "V": 2 * vt - 4, "cw": cw0,
                "score": sc0, "R": R0, "b": b0,
                "metrics": m0,
                "conn": check_triangulation_connectivity(fs0, vt),
                "faces": fs0,
                "rot": [list(r) for r in faces_to_dual_rot(fs0, vt)],
            }
    return {"best": best_rec, "by_vt": by_vt_best}


def run_multiscale_sa(mode: str, vt_list: list[int], require_4conn: bool,
                      n_chains: int, n_steps: int, temp_hi: float, temp_lo: float,
                      extra_seeds: dict[int, list[list[tuple[int, int, int]]]],
                      rng: random.Random) -> list[dict]:
    """
    Parallel multi-chain Simulated Annealing across V_T in vt_list.
    Each step proposes up to 2 neighbor flips per chain, evaluates in one batch via probe_7b,
    and applies Metropolis acceptance with geometric cooling + reheating.
    """
    champions = []
    for vt in vt_list:
        chains: list[list[tuple[int, int, int]]] = []
        seeds_here = list(extra_seeds.get(vt, []))
        for fs in seeds_here[:n_chains // 2]:
            chains.append(list(fs))
        while len(chains) < n_chains:
            chains.append(make_random_triangulation(vt, rng, require_4conn=require_4conn))

        batch0 = []
        valid_idx = []
        for i, fs in enumerate(chains):
            rot = faces_to_dual_rot(fs, vt)
            if has_cw_le(rot, 10):
                batch0.append((f"s{i}", rot))
                valid_idx.append(i)
            else:
                # fallback fresh low-cw
                fs2 = make_random_triangulation(vt, rng, require_4conn=require_4conn)
                chains[i] = fs2
                batch0.append((f"s{i}", faces_to_dual_rot(fs2, vt)))
        res0 = run_probe_7b_safe(batch0)
        scores = []
        best_rec = None
        best_sc = 1e18
        for i in range(n_chains):
            R, b, cw = res0[f"s{i}"]
            sc = objective_score(R, b, mode)
            scores.append(sc)
            if sc < best_sc:
                best_sc = sc
                best_rec = (chains[i], R, b, cw)

        for step in range(n_steps):
            # Two-cycle reheated geometric schedule
            cyc_pos = (step % (n_steps // 2)) / max(1, (n_steps // 2) - 1)
            T = temp_hi * ((temp_lo / temp_hi) ** cyc_pos)
            props = []
            p_batch = []
            for i in range(n_chains):
                # Propose 2 candidate flips per chain, pick best evaluated
                for k_try in range(2):
                    nfs = random_flip_fast(chains[i], vt, rng, require_4conn=require_4conn)
                    if nfs is not None:
                        rot = faces_to_dual_rot(nfs, vt)
                        if has_cw_le(rot, 10):
                            props.append((i, k_try, nfs))
                            p_batch.append((f"p{i}_{k_try}", rot))
            if not p_batch:
                continue
            res = run_probe_7b_safe(p_batch)
            by_chain: dict[int, list[tuple[float, list[tuple[int, int, int]], list[int], list[int], int]]] = defaultdict(list)
            for i, k_try, nfs in props:
                R, b, cw = res[f"p{i}_{k_try}"]
                sc = objective_score(R, b, mode)
                by_chain[i].append((sc, nfs, R, b, cw))
            for i, cands_i in by_chain.items():
                cands_i.sort(key=lambda x: x[0])
                sc, nfs, R, b, cw = cands_i[0]
                ds = sc - scores[i]
                if ds <= 0 or rng.random() < math.exp(-ds / max(T, 1e-9)):
                    chains[i] = nfs
                    scores[i] = sc
                    if sc < best_sc:
                        best_sc = sc
                        best_rec = (nfs, R, b, cw)

        # Final 4-round greedy polish on top-3 chains from this VT
        assert best_rec is not None
        polish_pool = [best_rec[0]]
        order_idx = sorted(range(n_chains), key=lambda i: scores[i])
        for idx in order_idx[:2]:
            if faces_canonical_key(chains[idx]) != faces_canonical_key(best_rec[0]):
                polish_pool.append(chains[idx])
        seen_p = {faces_canonical_key(fs) for fs in polish_pool}
        for _ in range(4):
            cands_p = []
            for fs in polish_pool:
                flips = legal_flips(fs, vt, require_4conn=require_4conn)
                if len(flips) > 25:
                    rng.shuffle(flips)
                    flips = flips[:25]
                for nfs in flips:
                    k = faces_canonical_key(nfs)
                    if k not in seen_p:
                        seen_p.add(k)
                        rot = faces_to_dual_rot(nfs, vt)
                        if has_cw_le(rot, 10):
                            cands_p.append((nfs, rot))
            if not cands_p:
                break
            if len(cands_p) > 150:
                rng.shuffle(cands_p)
                cands_p = cands_p[:150]
            res_p = run_probe_7b_safe([(f"pol{j}", rot) for j, (_, rot) in enumerate(cands_p)])
            improved = False
            for j, (nfs, _) in enumerate(cands_p):
                R, b, cw = res_p[f"pol{j}"]
                sc = objective_score(R, b, mode)
                if sc < best_sc:
                    best_sc = sc
                    best_rec = (nfs, R, b, cw)
                    improved = True
            polish_pool = [best_rec[0]]
            if not improved:
                break

        fs_b, R_b, b_b, cw_b = best_rec
        m_b = analyze_poly_metrics(R_b, b_b)
        champions.append({
            "mode": mode,
            "strategy": f"SA_{'4conn' if require_4conn else '3conn'}",
            "V_T": vt,
            "V": 2 * vt - 4,
            "cw": cw_b,
            "score": best_sc,
            "R": R_b,
            "b": b_b,
            "metrics": m_b,
            "conn": check_triangulation_connectivity(fs_b, vt),
            "faces": fs_b,
            "rot": [list(r) for r in faces_to_dual_rot(fs_b, vt)],
        })
    return champions


def run_eulerian_sa(rng: random.Random) -> dict:
    """Dedicated Batagelj-move SA on bipartite planar cubics (Eulerian triangulations, 8 | #Tait)."""
    best_sc = 1e18
    best_rec = None
    for idx in range(12):
        fs = list(OCT_FACES)
        nv = 6
        steps = 4 + (idx % 8)
        for _ in range(steps):
            fs, nv = batagelj_eulerian_step(fs, nv, rng)
        if 2 * nv - 4 > 60:
            continue
        # Local Batagelj + 2-step random restarts
        cands = [(fs, nv)]
        for _ in range(12):
            fs2, nv2 = batagelj_eulerian_step(fs, nv, rng)
            if 2 * nv2 - 4 <= 64:
                cands.append((fs2, nv2))
        batch = []
        valid = []
        for j, (f_c, n_c) in enumerate(cands):
            w = dual_cubic_from_oriented_triangulation(f"e{j}", "eulerian_bipartite", n_c, f_c, compute_tait=False)
            if has_cw_le(w.rot, 10):
                batch.append((f"e{j}", w.rot))
                valid.append((f_c, n_c, w))
        res = run_probe_7b_safe(batch)
        for j, (f_c, n_c, w) in enumerate(valid):
            R, b, cw = res[f"e{j}"]
            m = analyze_poly_metrics(R, b)
            sc = m["min_pos_root"] if m["min_pos_root"] < 100 else (2.0 + m["min_arg_ratio"])
            if sc < best_sc:
                best_sc = sc
                best_rec = {
                    "name": f"Eul_SA_VT{n_c}_V{w.n}",
                    "family": "eulerian_bipartite_sa",
                    "V_T": n_c, "V": w.n, "cw": cw,
                    "R": R, "b": b, "metrics": m,
                    "conn": check_triangulation_connectivity(w.dual_tri_faces, n_c),
                    "faces": w.dual_tri_faces,
                    "rot": [list(r) for r in w.rot],
                }
    assert best_rec is not None
    return best_rec


# ==================================================================================================
# 5. INDEPENDENT ZERO-C++-TRUST CROSS-VERIFICATION
# ==================================================================================================

def cross_verify_champion(label: str, rec: dict) -> dict:
    """
    Recompute Q_G(t) & R_G(t) from scratch using pure-Python BigInt `compute_Q_transfer_dp`,
    recompute Bernstein b_k in exact BigInt, count roots in [0, 1/4] with exact Sturm sequence,
    and isolate t_min^+ in an exact Fraction interval [lo, hi] of width <= 2^{-50}.
    """
    rot = [list(r) for r in rec["rot"]]
    V = len(rot)
    w = build_web(label, "planar_bridgeless", rot, compute_tait=False, dual_tri_faces=rec.get("faces"))
    assert w.genus == 0 and w.is_bridgeless, f"{label}: not planar bridgeless!"

    t0 = time.time()
    _, cw_py = greedy_min_cutwidth_order(w.n, w.rot)
    if cw_py <= 10:
        Q_py, cw_used, ms = compute_Q_transfer_dp(w)
        assert sum(Q_py) == 0, f"{label}: Q_py(1) != 0!"
        R_py = []
        acc = 0
        for c in Q_py[:-1]:
            acc += c
            R_py.append(acc)
        R_py = poly_trim(R_py)
        assert R_py == poly_trim(rec["R"]), f"MISMATCH on {label}: C++ {rec['R']} != Python {R_py}"
        py_checked = True
    else:
        R_py = poly_trim(rec["R"])
        py_checked = False
        ms = -1

    # Also brute-force check if V <= 16
    bf_checked = False
    if V <= 16:
        Q_bf = poly_trim(compute_Q_poly(w))
        R_bf = []
        acc = 0
        for c in Q_bf[:-1]:
            acc += c
            R_bf.append(acc)
        assert poly_trim(R_bf) == R_py
        bf_checked = True

    b_exact = bernstein_quarter_bigint(R_py)
    assert b_exact == rec["b"], f"Bernstein mismatch on {label}"
    d = len(b_exact) - 1
    assert (3 * b_exact[d]) % (1 << (2 * d)) == 0
    tait_exact = (3 * b_exact[d]) >> (2 * d)
    assert tait_exact > 0 and tait_exact == 3 * eval_poly_frac(R_py, Fraction(1, 4))

    chain = build_sturm_chain(R_py)
    roots_in_0_1_4 = sturm_count_closed_interval(chain, Fraction(0), Fraction(1, 4))
    has_pos, lo, hi = exact_min_pos_root_bracket(R_py, tol_bits=50)
    if has_pos:
        assert lo is not None and hi is not None
        if lo == hi:
            assert eval_poly_frac(R_py, lo) == 0
        else:
            v_lo = eval_poly_frac(R_py, lo)
            v_hi = eval_poly_frac(R_py, hi)
            assert (v_lo > 0 and v_hi < 0) or (v_lo < 0 and v_hi > 0)
        root_str = f"[{float(lo):.12f}, {float(hi):.12f}]"
        lo_str, hi_str = f"{lo.numerator}/{lo.denominator}", f"{hi.numerator}/{hi.denominator}"
    else:
        root_str = "NONE"
        lo_str, hi_str = None, None

    dt = time.time() - t0
    min_b = min(b_exact)
    min_raw = min(Fraction(b_exact[k], b_exact[k - 1]) for k in range(1, d + 1)) if d >= 1 else Fraction(0)
    print(
        f"  [VERIFIED] {label:26s} V={V:2d} cw={cw_py:2d} py_DP={py_checked} bf={bf_checked} "
        f"#Tait={tait_exact:<8d} roots[0,1/4]={roots_in_0_1_4} min(b)={min_b} "
        f"min_raw={float(min_raw):.6f} root={root_str} ({dt:.2f}s)"
    )
    return {
        "label": label,
        "V": V,
        "V_T": rec.get("V_T"),
        "cw": cw_py,
        "py_transfer_dp_checked": py_checked,
        "py_brute_force_checked": bf_checked,
        "max_states_py": ms,
        "tait_exact": tait_exact,
        "roots_in_0_to_1_4": roots_in_0_1_4,
        "min_b": min_b,
        "min_b_interior": min(b_exact[1:d]) if d >= 2 else min_b,
        "min_raw_ratio": float(min_raw),
        "min_raw_ratio_frac": f"{min_raw.numerator}/{min_raw.denominator}",
        "exact_root_lo": lo_str,
        "exact_root_hi": hi_str,
        "exact_root_float": float((lo + hi) / 2) if (has_pos and lo is not None and hi is not None) else None,
        "conn": rec.get("conn", {}),
        "R": R_py,
        "b": b_exact,
        "faces": rec.get("faces"),
    }


def main() -> None:
    t_start = time.time()
    rng = random.Random(20261210)

    print("=" * 100)
    print("ROUTE 2 BREAKER (R2) — ADVERSARIAL HUNT AGAINST b_k(G) > 0 AND [0, 1/4] ZERO-FREENESS")
    print("=" * 100)

    # ------------------------------------------------------------------
    # PART A: FAMILY 2 — STRUCTURED EXTREMAL TRIANGULATION DUALS
    # ------------------------------------------------------------------
    fam2_recs, fam2_seeds = run_family2_structured_sweep(rng)
    eul_sa_rec = run_eulerian_sa(rng)
    fam2_recs.append(eul_sa_rec)
    print(f"  [EULERIAN SA] Best bipartite cubic: {eul_sa_rec['name']} d={eul_sa_rec['metrics']['d']} "
          f"min+t={eul_sa_rec['metrics']['min_pos_root']:.6f} arg/(pi/d)={eul_sa_rec['metrics']['min_arg_ratio']:.4f}")

    # ------------------------------------------------------------------
    # PART A2: PURE-PYTHON BIGINT ASYMPTOTIC CHECK ON Tube4_apex_diag (m=10..16, V=78..126)
    # ------------------------------------------------------------------
    print("\n[F2-Asymptotic] Pure-Python BigInt DP check of Tube4_apex_diag(m=10..16, V=78..126, zero C++):")
    tube4_asymp = []
    for m_tube in range(10, 17):
        vt_t, fs_t = build_tube4_family(m_tube, "apex", "diag")
        rot_t = faces_to_dual_rot(fs_t, vt_t)
        w_t = build_web(f"Tube4_m{m_tube}", "planar_bridgeless", [list(r) for r in rot_t], compute_tait=False, dual_tri_faces=fs_t)
        Q_t, cw_t, _ = compute_Q_transfer_dp(w_t)
        R_t = []
        acc_t = 0
        for c_q in Q_t[:-1]:
            acc_t += c_q
            R_t.append(acc_t)
        R_t = poly_trim(R_t)
        b_t = bernstein_quarter_bigint(R_t)
        met_t = analyze_poly_metrics(R_t, b_t)
        has_p, lo_t, hi_t = exact_min_pos_root_bracket(R_t, tol_bits=40)
        assert has_p and lo_t is not None and hi_t is not None and lo_t > Fraction(1, 4)
        tait_t = (3 * b_t[-1]) >> (2 * (len(b_t) - 1))
        tube4_asymp.append({
            "m": m_tube, "V_T": vt_t, "V": 2 * vt_t - 4, "cw": cw_t, "d": len(b_t) - 1,
            "tait": tait_t, "min_b": min(b_t), "min_raw_ratio": met_t["min_raw_ratio"],
            "exact_root_float": float((lo_t + hi_t) / 2),
        })
        print(f"  Tube4_m{m_tube:2d} (V={2*vt_t-4:3d}, cw={cw_t}, d={len(b_t)-1:2d}): #Tait={tait_t:<8d} "
              f"min(b)={min(b_t)} min_raw={met_t['min_raw_ratio']:.6f} t_min+={float((lo_t+hi_t)/2):.8f}")

    # ------------------------------------------------------------------
    # PART B: FAMILY 1 — MULTI-SCALE PACHNER DIAGONAL-FLIP SEARCH
    # ------------------------------------------------------------------
    print("\n" + "=" * 100)
    print("FAMILY 1: MULTI-SCALE PACHNER FLIP SA + PROGRESSIVE 4-CONNECTED GROWTH (V_T in 16..37)")
    print("=" * 100)

    # 1. Objective (b): Push smallest positive real root t_min^+(G) down!
    t1 = time.time()
    print("\n[F1-b] Attacking t_min^+(G) (Root Crusher)...")
    prog_root = run_progressive_4conn_growth(
        "root",
        start_seeds=[(16, ROOT_VT16_FACES), (19, ROOT_VT19_FACES)],
        target_max_vt=37,
        beam_w=7,
        flip_rounds=7,
        rng=rng,
        cw_limit=7,
    )
    for vt, info in sorted(prog_root["by_vt"].items()):
        print(f"  [Prog-4conn] V_T={vt:2d} (V={info['V']:2d}, cw={info['cw']:2d}): min+t = {info['metrics']['min_pos_root']:.6f} "
              f"(min_raw={info['metrics']['min_raw_ratio']:.5f}, min(b)={int(info['metrics']['min_b'])})")

    prog_tube = run_progressive_4conn_growth(
        "root",
        start_seeds=[(29, build_tube4_family(7, "apex", "diag")[1])],
        target_max_vt=34,
        beam_w=6,
        flip_rounds=6,
        rng=random.Random(2027),
        cw_limit=7,
    )
    print(f"  [Tube4-prog] best V_T={prog_tube['best']['V_T']} (V={prog_tube['best']['V']}): min+t = {prog_tube['best']['metrics']['min_pos_root']:.8f}")

    sa_root_4c = run_multiscale_sa(
        "root", vt_list=[16, 19, 22, 25, 28, 30], require_4conn=True,
        n_chains=14, n_steps=36, temp_hi=0.05, temp_lo=0.0004,
        extra_seeds={16: [ROOT_VT16_FACES], 19: [ROOT_VT19_FACES]}, rng=rng,
    )
    sa_root_3c = run_multiscale_sa(
        "root", vt_list=[16, 19, 22, 25], require_4conn=False,
        n_chains=12, n_steps=28, temp_hi=0.05, temp_lo=0.0005,
        extra_seeds={16: [ROOT_VT16_FACES], 19: [ROOT_VT19_FACES]}, rng=rng,
    )
    for r in sa_root_4c + sa_root_3c:
        print(f"  [{r['strategy']:8s}] V_T={r['V_T']:2d} (V={r['V']:2d}, 4c={r['conn']['is_4conn']}): "
              f"min+t = {r['metrics']['min_pos_root']:.6f}, min_raw={r['metrics']['min_raw_ratio']:.5f}")

    # Stone-Wales 1-flip + 2-flip defect polish on best root champion so far
    sw_best = min([prog_root["best"], prog_tube["best"]], key=lambda r: r["score"])
    sw_vt = sw_best["V_T"]
    sw_beam = [(sw_best["score"], sw_best["faces"])]
    sw_seen = {faces_canonical_key(sw_best["faces"])}
    for _ in range(6):
        cands_sw = []
        for _, bfs in sw_beam[:3]:
            for nfs in legal_flips(bfs, sw_vt, require_4conn=True):
                k = faces_canonical_key(nfs)
                if k not in sw_seen:
                    sw_seen.add(k)
                    rot_sw = faces_to_dual_rot(nfs, sw_vt)
                    if has_cw_le(rot_sw, 7):
                        cands_sw.append((nfs, rot_sw))
            for _ in range(35):
                f1 = random_flip_fast(bfs, sw_vt, rng, require_4conn=True)
                if f1 is not None:
                    f2 = random_flip_fast(f1, sw_vt, rng, require_4conn=True)
                    if f2 is not None:
                        k = faces_canonical_key(f2)
                        if k not in sw_seen:
                            sw_seen.add(k)
                            rot_sw = faces_to_dual_rot(f2, sw_vt)
                            if has_cw_le(rot_sw, 7):
                                cands_sw.append((f2, rot_sw))
        if not cands_sw:
            break
        if len(cands_sw) > 200:
            rng.shuffle(cands_sw)
            cands_sw = cands_sw[:200]
        res_sw = run_probe_7b_safe([(f"sw{i}", r_sw) for i, (_, r_sw) in enumerate(cands_sw)])
        sw_pool = list(sw_beam) + [(objective_score(res_sw[f"sw{i}"][0], res_sw[f"sw{i}"][1], "root"), cands_sw[i][0]) for i in range(len(cands_sw))]
        sw_pool.sort(key=lambda x: x[0])
        sw_beam = sw_pool[:5]
    rot_sw_b = faces_to_dual_rot(sw_beam[0][1], sw_vt)
    R_sw, b_sw, cw_sw = run_probe_7b_safe([("sw_best", rot_sw_b)])["sw_best"]
    sw_polished_rec = {
        "mode": "root", "strategy": "stone_wales_2flip_polish",
        "V_T": sw_vt, "V": 2 * sw_vt - 4, "cw": cw_sw,
        "score": objective_score(R_sw, b_sw, "root"), "R": R_sw, "b": b_sw,
        "metrics": analyze_poly_metrics(R_sw, b_sw),
        "conn": check_triangulation_connectivity(sw_beam[0][1], sw_vt),
        "faces": sw_beam[0][1], "rot": [list(r) for r in rot_sw_b],
    }
    print(f"  [SW-polish] V_T={sw_vt:2d} (V={2*sw_vt-4:2d}, cw={cw_sw:2d}): min+t = {sw_polished_rec['metrics']['min_pos_root']:.6f}, "
          f"min_raw={sw_polished_rec['metrics']['min_raw_ratio']:.5f}")
    print(f"  -> F1-b done in {time.time() - t1:.2f}s")

    # 2. Objective (a1): Minimize min_{k>=1} b_k / b_{k-1}
    t2 = time.time()
    print("\n[F1-a1] Attacking min_{k>=1} (b_k / b_{k-1})...")
    prog_raw = run_progressive_4conn_growth(
        "raw_ratio",
        start_seeds=[(12, ICO_FACES), (16, ROOT_VT16_FACES), (19, ROOT_VT19_FACES)],
        target_max_vt=37,
        beam_w=5,
        flip_rounds=5,
        rng=rng,
        cw_limit=7,
    )
    sa_raw_4c = run_multiscale_sa(
        "raw_ratio", vt_list=[16, 19, 22, 25, 28, 30], require_4conn=True,
        n_chains=12, n_steps=34, temp_hi=0.08, temp_lo=0.001,
        extra_seeds={19: [ROOT_VT19_FACES]}, rng=rng,
    )
    sa_raw_3c = run_multiscale_sa(
        "raw_ratio", vt_list=[16, 19, 22, 25], require_4conn=False,
        n_chains=10, n_steps=28, temp_hi=0.08, temp_lo=0.001,
        extra_seeds={}, rng=rng,
    )
    for r in [prog_raw["best"]] + sa_raw_4c + sa_raw_3c:
        print(f"  [{r['strategy']:21s}] V_T={r['V_T']:2d} (V={r['V']:2d}, 4c={r['conn']['is_4conn']}): "
              f"min_raw={r['metrics']['min_raw_ratio']:.5f}, min+t={r['metrics']['min_pos_root']:.5f}, min(b)={int(r['metrics']['min_b'])}")
    print(f"  -> F1-a1 done in {time.time() - t2:.2f}s")

    # 3. Objective (a2): Minimize normalized interior Bernstein c_k & valley ratio
    t3 = time.time()
    print("\n[F1-a2] Attacking interior Bernstein amplitude c_k & valley c_k / min(c_{k-1}, c_{k+1})...")
    sa_cint_4c = run_multiscale_sa(
        "c_interior", vt_list=[16, 19, 22, 25, 28, 30], require_4conn=True,
        n_chains=12, n_steps=26, temp_hi=0.3, temp_lo=0.005,
        extra_seeds={}, rng=rng,
    )
    sa_cint_3c = run_multiscale_sa(
        "c_interior", vt_list=[16, 19, 22, 25], require_4conn=False,
        n_chains=10, n_steps=22, temp_hi=0.3, temp_lo=0.005,
        extra_seeds={}, rng=rng,
    )
    for r in sa_cint_4c + sa_cint_3c:
        print(f"  [{r['strategy']:8s}] V_T={r['V_T']:2d} (V={r['V']:2d}, 4c={r['conn']['is_4conn']}): "
              f"min_c_int={r['metrics']['min_c_int']:.4f}, c_val={r['metrics']['min_c_valley']:.4f}, min_b/max_b={r['metrics']['min_b_over_max']:.3e}")
    print(f"  -> F1-a2 done in {time.time() - t3:.2f}s")

    # 4. Objective (a3): Obrechkoff Spectral Angle |arg(u_i)| / (pi / d)
    t4 = time.time()
    print("\n[F1-a3] Attacking Obrechkoff spectral root angle min_i |arg(u_i)| / (pi / d)...")
    seed_dict_arg: dict[int, list[list[tuple[int, int, int]]]] = defaultdict(list)
    for _, svt, sfs, _ in fam2_seeds:
        seed_dict_arg[svt].append(sfs)
    sa_arg_4c = run_multiscale_sa(
        "arg_u", vt_list=[16, 19, 22, 25, 28, 30], require_4conn=True,
        n_chains=12, n_steps=26, temp_hi=0.25, temp_lo=0.004,
        extra_seeds=seed_dict_arg, rng=rng,
    )
    for r in sa_arg_4c:
        print(f"  [{r['strategy']:8s}] V_T={r['V_T']:2d} (V={r['V']:2d}): arg/(pi/d)={r['metrics']['min_arg_ratio']:.4f}, "
              f"max_Re_u={r['metrics']['max_re_u']:+.5f}, min_b={int(r['metrics']['min_b'])}")
    print(f"  -> F1-a3 done in {time.time() - t4:.2f}s")

    # ------------------------------------------------------------------
    # PART C: SELECT TOP CHAMPIONS & CROSS-VERIFY IN PURE PYTHON + STURM
    # ------------------------------------------------------------------
    print("\n" + "=" * 100)
    print("CROSS-VERIFICATION: PURE-PYTHON TRANSFER DP + EXACT BIGINT BERNSTEIN + EXACT STURM/FRACTION")
    print("=" * 100)

    all_search_recs = (
        [prog_root["best"], prog_tube["best"], sw_polished_rec, prog_raw["best"]]
        + sa_root_4c + sa_root_3c + sa_raw_4c + sa_raw_3c + sa_cint_4c + sa_cint_3c + sa_arg_4c
    )
    all_recs = fam2_recs + all_search_recs

    # Pick unique overall champions by key adversarial criteria
    champions_to_verify: list[tuple[str, dict]] = []
    seen_labels = set()

    def add_champ(label: str, rec: dict) -> None:
        key = tuple(rec["R"])
        # Keep distinct R polynomials (or distinct labels if special)
        if key not in seen_labels:
            seen_labels.add(key)
            champions_to_verify.append((label, rec))

    # 1. Lowest positive real root overall
    best_root = min((r for r in all_recs if r["metrics"]["d"] >= 1), key=lambda r: r["metrics"]["min_pos_root"])
    add_champ("CHAMP_min_pos_root", best_root)
    # Also best root at smaller V_T <= 24 and largest V_T >= 25
    best_root_4c = min((r for r in all_recs if r.get("conn", {}).get("is_4conn") and r["metrics"]["d"] >= 1),
                       key=lambda r: r["metrics"]["min_pos_root"])
    add_champ("CHAMP_min_root_4conn", best_root_4c)
    best_root_vt30 = min((r for r in all_search_recs if r["V_T"] >= 28 and r["metrics"]["d"] >= 1),
                         key=lambda r: r["metrics"]["min_pos_root"])
    add_champ("CHAMP_min_root_VT28_30", best_root_vt30)

    # 2. Lowest min_{k>=1} b_k / b_{k-1}
    best_raw = min((r for r in all_recs if r["metrics"]["d"] >= 2), key=lambda r: r["metrics"]["min_raw_ratio"])
    add_champ("CHAMP_min_raw_ratio", best_raw)

    # 3. Lowest min_b (check if any negative b_k found!)
    best_minb = min(all_recs, key=lambda r: r["metrics"]["min_b"])
    add_champ("CHAMP_min_b", best_minb)

    # 4. Lowest interior normalized c_k & lowest c_valley & lowest b_k / max(b)
    best_cint = min((r for r in all_recs if r["metrics"]["d"] >= 2), key=lambda r: r["metrics"]["min_c_int"])
    add_champ("CHAMP_min_c_interior", best_cint)
    best_cval = min((r for r in all_recs if r["metrics"]["d"] >= 2), key=lambda r: r["metrics"]["min_c_valley"])
    add_champ("CHAMP_min_c_valley", best_cval)
    best_bmax = min((r for r in all_recs if r["metrics"]["d"] >= 2), key=lambda r: r["metrics"]["min_b_over_max"])
    add_champ("CHAMP_min_b_over_max", best_bmax)

    # 5. Lowest Obrechkoff angle ratio & largest Re(u)
    best_arg = min((r for r in all_recs if r["metrics"]["d"] >= 2), key=lambda r: r["metrics"]["min_arg_ratio"])
    add_champ("CHAMP_min_arg_ratio", best_arg)
    best_reu = max((r for r in all_recs if r["metrics"]["d"] >= 2), key=lambda r: r["metrics"]["max_re_u"])
    add_champ("CHAMP_max_Re_u", best_reu)

    # 6. Top Eulerian bipartite witness
    best_eul = min((r for r in fam2_recs if "eulerian" in r.get("family", "") and r["metrics"]["d"] >= 2),
                   key=lambda r: r["metrics"]["min_pos_root"])
    add_champ("CHAMP_eulerian_root", best_eul)

    verified_champions = [cross_verify_champion(lbl, rec) for lbl, rec in champions_to_verify]

    # Global survival audit across ALL evaluated graphs
    any_neg_b = any(r["metrics"]["min_b"] <= 0 for r in all_recs)
    any_root_le_quarter = any(v["roots_in_0_to_1_4"] > 0 for v in verified_champions) or any(
        r["metrics"]["min_pos_root"] <= 0.2500001 for r in all_recs
    )
    min_root_overall = min(v["exact_root_float"] for v in verified_champions if v["exact_root_float"] is not None)
    min_raw_overall = min(r["metrics"]["min_raw_ratio"] for r in all_recs if r["metrics"]["d"] >= 1)
    min_cint_overall = min(r["metrics"]["min_c_int"] for r in all_recs if r["metrics"]["d"] >= 2)
    min_arg_overall = min(r["metrics"]["min_arg_ratio"] for r in all_recs if r["metrics"]["d"] >= 2)
    max_reu_overall = max(r["metrics"]["max_re_u"] for r in all_recs if r["metrics"]["d"] >= 2)

    print("\n" + "=" * 100)
    print(f"BREAKER R2 SUMMARY ({time.time() - t_start:.2f}s TOTAL)")
    print("=" * 100)
    print(f"  Bernstein b_k(G) > 0 broken?  : {'YES!!! COUNTEREXAMPLE FOUND' if any_neg_b else 'NO (SURVIVED ALL TESTS)'}")
    print(f"  Zero-free [0, 1/4] broken?    : {'YES!!! ROOT IN [0, 1/4] FOUND' if any_root_le_quarter else 'NO (SURVIVED ALL TESTS)'}")
    print(f"  Record lowest t_min^+(G)      : {min_root_overall:.12f}  (R1 baseline was 0.320980802479)")
    print(f"  Record lowest b_k / b_{{k-1}}   : {min_raw_overall:.6f}  (R1 baseline was 0.3936)")
    print(f"  Record lowest interior c_k    : {min_cint_overall:.6f}  (c_0 = 2.0)")
    print(f"  Record lowest arg(u)/(pi/d)   : {min_arg_overall:.4f}  (<= 1.0 would break b_k >= 0)")
    print(f"  Record deepest max Re(u)      : {max_reu_overall:+.6f}  (> 0 means root inside |t - 1/8| < 1/8)")

    # Save JSON report (strip heavy raw rot from non-champion fam2 entries for readability)
    payload = {
        "total_runtime_s": round(time.time() - t_start, 2),
        "verdict": {
            "bernstein_positivity_broken": any_neg_b,
            "zero_free_quarter_broken": any_root_le_quarter,
            "record_min_pos_root": min_root_overall,
            "record_min_raw_ratio": min_raw_overall,
            "record_min_c_interior": min_cint_overall,
            "record_min_arg_ratio": min_arg_overall,
            "record_max_Re_u": max_reu_overall,
        },
        "verified_champions": verified_champions,
        "tube4_asymptotic_py_dp": tube4_asymp,
        "progressive_root_by_vt": prog_root["by_vt"],
        "family2_summary": [
            {
                "name": r["name"], "family": r["family"], "V_T": r["V_T"], "V": r["V"],
                "cw": r["cw"], "metrics": r["metrics"], "conn": r["conn"],
            }
            for r in fam2_recs
        ],
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2))
    print(f"  Saved verified records JSON -> {OUT_JSON}")


if __name__ == "__main__":
    main()
