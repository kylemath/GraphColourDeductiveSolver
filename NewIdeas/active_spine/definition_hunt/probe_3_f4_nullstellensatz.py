#!/usr/bin/env python3
"""
Probe 3 (Cone B): Exact F_4 Nullstellensatz Anatomy of Tait Colorings!

For ANY cubic graph G = (V, E), a Tait coloring is a solution y in (F_4^*)^E to:
    y_e^3 = 1   (all e in E)
    h_v(y) := y_{e1} + y_{e2} + y_{e3} = 0   (all v in V).

By exact Finite-Field Nullstellensatz over F_4 (char 2, 1 + w + w^2 = 0):
    #Tait(G) == 0   <==>   1 in < h_v(y) : v in V >  inside  R_G = F_4[y_1..y_E] / (y_e^3 - 1).

Note: Because y_e^3 = 1, multiplying a monomial by y_e can REDUCE its exponent sum (2+1 -> 0),
so we filter multipliers A_v(y) cleanly by:
  (A) Support weight |supp(m)| <= w_max  (number of edges with nonzero exponent in {1, 2}), AND
  (B) Total exponent sum sum(m) <= d_max!

Even better: notice the vertex equations h_v(y) = y_{e1} + y_{e2} + y_{e3} are defined over F_2!!
Wait: CHECK THAT!!
  h_v(y) has coefficients in {0, 1} = F_2!
  And y_e^3 - 1 has coefficients in {0, 1} = F_2!
  THEREFORE:
    1 in <h_v> in F_4[y]/(y_e^3 - 1)   <==>   1 in <h_v> in F_2[y]/(y_e^3 - 1)!!
  (Because F_4 is a flat/free extension of F_2! A linear system over F_2 has a solution over F_4
   IFF it has a solution over F_2!!)
  WAIT A SECOND!! THAT MEANS WE CAN DO BIT-PARALLEL EXACT F_2 GAUSSIAN ELIMINATION (100x FASTER!)
  AND ALSO CHECK OVER Q (characteristic 0: y_e^3 - 1 = 0, h_v(y) = 0 -> SAME solutions {1, w, w^2}!!)!

Let's find the EXACT minimal support / minimal degree Nullstellensatz refutation of:
  - Bridge10 (control: must be weight 1, degree 2!)
  - Petersen (THE snark: V=10, E=15!)
  - Also check the EXACT Tait skein inequality T(G_I) + T(G_H) vs T(G_=) on Petersen & planar webs!
"""
from __future__ import annotations

from collections import Counter
import itertools
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gauntlet import CubicWeb, build_gauntlet, count_tait_colorings


def encode_mon(exps: tuple[int, ...]) -> int:
    # Base-3 integer encoding of exponent vector in {0,1,2}^m
    v = 0
    for a in reversed(exps):
        v = v * 3 + a
    return v


def decode_mon(code: int, m: int) -> tuple[int, ...]:
    out = []
    for _ in range(m):
        out.append(code % 3)
        code //= 3
    return tuple(out)


def fmt_mon(code: int, m: int, edges: list[tuple[int, int]]) -> str:
    exps = decode_mon(code, m)
    parts = []
    for i, a in enumerate(exps):
        if a == 1:
            parts.append(f"y{i}")
        elif a == 2:
            parts.append(f"y{i}^2")
    return "*".join(parts) if parts else "1"


def find_f2_nullstellensatz(w: CubicWeb, max_supp: int, max_deg: int | None = None):
    """
    Test whether 1 is an F_2-linear combination of { m * h_v mod (y_e^3 - 1) }
    where m ranges over all monomials with |supp(m)| <= max_supp (and optionally sum(m) <= max_deg).
    Returns (found, n_rows, n_cols, cert_terms) where cert_terms is list of (v, mon_code).
    """
    t0 = time.time()
    n = w.n
    m = len(w.edges)
    edge_id = {e: i for i, e in enumerate(w.edges)}
    v_edges = [[edge_id[(min(v, u), max(v, u))] for u in w.rot[v]] for v in range(n)]
    pow3 = [3 ** i for i in range(m)]

    # Generate all multiplier monomials m with |supp(m)| <= max_supp (and deg <= max_deg)
    mult_mons: list[int] = [0]  # constant 1
    for sw in range(1, max_supp + 1):
        for idxs in itertools.combinations(range(m), sw):
            for vals in itertools.product((1, 2), repeat=sw):
                if max_deg is not None and sum(vals) > max_deg:
                    continue
                code = 0
                for idx, val in zip(idxs, vals):
                    code += val * pow3[idx]
                mult_mons.append(code)

    # Precompute multiplication of mon_code by y_e (mod y_e^3 = 1)
    # Build sparse rows in F_2: each row is a set of target monomial codes, tracked with provenance!
    # Use integer bitsets indexed by discovered target monomials, OR dict-based sparse Gauss!
    # Wait: with Python big-int bitsets, F_2 Gaussian elimination on 30,000 rows takes < 1 second!!
    # Let's map target monomial code -> bit index, ensuring code 0 ("1") is bit 0 (lowest bit, LAST pivot?
    # Wait: put code 0 as bit 0 -> during elimination, if we reduce by highest set bit, any row reduced
    # to JUST bit 0 (val == 1) is an EXACT certificate of "1"!!).
    col_map: dict[int, int] = {0: 0}
    next_col = 1

    # Pivot table: pivot_bit -> (row_bits, comb_bits)
    # To avoid huge comb_bits, store pivot provenance only if we want exact reconstruction (or keep comb_bits when n_rows <= 60000!)
    pivots: dict[int, tuple[int, int]] = {}
    row_meta: list[tuple[int, int]] = []  # (v, mult_code)

    def mul_ye(code: int, ei: int) -> int:
        p = pow3[ei]
        dig = (code // p) % 3
        if dig == 2:
            return code - 2 * p
        return code + p

    found_comb = None
    row_idx = 0
    for mc in mult_mons:
        for v in range(n):
            e0, e1, e2 = v_edges[v]
            c0 = mul_ye(mc, e0)
            c1 = mul_ye(mc, e1)
            c2 = mul_ye(mc, e2)
            # Map to bits
            bits = 0
            for cc in (c0, c1, c2):
                bi = col_map.get(cc)
                if bi is None:
                    bi = next_col
                    col_map[cc] = bi
                    next_col += 1
                bits ^= (1 << bi)
            # Reduce against pivots (highest bit first so bit 0 = "1" is NEVER eliminated until ALL higher bits vanish!)
            comb = 1 << row_idx
            row_meta.append((v, mc))
            row_idx += 1
            x = bits
            while x > 1:
                hb = x.bit_length() - 1
                pv = pivots.get(hb)
                if pv is None:
                    pivots[hb] = (x, comb)
                    break
                x ^= pv[0]
                comb ^= pv[1]
            if x == 1:
                found_comb = comb
                break
        if found_comb is not None:
            break

    cert = []
    if found_comb is not None:
        tmp = found_comb
        while tmp:
            lsb = tmp & -tmp
            ri = lsb.bit_length() - 1
            tmp ^= lsb
            cert.append(row_meta[ri])
    return (found_comb is not None, row_idx, next_col, len(pivots), cert, time.time() - t0)


def check_tait_skein_on_petersen(w: CubicWeb) -> None:
    """Check #Tait(G_I), #Tait(G_H), #Tait(G_=), #Tait(G_||) on edge 0 of w."""
    u, v = w.edges[0]
    # Neighbors of u besides v: a, b; neighbors of v besides u: c, d
    nu = [x for x in w.rot[u] if x != v]
    nv = [x for x in w.rot[v] if x != u]
    a, b = nu[0], nu[1]
    c, d = nv[0], nv[1]
    # Note: in CCW order around u: v -> a -> b; around v: u -> c -> d
    # Check exact order:
    iu = w.rot[u].index(v)
    a, b = w.rot[u][(iu + 1) % 3], w.rot[u][(iu + 2) % 3]
    iv = w.rot[v].index(u)
    c, d = w.rot[v][(iv + 1) % 3], w.rot[v][(iv + 2) % 3]
    # Planar I-H flip swaps (b, c) or (a, d):
    base_e = [e for e in w.edges if e != (u, v) and e not in {(min(u, a), max(u, a)), (min(u, b), max(u, b)),
                                                              (min(v, c), max(v, c)), (min(v, d), max(v, d))}]
    # G_H: u connects to (v, a, d), v connects to (u, c, b)
    e_H = sorted(base_e + [(min(u, v), max(u, v)), (min(u, a), max(u, a)), (min(u, d), max(u, d)),
                           (min(v, c), max(v, c)), (min(v, b), max(v, b))])
    # G_=: delete u, v; connect (a, d) and (b, c) (relabeling remaining n-2 vertices)
    keep = [x for x in range(w.n) if x not in (u, v)]
    mp = {x: i for i, x in enumerate(keep)}
    e_rem = [(min(mp[x], mp[y]), max(mp[x], mp[y])) for x, y in base_e]
    e_eq = sorted(e_rem + [(min(mp[a], mp[d]), max(mp[a], mp[d])), (min(mp[b], mp[c]), max(mp[b], mp[c]))])
    e_par = sorted(e_rem + [(min(mp[a], mp[c]), max(mp[a], mp[c])), (min(mp[b], mp[d]), max(mp[b], mp[d]))])
    def safe_tait(nv, elist):
        if any(x == y for x, y in elist) or len(set(elist)) != len(elist):
            return -1
        # Check connected
        adj = [[] for _ in range(nv)]
        for x, y in elist:
            adj[x].append(y); adj[y].append(x)
        vis = {0}; q = [0]
        while q:
            cur = q.pop()
            for nb in adj[cur]:
                if nb not in vis: vis.add(nb); q.append(nb)
        if len(vis) != nv:
            return -2
        return count_tait_colorings(nv, elist)

    tI = w.tait_count
    tH = safe_tait(w.n, e_H)
    tEq = safe_tait(w.n - 2, e_eq)
    tPar = safe_tait(w.n - 2, e_par)
    print(f"  Skein on {w.name:12s} e0=({u},{v}): T(I)={tI:3d}, T(H)={tH:3d}, T(=)={tEq:3d}, T(||)={tPar:3d}")


def main() -> None:
    webs = {w.name: w for w in build_gauntlet()}
    print("=== [A] EXACT TAIT SKEIN CHECK (I, H, =, ||) ===")
    for nm in ("K4", "Prism3", "Cube", "Prism5", "Bridge10", "K33_T2", "Petersen_T2"):
        check_tait_skein_on_petersen(webs[nm])

    print("\n=== [B] EXACT F_2 / F_4 NULLSTELLENSATZ FOR 1 in <y_e1 + y_e2 + y_e3> mod (y_e^3 - 1) ===")
    for nm in ("Bridge10", "K4", "Petersen_T2"):
        w = webs[nm]
        print(f"\n--- {nm} (V={w.n}, E={len(w.edges)}, g={w.genus}, #Tait={w.tait_count}) ---")
        for max_s, max_d in [(1, 2), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5)]:
            ok, nr, nc, rk, cert, dt = find_f2_nullstellensatz(w, max_s, max_d)
            print(f"  supp<={max_s}, deg<={max_d}: FOUND={str(ok):5s} | rows={nr:6d} cols={nc:6d} rank={rk:6d} | cert_len={len(cert):4d} [{dt:.2f}s]")
            if ok:
                # Independently verify cert mod (y_e^3 - 1) over F_2!
                edge_id = {e: i for i, e in enumerate(w.edges)}
                v_edges = [[edge_id[(min(v, u), max(v, u))] for u in w.rot[v]] for v in range(w.n)]
                pow3 = [3 ** i for i in range(len(w.edges))]
                acc = Counter()
                for v, mc in cert:
                    for ei in v_edges[v]:
                        p = pow3[ei]; dig = (mc // p) % 3
                        cc = (mc - 2 * p) if dig == 2 else (mc + p)
                        acc[cc] ^= 1
                surv = [k for k, val in acc.items() if val == 1]
                assert surv == [0], f"VERIFICATION FAILED: surv={surv}"
                # Summarize certificate structure (degree & vertex distribution)
                m_e = len(w.edges)
                v_cnt = Counter(v for v, _ in cert)
                deg_cnt = Counter(sum(decode_mon(mc, m_e)) for _, mc in cert)
                supp_cnt = Counter(sum(1 for a in decode_mon(mc, m_e) if a > 0) for _, mc in cert)
                print(f"    [VERIFIED == 1 mod (y^3-1, 2)!!] terms={len(cert)}, deg_dist={dict(sorted(deg_cnt.items()))}, supp_dist={dict(sorted(supp_cnt.items()))}")
                if len(cert) <= 12:
                    for v, mc in cert:
                        print(f"      + ({fmt_mon(mc, m_e, w.edges)}) * h_{v}")
                break


if __name__ == "__main__":
    main()
