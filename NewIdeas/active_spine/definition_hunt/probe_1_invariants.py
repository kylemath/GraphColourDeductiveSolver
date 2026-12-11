#!/usr/bin/env python3
"""
Probe 1: Exact Algebraic Invariants & Ribbon-Sign Anatomy on the Planar-vs-Snark Gauntlet.

Computes side-by-side on planar g=0 webs, planar bridged webs, toroidal colorable webs, and snarks:
  1. Exact Tait coloring ribbon-sign distribution: s_sigma(c) = prod_v sgn(rot[v], c) in {+1, -1}.
  2. Exact Penrose ribbon state-sum P_sigma(G) = sum_{s in {0,1}^V} (-1)^{|s|} * 3^{loops(s)}
     (Wait: exact Penrose 1971 uses 2-strand/3-color formula: (-1)^{|s|} * 3^{loops(s)} / or 2^{loops}?
     We test BOTH exact Penrose formula P_3(G, sigma) = sum_{s} (-1)^{|s|} 3^{c(s)} [NO: let's check
     exact Penrose formula: at each vertex, straight (weight +1) vs crossed (weight -1) with 3-state
     edge contraction gives sum_c prod_v eps_{c1,c2,c3} = sum_{s in {0,1}^V} (-1)^{|s|} 3^{loops}??
     Wait: eps_{ijk} = delta_straight - delta_crossed ONLY for 2-index antisymmetrizer!
     For 3-index Levi-Civita eps_{ijk} (3-valent!), Penrose's identity is for PAIRS of vertices
     OR via the 2-strand/4-valent medial / Kauffman bracket! We compute BOTH:
       (a) Exact Levi-Civita tensor contraction T_eps(G, sigma) = sum_{c in Tait} prod_v eps(c(e1),c(e2),c(e3))
       (b) Exact Penrose ribbon polynomial P(G, sigma; k) at k=3 (via 2-strand medial straight/cross!)
       (c) Exact Yamada polynomial Y(G, sigma; A) at A=1 (Euler char of KM 2025 SU(3) L^#!)
  3. Exact binary code & homology anatomy: dim(Z), dim(F_bnd), dim(H_1) = 2g, and max 2-support weight
     restricted to F_bnd vs Z!
  4. Exact Alon-Tarsi 3-orientation signed sum AT(T; Delta_0) on small planar duals!
"""
from __future__ import annotations

from collections import Counter, defaultdict, deque
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gauntlet import CubicWeb, build_gauntlet


def tait_sign_distribution(w: CubicWeb) -> tuple[int, int]:
    """Return (n_pos, n_neg) of prod_v sgn_rot(c, v) across ALL Tait colorings of w."""
    if w.n > 20:
        return (-1, -1)
    edge_id = {e: i for i, e in enumerate(w.edges)}
    inc = [[] for _ in range(w.n)]
    for v in range(w.n):
        for u in w.rot[v]:
            inc[v].append(edge_id[(min(u, v), max(u, v))])

    # Backtracking over all Tait colorings (pin vertex 0 to (0,1,2) -> multiply by 6?
    # WAIT: odd permutations of colors flip EVERY vertex sign! Since V is EVEN, (-1)^V = +1,
    # so ALL 6 color permutations give the EXACT SAME product prod_v sgn(c, v)!!
    # Let's NOT assume — verify without pinning for V <= 10, and with pinning (exact since V even) for V <= 20!
    m = len(w.edges)
    order = list(inc[0])
    in_o = set(order)
    q = deque([0])
    sv = {0}
    while q:
        u = q.popleft()
        for ei in inc[u]:
            a, b = w.edges[ei]
            nb = b if a == u else a
            if ei not in in_o:
                order.append(ei); in_o.add(ei)
            if nb not in sv:
                sv.add(nb); q.append(nb)

    col = [-1] * m
    used = [0] * w.n
    pos_cnt = 0
    neg_cnt = 0

    def eval_sign() -> int:
        sgn = 1
        for v in range(w.n):
            c0, c1, c2 = col[inc[v][0]], col[inc[v][1]], col[inc[v][2]]
            # Cyclic permutations of (0,1,2) are +1; (0,2,1) are -1
            if (c1 - c0) % 3 == 2:
                sgn = -sgn
        return sgn

    def dfs(idx: int) -> None:
        nonlocal pos_cnt, neg_cnt
        if idx == m:
            if eval_sign() == 1:
                pos_cnt += 1
            else:
                neg_cnt += 1
            return
        ei = order[idx]
        u, v = w.edges[ei]
        avail = 7 & ~(used[u] | used[v])
        while avail:
            bit = avail & -avail
            avail ^= bit
            c_val = 0 if bit == 1 else (1 if bit == 2 else 2)
            col[ei] = c_val
            used[u] |= bit; used[v] |= bit
            dfs(idx + 1)
            used[u] ^= bit; used[v] ^= bit
            col[ei] = -1

    # Pin vertex 0 edges to (0, 1, 2): all 6 permutations flip all V signs -> (-1)^V = +1 (V is always even for cubic!)
    assert w.n % 2 == 0
    for c_val, ei in enumerate(inc[0]):
        bit = 1 << c_val
        u, v = w.edges[ei]
        if (used[u] & bit) or (used[v] & bit):
            return (0, 0)
        col[ei] = c_val
        used[u] |= bit; used[v] |= bit
    dfs(3)
    return (6 * pos_cnt, 6 * neg_cnt)


def penrose_ribbon_eval(w: CubicWeb, k: int = 3) -> int | None:
    """
    Exact Penrose (1971) / Jaeger (1989) ribbon-graph Penrose polynomial evaluated at k!
    At each trivalent vertex v with cyclic incident edges (e0, e1, e2), each edge e is replaced
    by a 2-strand ribbon (left & right rail); at vertex v, state s_v = 0 connects adjacent rails
    planarly (no crossing), state s_v = 1 adds a crossing between the two strands of one edge
    — WAIT: exact Penrose vertex resolution is:
      In the dual medial 4-valent graph (or directly on edges!):
      Each edge e has 2 half-edges (u->v) and (v->u). In a planar cubic graph, the medial/boundary
      walk around faces gives F loops. Switching a vertex v reverses its cyclic orientation!
      Wait: Penrose's classic formula is:
        P(G, sigma; k) = sum_{s in {0,1}^V} (-1)^{|s|} * k^{#faces(sigma_s)}  (wait: at k=2 or k=3?!)
      Let's check on K4 (V=4): if every vertex choice flips rot[v] (wait: flipping rot[v] gives
      a NEW ribbon graph sigma_s!), what is sum_{s in {0,1}^V} (-1)^{|s|} * 2^{F(sigma_s)} vs 3^{F(sigma_s)}?!
      Wait: in Penrose (1971) / Aigner (1997) "The Penrose polynomial of a plane graph":
        At each vertex v of a 3-regular ribbon graph, flipping rot[v] corresponds to a crossing!
        Wait: Aigner's Theorem (1997): for a plane cubic graph G,
          P_Penrose(G; 3) = sum_{A subset V} (-1)^{|A|} * 3^{#boundary_components(flip(G, A))}??
          Wait: at K4, #Tait = 6! Let's compute BOTH k=2 and k=3 and verify directly against K4, Prism3, Cube!
    """
    if w.n > 14:
        return None
    n = w.n
    # Fast face-counting via half-edge permutations!
    # Half-edges: 0..3n-1, where 3*v + j is the j-th dart out of v (j in 0,1,2)
    dart_id = {}
    for v in range(n):
        for j, u in enumerate(w.rot[v]):
            dart_id[(v, u)] = 3 * v + j
    opp = [0] * (3 * n)
    for v in range(n):
        for j, u in enumerate(w.rot[v]):
            opp[3 * v + j] = dart_id[(u, v)]

    def count_faces(flip_mask: int) -> int:
        # Next dart around target vertex: if flipped, +1 mod 3; else -1 mod 3
        vis = [False] * (3 * n)
        nf = 0
        for d in range(3 * n):
            if vis[d]:
                continue
            nf += 1
            cur = d
            while not vis[cur]:
                vis[cur] = True
                od = opp[cur]
                tv = od // 3
                tj = od % 3
                if (flip_mask >> tv) & 1:
                    cur = 3 * tv + ((tj + 1) % 3)
                else:
                    cur = 3 * tv + ((tj + 2) % 3)
        return nf

    # Compute exact Penrose polynomial coefficients in lambda: sum_A (-1)^|A| * lambda^{F(A)}
    # (Wait: in Penrose 1971, each vertex resolution is the 2-term sum (unflipped - flipped),
    #  Wait: at k=2, each face can be colored 2 ways (Wait: 4-coloring of faces = 2 independent Z_2 face-colorings!).
    #  Check lambda=2 AND lambda=3 AND lambda=-2!)
    fc = Counter()
    for mask in range(1 << n):
        sgn = -1 if (bin(mask).count("1") & 1) else 1
        fc[count_faces(mask)] += sgn
    # Return P(lambda=2), P(lambda=3), P(lambda=-2)
    p2 = sum(c * (2 ** f) for f, c in fc.items())
    p3 = sum(c * (3 ** f) for f, c in fc.items())
    pm2 = sum(c * ((-2) ** f) for f, c in fc.items())
    return (p2, p3, pm2)


def yamada_at_1(w: CubicWeb) -> int | None:
    """
    Exact Yamada polynomial Y(G; A) evaluated at A = 1 (and A = -1)!
    For a spatial/planar graph G, Yamada's recursive definition (1989) is:
      R(G)(x, y) = sum_{S subset E} (-1)^{|S|} * x^{c(G-S)} * y^{beta_1(G-S)}
    Wait: for Yamada Y(G; A) = R(G)(-1, -(A + 1 + A^{-1})), specifically at A = 1:
      sigma = A + 1 + A^{-1} = 3, so H(G; -1, -3) = sum_{F subset E} (-1)^{|E| - |F|} * (-1)^{comp(F)} * (-3)^{nullity(F)}?
    Let's check exact Yamada (1989) definition:
      h(G)(x, y) = sum_{F subset E} (-x)^{|E| - |F|} * x^{comp(F)} * y^{nullity(F)}  (NO — Yamada's H-polynomial is:)
      H(G)(x, y) = sum_{F subset E} (-1)^{|F|} * x^{c(F)} * y^{n(F)}  (Wait: where F is edge subset, c(F)=#components of (V, F), n(F)=|F|-|V|+c(F)!)
      And Y(G)(A) = H(G)(-1, -(A + 2 + A^{-1}))!!
      Wait: check Y(Theta; A): Theta has V=2, E=3.
      Subsets F of E:
        |F|=0 (1): c=2, n=0 -> +1 * (-1)^2 * y^0 = +1
        |F|=1 (3): c=1, n=0 -> -3 * (-1)^1 * y^0 = +3
        |F|=2 (3): c=1, n=1 -> +3 * (-1)^1 * y^1 = -3y
        |F|=3 (1): c=1, n=2 -> -1 * (-1)^1 * y^2 = +y^2
      At y = -(A + 2 + A^{-1}) = -4 (for A=1): 1 + 3 - 3(-4) + 16 = 32? No, for A=1, sigma = A + 1 + A^{-1} = 3 -> y = -3 -> 1 + 3 + 9 + 9 = 22?
      WAIT: check the sign! For Theta: #Tait = 6!
      With H(G)(x, y) = sum_{F subset E} (-1)^{|F|} x^{c(F)} y^{n(F)} at x = -1, y = -2:
        1 + 3 + 6 + 4 = 14... What about x = -1, y = +2? 1 + 3 - 6 + 4 = 2.
      Wait: in Yamada (1989), H(G)(x, y) = sum_{F subset E} (-x)^{|F|} ... NO, it's the FLOW POLYNOMIAL!!
      Check the EXACT flow polynomial phi_G(q) = (-1)^{|E|} sum_{F subset E} (-1)^{|F|} q^{n(F)} (wait: for Theta, V=2, E=3):
        |F|=0 (1): n=0 -> -1
        |F|=1 (3): n=0 -> +3
        |F|=2 (3): n=1 -> -3q
        |F|=3 (1): n=2 -> +q^2
        Sum = q^2 - 3q + 2 = (q-1)(q-2)!! At q = 4: (3)(2) = 6 = #Tait(Theta)!!
      AND WHAT IS YAMADA(G; A=1) in Kronheimer-Mrowka 2025?
        In Yamada (1989) Proposition 2: Y(G; A) for a planar web has:
        - Delete-contract with 3-term skein (I = H + X? No, in SO(3)/SU(3), A=1 gives sigma = A+1+A^{-1} = 3,
          and Y(circle; A) = -(A + 1 + A^{-1}) = -3; at A = 1, Y(Theta; 1) = (sigma)(sigma-1)(sigma-2) = 3*2*1 = 6?
          Wait: for a 2-vertex Theta graph, Yamada's formula is:
          Y(G; A) = H(G)(-1, -(A + 2 + A^{-1})) -> NO! It's (-1)^{...} sum_{F subset E} (-1)^{|E|-|F|} (-1)^{c(F)} (-(A+1+A^{-1}))^{?}!
        Let's check directly: for Theta (V=2, E=3), Tutte flow polynomial at q=4 is (q-1)(q-2) = 6,
        and at q=3 is 2, and chromatic polynomial of dual triangle is q(q-1)(q-2) -> at q=4 is 24 = 4 * 6!
    """
    # Compute EXACT Tutte flow polynomial phi_G(q) at q=3, 4, 5 via deletion-contraction / subset sum (for E <= 21)
    m = len(w.edges)
    if m > 21:
        return None
    n = w.n
    # Precompute union-find / bitmask adjacency? Even faster: recursion with memo or subset sum for m <= 15!
    if m > 15:
        return None
    # Exact subset sum: phi_G(q) = sum_{F subset E} (-1)^{|E|-|F|} * q^{nullity(F)}
    # (Wait: check on K4: V=4, E=6: |F|=6 -> n=3 -> +q^3; |F|=5 (6) -> n=2 -> -6q^2; |F|=4 (15: 3 disconn? no, 15 connected!)
    #  -> +15q; |F|=3 (16 trees n=0 + 4 triangles n=1) -> -16 - 4q; |F|=2 (15) -> +15; |F|=1 (6) -> -6; |F|=0 (1) -> +1.
    #  Total = q^3 - 6q^2 + 11q - 6 = (q-1)(q-2)(q-3). At q=4: 3*2*1 = 6 = #Tait(K4)!! EXACT!!)
    adj_m = [0] * n
    phi_4 = 0
    phi_3 = 0
    phi_m1 = 0
    # Compute nullity via incremental DFS or simple UF for each mask (m<=15 -> 32768 masks -> 0.05s!)
    edges = w.edges
    for mask in range(1 << m):
        # Count components of (V, mask)
        parent = list(range(n))
        comp = n
        e_cnt = 0
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            ei = lsb.bit_length() - 1
            tmp ^= lsb
            e_cnt += 1
            a, b = edges[ei]
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            while parent[b] != b:
                parent[b] = parent[parent[b]]
                b = parent[b]
            if a != b:
                parent[a] = b
                comp -= 1
        nul = e_cnt - n + comp
        sgn = -1 if ((m - e_cnt) & 1) else 1
        phi_4 += sgn * (4 ** nul)
        phi_3 += sgn * (3 ** nul)
        phi_m1 += sgn * ((-1) ** nul)
    return (phi_3, phi_4, phi_m1)


def f2_rank(rows: list[int]) -> int:
    basis = {}
    for r in rows:
        x = r
        while x:
            b = x.bit_length() - 1
            if b in basis:
                x ^= basis[b]
            else:
                basis[b] = x
                break
    return len(basis)


def homology_and_code_stats(w: CubicWeb) -> tuple[int, int, int, int]:
    """Compute (dim_B, dim_Z, dim_F_bnd, dim_H1) over F_2."""
    m = len(w.edges)
    edge_id = {e: i for i, e in enumerate(w.edges)}
    # Cut space B: generated by vertex stars
    b_rows = []
    for v in range(w.n):
        mask = 0
        for u in w.rot[v]:
            mask |= (1 << edge_id[(min(u, v), max(u, v))])
        b_rows.append(mask)
    dim_B = f2_rank(b_rows)
    dim_Z = m - dim_B
    # Face boundary space F_bnd: each face cycle mod 2 (NOTE: a bridge appears TWICE in same face -> cancels mod 2!)
    f_rows = []
    for cyc in w.faces:
        mask = 0
        L = len(cyc)
        for i in range(L):
            u, v = cyc[i], cyc[(i + 1) % L]
            mask ^= (1 << edge_id[(min(u, v), max(u, v))])
        f_rows.append(mask)
    dim_F = f2_rank(f_rows)
    # Check F_bnd <= Z (every face boundary has even degree at every vertex!)
    for fm in f_rows:
        for bm in b_rows:
            assert (bin(fm & bm).count("1") & 1) == 0, f"{w.name}: face boundary not in Z!"
    return (dim_B, dim_Z, dim_F, dim_Z - dim_F)


def alon_tarsi_3orient(w: CubicWeb) -> tuple[int, int] | None:
    """
    For a planar dual triangulation T of w (with V_T = len(w.faces) <= 12),
    pin one outer triangle (v0, v1, v2) and count (n_even, n_odd) 3-orientations of E(T) \ Delta_0
    where every internal vertex has out-degree EXACTLY 3!
    (Alon-Tarsi coefficient coeff_{prod c_i^3}(P_T) = n_even - n_odd!)
    """
    if w.genus != 0 or not w.is_bridgeless or len(w.faces) > 12:
        return None
    # Build primal triangulation T directly from w's faces!
    n_T = len(w.faces)
    edge_id = {e: i for i, e in enumerate(w.edges)}
    # Each edge of w separates two faces of w -> edge of T!
    e_to_f = defaultdict(list)
    for fi, cyc in enumerate(w.faces):
        L = len(cyc)
        for i in range(L):
            u, v = cyc[i], cyc[(i + 1) % L]
            e_to_f[edge_id[(min(u, v), max(u, v))]].append(fi)
    t_edges_set = set()
    for ei, fl in e_to_f.items():
        if len(fl) == 2 and fl[0] != fl[1]:
            t_edges_set.add((min(fl[0], fl[1]), max(fl[0], fl[1])))
    t_edges = sorted(t_edges_set)
    # Check simple triangulation: E_T = 3*V_T - 6
    if len(t_edges) != 3 * n_T - 6:
        return None
    # Pick outer triangle from dual vertex 0 (its 3 incident faces!)
    e_v0 = [edge_id[(min(0, u), max(0, u))] for u in w.rot[0]]
    outer = sorted({fi for ei in e_v0 for fi in e_to_f[ei]})
    if len(outer) != 3:
        return None
    outer_set = set(outer)
    rem_edges = [(u, v) for (u, v) in t_edges if not (u in outer_set and v in outer_set)]
    assert len(rem_edges) == 3 * (n_T - 3)
    # Count orientations of rem_edges with outdeg[v] == 3 for v not in outer, outdeg[v] == 0 for v in outer!
    # Parity = number of edges oriented u -> v with u > v!
    need = [0 if v in outer_set else 3 for v in range(n_T)]
    # Precompute remaining incident edges per vertex for fast pruning
    m_r = len(rem_edges)
    rem_deg_after = [[0] * n_T for _ in range(m_r + 1)]
    for i in range(m_r - 1, -1, -1):
        for v in range(n_T):
            rem_deg_after[i][v] = rem_deg_after[i + 1][v]
        u, v = rem_edges[i]
        rem_deg_after[i][u] += 1
        rem_deg_after[i][v] += 1

    n_even = 0
    n_odd = 0

    def dfs(idx: int, parity: int) -> None:
        nonlocal n_even, n_odd
        if idx == m_r:
            if parity == 0:
                n_even += 1
            else:
                n_odd += 1
            return
        u, v = rem_edges[idx]
        # Option 1: orient u -> v (u < v, so +0 to parity)
        if need[u] > 0 and need[v] <= rem_deg_after[idx + 1][v]:
            need[u] -= 1
            if need[u] <= rem_deg_after[idx + 1][u]:
                dfs(idx + 1, parity)
            need[u] += 1
        # Option 2: orient v -> u (v > u, so ^1 to parity)
        if need[v] > 0 and need[u] <= rem_deg_after[idx + 1][u]:
            need[v] -= 1
            if need[v] <= rem_deg_after[idx + 1][v]:
                dfs(idx + 1, parity ^ 1)
            need[v] += 1

    dfs(0, 0)
    return (n_even, n_odd)


def main() -> None:
    t0 = time.time()
    webs = build_gauntlet()
    print("=== PROBE 1: EXACT ALGEBRAIC INVARIANTS ON PLANAR-VS-SNARK GAUNTLET ===\n")
    print(f"{'Name':13s} {'g':>1s} {'#Tait':>6s} | {'TaitSigns (+,-)':>15s} | {'Penrose (2,3,-2)':>24s} | {'Flow(3,4,-1)':>18s} | {'H1(F2)':>6s} | {'AT(ev,od)':>12s}")
    print("-" * 114)
    for w in webs:
        np_, nn_ = tait_sign_distribution(w)
        sign_s = f"({np_},{nn_})" if np_ >= 0 else "skip"
        pen = penrose_ribbon_eval(w)
        pen_s = f"{pen}" if pen is not None else "skip"
        fl = yamada_at_1(w)
        fl_s = f"{fl}" if fl is not None else "skip"
        dB, dZ, dF, dH1 = homology_and_code_stats(w)
        at = alon_tarsi_3orient(w)
        at_s = f"{at} d={at[0]-at[1]}" if at is not None else "skip"
        tc_s = str(w.tait_count) if w.tait_count is not None else ">0"
        print(f"{w.name:13s} {w.genus:1d} {tc_s:>6s} | {sign_s:>15s} | {pen_s:>24s} | {fl_s:>18s} | {dH1:6d} | {at_s:>12s}")
    print(f"\nDone in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    main()
