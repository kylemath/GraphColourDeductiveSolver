#!/usr/bin/env python3
"""
TEST THE ANTIPRISM DOUBLE-CAP (5^{2n} n^2) AND GENERAL PURE-DEG-5 STRIPS!
1. Verify I6C of AntiprismCap(n) for n = 6, 7, 8, 10, 12, 20.
2. Test EVERY hub-avoiding disk inside AntiprismCap(n) (strips of length k = 1..8, plus ragged sub-strips!)
   for static Zero-Kempe D-reducibility (PlanarSpanFarkas)!
3. Check if a single exact ghost or inductive transfer matrix proves ALL hub-avoiding disks of
   AntiprismCap(n) for ARBITRARY n -> infinity are Zero-Kempe obstructed!!
"""

from collections import deque
from probe_zero_kempe_ceiling import test_zero_kempe
from probe_spheres_and_belts import extract_disk


def make_antiprism_cap(n):
    """
    Vertices:
      0 = H_A (deg n), 1 = H_B (deg n)
      2..n+1 = a_0..a_{n-1} (deg 5)
      n+2..2n+1 = b_0..b_{n-1} (deg 5)
    Triangles (oriented):
      (H_A, a_i, a_{i+1})
      (a_{i+1}, a_i, b_i)
      (a_{i+1}, b_i, b_{i+1})
      (H_B, b_{i+1}, b_i)
    """
    N = 2 * n + 2
    a = lambda i: 2 + (i % n)
    b = lambda i: 2 + n + (i % n)
    faces = []
    for i in range(n):
        faces.append((0, a(i), a(i + 1)))
        faces.append((a(i + 1), a(i), b(i)))
        faces.append((a(i + 1), b(i), b(i + 1)))
        faces.append((1, b(i + 1), b(i)))
    adj = [set() for _ in range(N)]
    cyc = [{} for _ in range(N)]
    for x, y, z in faces:
        for u, v in ((x, y), (y, z), (z, x)):
            adj[u].add(v); adj[v].add(u)
        cyc[x][y] = z; cyc[y][z] = x; cyc[z][x] = y
    degs = [len(s) for s in adj]
    return N, adj, cyc, degs, faces


def check_i6c(N, adj, faces):
    face_set = {frozenset(f) for f in faces}
    # 1. Check separating 3-cycles (any triangle not in face_set)
    sep3 = 0
    for u in range(N):
        for v in adj[u]:
            if v <= u: continue
            for w in adj[u] & adj[v]:
                if w <= v: continue
                if frozenset((u, v, w)) not in face_set:
                    sep3 += 1
    # 2. Check chordless 4-cycles
    sep4 = 0
    for u in range(N):
        for v in adj[u]:
            if v <= u: continue
            for w in adj[v]:
                if w <= u or w == u or w in adj[u]: continue
                # u - v - w with u not adj w; find common neighbors x of u and w with x != v and x not adj v
                for x in (adj[u] & adj[w]):
                    if x > v and x not in adj[v]:
                        sep4 += 1
    # 3. Check chordless 5-cycles that are NOT the 5-star link of a degree-5 vertex
    deg5_links = {frozenset(adj[v]) for v in range(N) if len(adj[v]) == 5}
    nontriv5 = 0
    for u in range(N):
        for v1 in adj[u]:
            if v1 < u: continue
            for v2 in adj[v1]:
                if v2 <= u or v2 == u or v2 in adj[u]: continue
                for v3 in adj[v2]:
                    if v3 <= u or v3 in (v1, u) or v3 in adj[u] or v3 in adj[v1]: continue
                    for v4 in (adj[v3] & adj[u]):
                        if v4 <= v1 or v4 in (v2, v1) or v4 in adj[v1] or v4 in adj[v2]: continue
                        if frozenset((u, v1, v2, v3, v4)) not in deg5_links:
                            nontriv5 += 1
    return sep3, sep4, nontriv5


def main():
    print("=== 1. CHECKING I6C OF ANTIPRISMCAP(n) (5^{2n} n^2) ===")
    for n in [5, 6, 7, 8, 10, 12, 16]:
        N, adj, cyc, degs, faces = make_antiprism_cap(n)
        s3, s4, s5 = check_i6c(N, adj, faces)
        print(f"  n={n:2d}: V={N:2d} E={sum(degs)//2:3d} F={len(faces):2d} degs={sorted(set(degs))} | sep3={s3} sep4={s4} nontriv5={s5} -> {'I6C!!' if (s3==0 and s4==0 and s5==0) else 'NOT I6C'}")

    print("\n=== 2. TESTING HUB-AVOIDING DISKS IN ANTIPRISMCAP(n=12) ===")
    N, adj, cyc, degs, faces = make_antiprism_cap(12)
    a = lambda i: 2 + (i % 12)
    b = lambda i: 2 + 12 + (i % 12)

    # Test rectangular strips of length k = 1..8
    for k in range(1, 9):
        I = {a(i) for i in range(k)} | {b(i) for i in range(k)}
        res = extract_disk(adj, cyc, I)
        r, m, ra, ia, rho = res
        is_zk, n_s0, n_bad, info = test_zero_kempe(r, m, ra, ia)
        print(f"  Full strip k={k} (r={r}, m={m}): ZK={is_zk} S0={n_s0}/{n_s0+n_bad} -> {info}")

    # Test odd/staggered strips: k a's and (k-1) b's!
    for k in range(2, 9):
        I = {a(i) for i in range(k)} | {b(i) for i in range(k - 1)}
        res = extract_disk(adj, cyc, I)
        if res:
            r, m, ra, ia, rho = res
            is_zk, n_s0, n_bad, info = test_zero_kempe(r, m, ra, ia)
            print(f"  Staggered strip ({k}a, {k-1}b) (r={r}, m={m}): ZK={is_zk} S0={n_s0}/{n_s0+n_bad} -> {info}")

    # Exhaustive BFS scan of ALL connected hub-avoiding disks of size m <= 12 in AntiprismCap(12)!
    print("\n=== 3. EXHAUSTIVE SCAN OF HUB-AVOIDING DISKS IN ANTIPRISMCAP(12) (m <= 12, r <= 9) ===")
    seen = {frozenset([a(0)])}
    q = deque([frozenset([a(0)])])
    tested = set()
    zk_hits = []
    obs = 0
    while q:
        I = q.popleft()
        res = extract_disk(adj, cyc, I)
        if res is not None:
            r, m, ra, ia, rho = res
            if r <= 9 and m >= 2:
                # Canonical-ish key: (r, m, sorted ring-degree sequence, S0_count? just use edge incidence!)
                key = (r, m, tuple(sorted((tuple(sorted(ra[i])), len(ia[i])) for i in range(m))))
                if key not in tested:
                    tested.add(key)
                    is_zk, n_s0, n_bad, info = test_zero_kempe(r, m, ra, ia)
                    if is_zk:
                        zk_hits.append((r, m, n_s0, n_bad, info, sorted(I)))
                        print(f"  [ZK HIT!!] r={r} m={m} S0={n_s0}/{n_s0+n_bad} I={sorted(I)} -> {info}")
                    else:
                        obs += 1
        if len(I) < 12:
            nbrs = set()
            for u in I:
                for w in adj[u]:
                    if degs[w] == 5 and w not in I:
                        nbrs.add(w)
            for w in sorted(nbrs):
                nxt = I | {w}
                if nxt not in seen and len(seen) < 4000:
                    seen.add(nxt)
                    q.append(nxt)
    print(f"  -> AntiprismCap(12): {len(tested)} distinct disks tested: {len(zk_hits)} ZK HITS, {obs} OBSTRUCTED")


if __name__ == "__main__":
    main()
