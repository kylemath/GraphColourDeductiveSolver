#!/usr/bin/env python3
"""
100% independent, zero-optimization, textbook Python 3-cone D-reducibility verifier.
Explicitly checks ALL THREE Klein V_4 pairings theta in {1, 2, 3} with NO S_3 symmetry shortcut
and NO SWAR bit-packing, using direct vertex 4-colorings on the ring!
Used as a hostile second opinion on newly discovered r=10 m=8 Pure-D configurations!
"""
import networkx as nx
from itertools import product

def catalan_matchings(items):
    """Generate ALL non-crossing perfect matchings of an even-length list `items`."""
    if not items:
        yield ()
        return
    first = items[0]
    for i in range(1, len(items), 2):
        partner = items[i]
        left = items[1:i]
        right = items[i+1:]
        for ml in catalan_matchings(left):
            for mr in catalan_matchings(right):
                yield ((first, partner),) + ml + mr

def check_dred_textbook(r, m, edges, label):
    """Exact textbook 3-cone D-reducibility on ring 0..r-1 and interior r..r+m-1."""
    # Build adjacency
    adj = [set() for _ in range(r + m)]
    for i in range(r):
        j = (i + 1) % r
        adj[i].add(j); adj[j].add(i)
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)

    # 1. Enumerate all valid ring colorings with c[0] = 0 (fixing V_4 translation!)
    all_ring = set()
    def gen_ring(i, cur):
        if i == r:
            if cur[-1] != cur[0]:
                all_ring.add(tuple(cur))
            return
        for c in range(4):
            if c != cur[-1]:
                cur.append(c)
                gen_ring(i + 1, cur)
                cur.pop()
    gen_ring(1, [0])
    expected_ring = (3**r + 3 * ((-1)**r)) // 4
    assert len(all_ring) == expected_ring, (len(all_ring), expected_ring)

    # 2. Compute S0 = ring colorings extending to a proper 4-coloring of interior r..r+m-1
    # Order interior vertices greedily
    int_order = []
    rem_i = set(range(r, r + m))
    while rem_i:
        best = max(rem_i, key=lambda u: (len(adj[u] & set(int_order)), len(adj[u])))
        int_order.append(best)
        rem_i.remove(best)
    # Enumerate all interior colorings (with first interior vertex = 0, then shift to c[0]=0!)
    s0 = set()
    ring_order = sorted(range(r), key=lambda u: -len(adj[u]))
    full_order = int_order + ring_order
    prev_nbs = [[v for v in full_order[:k] if v in adj[full_order[k]]] for k in range(r + m)]
    col = [-1] * (r + m)
    def dfs_ext(k):
        if k == r + m:
            shift = col[0]
            s0.add(tuple(col[i] ^ shift for i in range(r)))
            return
        u = full_order[k]
        used = {col[v] for v in prev_nbs[k]}
        if k == 0:
            col[u] = 0
            dfs_ext(k + 1)
        else:
            for c in range(4):
                if c not in used:
                    col[u] = c
                    dfs_ext(k + 1)
    dfs_ext(0)

    U = all_ring - s0
    print(f"[{label}] r={r} m={m} |All|={len(all_ring)} |S0|={len(s0)} |U0|={len(U)}")

    # Precompute Catalan matchings by 2k
    cat_cache = {2*k: list(catalan_matchings(list(range(2*k)))) for k in range(r // 2 + 1)}

    # 3. Exact Kempe closure testing ALL THREE pairings theta in {1, 2, 3} EXPLICITLY!
    def is_theta_consistent(c_tup, theta, U_set):
        # Convert c_tup to edge diffs d[i] = c[i] ^ c[i+1]
        d = [c_tup[i] ^ c_tup[(i + 1) % r] for i in range(r)]
        P = [i for i in range(r) if d[i] != theta]
        assert len(P) % 2 == 0
        if not P:
            return True
        k = len(P) // 2
        # Check if there exists a Catalan matching M on P such that ALL 2^k chord-subset flips stay in U_set!
        for M in cat_cache[2 * k]:
            # Generate all 2^k switches by flipping subsets of chords in M
            chords = [(P[p], P[q]) for p, q in M]
            ok_M = True
            for mask in range(1, 1 << k):
                d2 = d[:]
                for j in range(k):
                    if (mask >> j) & 1:
                        e1, e2 = chords[j]
                        d2[e1] ^= theta
                        d2[e2] ^= theta
                # Reconstruct vertex coloring c2 with c2[0] = 0
                c2 = [0] * r
                for i in range(r - 1):
                    c2[i + 1] = c2[i] ^ d2[i]
                assert (c2[r - 1] ^ c2[0]) == d2[r - 1]
                if tuple(c2) not in U_set:
                    ok_M = False
                    break
            if ok_M:
                return True
        return False

    rounds = 0
    while U:
        rounds += 1
        new_U = set()
        for c_tup in U:
            # MUST be consistent for ALL THREE pairings theta in {1, 2, 3}!
            if (is_theta_consistent(c_tup, 1, U) and
                is_theta_consistent(c_tup, 2, U) and
                is_theta_consistent(c_tup, 3, U)):
                new_U.add(c_tup)
        print(f"  round {rounds}: |U| {len(U)} -> {len(new_U)}")
        if len(new_U) == len(U):
            break
        U = new_U
    print(f"  TEXTBOOK 3-CONE VERDICT [{label}]: D={'true' if len(U)==0 else 'false'} (rem={len(U)}, rounds={rounds})")
    return len(U) == 0

def extract_and_verify(tri_path, verts, label):
    lines = [l.strip() for l in open(tri_path) if l.strip()]
    V = int(lines[0])
    rot = [[int(x) for x in lines[i+1].split()[1:]] for i in range(V)]
    pos = [{v: i for i, v in enumerate(rot[u])} for u in range(V)]
    S = set(verts)
    bnd = []
    for u in S:
        du = len(rot[u])
        for i in range(du):
            a, b = rot[u][i], rot[u][(i+1)%du]
            if a not in S and b not in S:
                c = rot[a][(pos[a][b] - 1) % len(rot[a])]
                assert c not in S
                bnd.append((a, b))
    start = bnd[0]
    cur_x, cur_y = start
    ring_spokes = []
    while True:
        dy = len(rot[cur_y])
        idx = pos[cur_y][cur_x]
        spokes = []
        nxt = None
        for k in range(1, dy):
            w = rot[cur_y][(idx - k) % dy]
            if w in S: spokes.append(w)
            else: nxt = w; break
        ring_spokes.append(spokes)
        cur_x, cur_y = cur_y, nxt
        if (cur_x, cur_y) == start: break
    r = len(ring_spokes); m = len(verts)
    vmap = {v: r + i for i, v in enumerate(verts)}
    edges = set()
    for i in range(r):
        for u in ring_spokes[i]: edges.add((i, vmap[u]))
    for u in verts:
        for v in rot[u]:
            if v in S and vmap[u] < vmap[v]: edges.add((vmap[u], vmap[v]))
    return check_dred_textbook(r, m, sorted(edges), label)

if __name__ == "__main__":
    extract_and_verify('/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/ZERO_DEAD_SYM_G3_2_T.tri',
                       [0, 45, 123, 48, 31, 125, 153, 11], 'G3_2_T_r10_m8')
    extract_and_verify('/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/ZERO_DEAD_SYM_G5_0_T.tri',
                       [1, 81, 143, 97, 74, 63, 9, 119], 'G5_0_T_r10_m8')
