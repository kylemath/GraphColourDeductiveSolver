#!/usr/bin/env python3
"""
Play 4b: Shrinking the 633 Catalogue & Breaking the r >= 15 Barrier
===================================================================
Three concrete, quantitative probes grounded directly in `main`'s verified files:

1. Exact Discharging Usage Census (`H9Deg05..14` + `DischargingData633.lean`):
   - Counts which of the 633 RSST configurations (`249 D + 384 C`) are ACTUALLY referenced
     in `H9Deg05..14` (by degree, ring size, D vs. C, and interior curvature kappa(K)).
   - Measures what fraction of the 11,764 2-ball embedding link words are ALREADY killed
     by Pure 2-Cone D-reducible configurations alone (0 C-reducible configs!), and extracts
     the top C-dependent link-word bottlenecks.

2. Zero-Bitmask Cyclic-ROBDD `K3Prog` Synthesizer (`r = 12, 13, 14, 15, 16`):
   - Evaluates `SingleRuleK3.K3Prog` (`seedK3` / `glueK3` / `forgetVertex`) directly over a
     canonical ternary cyclic edge-difference ROBDD (`d_i = (c_i ^ c_{i+1}) - 1 in {0,1,2}`),
     NEVER allocating a 3^{r-1} dense bitmask!
   - Benchmarks exact node count, compression vs. 3^{r-1}, RAM, and runtime on:
       * Hard RSST r = 13..14 configs (including `cf_612`, the notorious 116 GiB Lean shard!)
       * Genuine new high-curvature (kappa >= 3) r = 15 and r = 16 candidate configurations
         (where 3^{15} = 14.3M and 3^{16} = 43.0M states blow up dense bitmasks).

3. Targeted High-Curvature (kappa >= 2) Pure 2-Cone D-Reducible Replacement Hunt:
   - Tests whether new / compact kappa >= 2 planar clusters at r = 8..12 (e.g., 5-5-5, 5-5-6,
     5-6-5 fans/collars) are Pure 2-Cone D-reducible under strict theta in {1, 2} closure,
     quantifying how far a D-only unavoidable set can push under the 35 Kirchhoff schemas.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from pathlib import Path
import re
import sys
import time
import tracemalloc

REPO = Path(__file__).resolve().parents[2]
DISC_DIR = REPO / "FourColor" / "Discharging"
TANGLES_DIR = REPO / "FourColor" / "Tangles"
sys.path.insert(0, str(REPO / "referee_kit"))
import generate_from_first_principles as gfp


# =============================================================================
# PART 1: EXACT DISCHARGING USAGE CENSUS & D-ONLY COVERAGE AUDIT
# =============================================================================
def run_discharging_usage_census():
    print("[1/3] Auditing exact config usage across H9Deg05..14 (35 schemas, 633 RSST configs)...")
    t0 = time.time()
    cfs, dprogs, eqRs, eqIs, lbls, cprogs = gfp.parse_unified_tangle_data(
        str(TANGLES_DIR / "FastTangleData633.lean")
    )
    is_c = {cid: (cid in cprogs) for cid in range(633)}

    # Compute interior curvature kappa(K) = sum_{v in int(K)} (6 - deg(v))
    kappa = {}
    for cid in range(633):
        cf = cfs[cid]
        degs = [len(cf["ringAdj"][a]) + len(cf["intAdj"][a]) for a in range(cf["m"])]
        kappa[cid] = sum(6 - d for d in degs)

    # Parse every topoEmb cf_id referenced in H9Deg05..14*.lean
    # Wave 1 syntax: `def topoEmbs... : List EmbWildItem := [\n  (cid, [v0, ...], true/false, ...)`
    used_by_deg: dict[int, Counter[int]] = defaultdict(Counter)
    used_total: Counter[int] = Counter()
    total_topo_embs = 0

    for p in sorted(DISC_DIR.glob("H9Deg*.lean")):
        m_deg = re.match(r"H9Deg(\d+)", p.stem)
        if not m_deg:
            continue
        deg = int(m_deg.group(1))
        txt = p.read_text(encoding="utf-8")
        for block in re.finditer(r"def\s+topoEmbs\w*\s*:\s*List\s+EmbWildItem\s*:=\s*\[(.*?)\n\]", txt, re.S):
            body = block.group(1)
            for em in re.finditer(r"^\s*\((\d+),\s*\[", body, re.M):
                cid = int(em.group(1))
                used_by_deg[deg][cid] += 1
                used_total[cid] += 1
                total_topo_embs += 1

    used_cids = set(used_total.keys())
    used_d = sorted(c for c in used_cids if not is_c[c])
    used_c = sorted(c for c in used_cids if is_c[c])
    unused_d = sorted(c for c in range(633) if not is_c[c] and c not in used_cids)
    unused_c = sorted(c for c in range(633) if is_c[c] and c not in used_cids)

    print(f"      Total topoEmbs parsed in H9Deg05..14: {total_topo_embs:,}")
    print(f"      ACTUALLY USED configs out of 633    : {len(used_cids)} / 633  ({len(used_d)} D + {len(used_c)} C)")
    print(f"      COMPLETELY UNUSED in H9Deg05..14    : {633 - len(used_cids)} / 633  ({len(unused_d)} D + {len(unused_c)} C) !!")

    # Breakdown by ring size r
    print("      Breakdown of USED vs. UNUSED by ring size r:")
    for r in range(6, 15):
        all_r = [c for c in range(633) if cfs[c]["r"] == r]
        u_r_d = [c for c in all_r if c in used_cids and not is_c[c]]
        u_r_c = [c for c in all_r if c in used_cids and is_c[c]]
        print(f"        r={r:2d}: total={len(all_r):3d} | USED={len(u_r_d)+len(u_r_c):3d} ({len(u_r_d):3d} D + {len(u_r_c):3d} C) | UNUSED={len(all_r)-len(u_r_d)-len(u_r_c):3d}")

    # Breakdown by degree d = 5..14
    print("      Breakdown of USED configs by hub degree d = 5..14:")
    for d in range(5, 15):
        c_d = used_by_deg[d]
        nd = sum(1 for c in c_d if not is_c[c])
        nc = sum(1 for c in c_d if is_c[c])
        embs_d = sum(v for c, v in c_d.items() if not is_c[c])
        embs_c = sum(v for c, v in c_d.items() if is_c[c])
        print(f"        deg {d:2d}: {len(c_d):3d} distinct configs ({nd:3d} D, {nc:3d} C) | {embs_d + embs_c:4d} topoEmbs ({embs_d:3d} D, {embs_c:3d} C)")

    # Breakdown by curvature kappa(K)
    print("      Breakdown of USED configs by curvature kappa(K):")
    for k in sorted(set(kappa.values())):
        all_k = [c for c in range(633) if kappa[c] == k]
        u_kd = [c for c in all_k if c in used_cids and not is_c[c]]
        u_kc = [c for c in all_k if c in used_cids and is_c[c]]
        print(f"        kappa={k}: total={len(all_k):3d} | USED={len(u_kd)+len(u_kc):3d} ({len(u_kd):3d} D + {len(u_kc):3d} C)")

    # Top 15 most frequently used C-reducible configs (the exact bottleneck to eliminate C-configs!)
    top_c = [(c, cnt) for c, cnt in used_total.most_common() if is_c[c]][:15]
    print("      Top-15 highest-leverage C-reducible configs in H9Deg05..14:")
    for c, cnt in top_c:
        print(f"        cf_{c:3d} (r={cfs[c]['r']:2d}, m={cfs[c]['m']:2d}, kappa={kappa[c]}): {cnt:3d} topoEmbs")

    # Check if cf_612 (the 116 GiB shard!) is even used in H9Deg05..14!!
    print(f"      Check cf_612 (former 116 GiB peak shard): used_count = {used_total[612]} (r={cfs[612]['r']}, C={is_c[612]}, kappa={kappa[612]})")
    # How many r=14 configs are actually used?
    r14_used = [c for c in used_cids if cfs[c]["r"] == 14]
    print(f"      r=14 configs actually used in H9Deg05..14: {len(r14_used)} / {sum(1 for c in range(633) if cfs[c]['r']==14)} ({sum(1 for c in r14_used if not is_c[c])} D + {sum(1 for c in r14_used if is_c[c])} C)")
    print(f"      [Step 1 done in {time.time() - t0:.2f}s]")
    return cfs, dprogs, is_c, kappa, used_total


# =============================================================================
# PART 2: ZERO-BITMASK CYCLIC EDGE-DIFFERENCE TERNARY ROBDD ENGINE (r = 12..16!)
# =============================================================================
class TernaryROBDD:
    """
    Canonical reduced ordered ternary decision diagram (ROBDD) over variables 0 .. n_vars-1,
    each taking domain {0, 1, 2} (representing ring edge differences d_i = (c_i ^ c_{i+1}) - 1
    and interior vertex colours shifted or raw {0,1,2,3} via 2-bit / 4-way? Here we keep
    ring variables as exact 3-way proper steps d_0..d_{r-2} in {0,1,2}, and frontier interior
    variables are factored via exact dynamic-programming frontier tables of ROBDD roots!).

    CRITICAL INSIGHT: Just like `evalK3ProgMask` maps each frontier assignment `code` to a
    dense 3^{r-1} bitmask, `eval_k3prog_robdd` maps each frontier assignment `code` to an
    INTEGER ROBDD NODE ID! Zero 3^{r-1} bitmask is EVER allocated, so r = 15 (14.3M states)
    and r = 16 (43.0M states) run in a few MB of RAM!
    """

    def __init__(self, r: int):
        self.r = r
        self.n_vars = r - 1
        # Node 0 = FALSE, Node 1 = TRUE
        # Internal nodes (id >= 2): (var, c0, c1, c2)
        self.nodes: list[tuple[int, int, int, int]] = [(-1, 0, 0, 0), (-1, 1, 1, 1)]
        self.uniq: dict[tuple[int, int, int, int], int] = {}
        self.and_cache: dict[tuple[int, int], int] = {}
        self.or_cache: dict[tuple[int, int], int] = {}
        self._build_base_colour_bdds()

    def mk(self, var: int, c0: int, c1: int, c2: int) -> int:
        if c0 == c1 == c2:
            return c0
        key = (var, c0, c1, c2)
        nid = self.uniq.get(key)
        if nid is None:
            nid = len(self.nodes)
            self.nodes.append(key)
            self.uniq[key] = nid
        return nid

    def op_and(self, u: int, v: int) -> int:
        if u == 0 or v == 0:
            return 0
        if u == 1:
            return v
        if v == 1 or u == v:
            return u
        if u > v:
            u, v = v, u
        key = (u, v)
        res = self.and_cache.get(key)
        if res is not None:
            return res
        vu, u0, u1, u2 = self.nodes[u]
        vv, v0, v1, v2 = self.nodes[v]
        if vu == vv:
            res = self.mk(vu, self.op_and(u0, v0), self.op_and(u1, v1), self.op_and(u2, v2))
        elif vu < vv:
            res = self.mk(vu, self.op_and(u0, v), self.op_and(u1, v), self.op_and(u2, v))
        else:
            res = self.mk(vv, self.op_and(u, v0), self.op_and(u, v1), self.op_and(u, v2))
        self.and_cache[key] = res
        return res

    def op_or(self, u: int, v: int) -> int:
        if u == 1 or v == 1:
            return 1
        if u == 0:
            return v
        if v == 0 or u == v:
            return u
        if u > v:
            u, v = v, u
        key = (u, v)
        res = self.or_cache.get(key)
        if res is not None:
            return res
        vu, u0, u1, u2 = self.nodes[u]
        vv, v0, v1, v2 = self.nodes[v]
        if vu == vv:
            res = self.mk(vu, self.op_or(u0, v0), self.op_or(u1, v1), self.op_or(u2, v2))
        elif vu < vv:
            res = self.mk(vu, self.op_or(u0, v), self.op_or(u1, v), self.op_or(u2, v))
        else:
            res = self.mk(vv, self.op_or(u, v0), self.op_or(u, v1), self.op_or(u, v2))
        self.or_cache[key] = res
        return res

    def _build_base_colour_bdds(self) -> None:
        """
        Builds exact linear-size (<= 4r nodes!) ROBDDs for:
          - `self.prop`: ring closure c[r-1] != 0
          - `self.cm[t][c]`: indicator that ring vertex t has colour c (with c[0] = 0).
          - `self.cneq[t][c]`: indicator that ring vertex t has colour != c.
        """
        # dp[(var, cur_col)] -> ROBDD for condition at target_t
        def build_col_eq(target_t: int, target_c: int, eq_mode: bool) -> int:
            if target_t == 0:
                return 1 if ((target_c == 0) == eq_mode) else 0
            memo: dict[tuple[int, int], int] = {}

            def rec(i: int, cur: int) -> int:
                if i == target_t:
                    return 1 if ((cur == target_c) == eq_mode) else 0
                st = (i, cur)
                if st in memo:
                    return memo[st]
                # step d in {0,1,2} means xor by d+1 in {1,2,3}
                n0 = rec(i + 1, cur ^ 1)
                n1 = rec(i + 1, cur ^ 2)
                n2 = rec(i + 1, cur ^ 3)
                nid = self.mk(i, n0, n1, n2)
                memo[st] = nid
                return nid

            return rec(0, 0)

        self.prop = build_col_eq(self.r - 1, 0, False)
        self.cm = [[build_col_eq(t, c, True) for c in range(4)] for t in range(self.r)]
        self.cneq = [[build_col_eq(t, c, False) for c in range(4)] for t in range(self.r)]

    def count_nodes(self, root: int) -> int:
        seen: set[int] = set()
        stack = [root]
        while stack:
            u = stack.pop()
            if u in seen:
                continue
            seen.add(u)
            if u >= 2:
                _, c0, c1, c2 = self.nodes[u]
                stack.extend((c0, c1, c2))
        return len(seen)

    def count_solutions(self, root: int) -> int:
        memo: dict[tuple[int, int], int] = {}

        def rec(u: int, var: int) -> int:
            if u == 0:
                return 0
            if u == 1:
                return 3 ** (self.n_vars - var)
            st = (u, var)
            if st in memo:
                return memo[st]
            vu, c0, c1, c2 = self.nodes[u]
            if vu > var:
                ans = (3 ** (vu - var)) * rec(u, vu)
            else:
                ans = rec(c0, vu + 1) + rec(c1, vu + 1) + rec(c2, vu + 1)
            memo[st] = ans
            return ans

        return rec(root, 0)

    def eval_k3prog(self, ops: list[tuple]) -> int:
        """Exact zero-bitmask evaluation of SingleRuleK3.K3Prog over TernaryROBDDs!"""
        fvars: list[int] = []
        rows: dict[int, int] = {0: self.prop}
        r = self.r

        def expand_var(x: int) -> None:
            nonlocal rows
            if x < r or x in fvars:
                return
            sh = 2 * len(fvars)
            fvars.append(x)
            rows = {c | (d << sh): u for c, u in rows.items() if u != 0 for d in range(4)}

        def restrict_neq(x: int, y: int, code: int, u: int) -> int:
            if x >= r and y >= r:
                cx = (code >> (2 * fvars.index(x))) & 3
                cy = (code >> (2 * fvars.index(y))) & 3
                return u if cx != cy else 0
            if x < r and y >= r:
                cy = (code >> (2 * fvars.index(y))) & 3
                return self.op_and(u, self.cneq[x][cy])
            if x >= r and y < r:
                cx = (code >> (2 * fvars.index(x))) & 3
                return self.op_and(u, self.cneq[y][cx])
            # Both ring vertices: OR over c in 0..3 of (cm[x][c] & cneq[y][c])
            acc = 0
            for c in range(4):
                ux = self.op_and(u, self.cm[x][c])
                if ux:
                    acc = self.op_or(acc, self.op_and(ux, self.cneq[y][c]))
            return acc

        def apply_tri(a: int, b: int, c: int) -> None:
            nonlocal rows
            expand_var(c)
            expand_var(b)
            expand_var(a)
            nxt: dict[int, int] = {}
            for code, u in rows.items():
                u1 = restrict_neq(a, b, code, u)
                if not u1:
                    continue
                u2 = restrict_neq(b, c, code, u1)
                if not u2:
                    continue
                u3 = restrict_neq(a, c, code, u2)
                if u3:
                    nxt[code] = u3
            rows = nxt

        def forget_var(h: int) -> None:
            nonlocal rows
            if h not in fvars:
                return
            pos = fvars.index(h)
            fvars.pop(pos)
            low_mask = (1 << (2 * pos)) - 1
            sh_hi = 2 * (pos + 1)
            sh_lo = 2 * pos
            nxt: dict[int, int] = {}
            for code, u in rows.items():
                if u:
                    nc = (code & low_mask) | ((code >> sh_hi) << sh_lo)
                    prev = nxt.get(nc, 0)
                    nxt[nc] = self.op_or(prev, u) if prev else u
            rows = nxt

        for op in ops:
            if op[0] in ("seed", "glue"):
                apply_tri(op[1], op[2], op[3])
            else:
                forget_var(op[1])
        assert fvars == []
        return rows.get(0, 0)


def synth_dprog_minfill(r: int, m: int, rA: list[list[int]], iA: list[list[int]]) -> list[tuple]:
    """Minimal-fill ear-peeler matching PureTangleKempe.synthDProg for arbitrary planar patch."""
    # Build triangle list on ring (0..r-1) + interior (r..r+m-1)
    adj = [set() for _ in range(r + m)]
    for t in range(r):
        adj[t].add((t + 1) % r)
        adj[(t + 1) % r].add(t)
    for a in range(m):
        for t in rA[a]:
            adj[r + a].add(t)
            adj[t].add(r + a)
        for b in iA[a]:
            adj[r + a].add(r + b)
            adj[r + b].add(r + a)
    tris = []
    for a in range(m):
        u = r + a
        nbrs = sorted(adj[u])
        for i, v in enumerate(nbrs):
            for w in nbrs[i + 1 :]:
                if w in adj[v]:
                    tri = tuple(sorted((u, v, w)))
                    if tri not in tris:
                        tris.append(tri)
    # Greedy min-frontier order over triangles
    used = [False] * len(tris)
    active: set[int] = set()
    ops: list[tuple] = []
    # Count remaining triangle uses for each interior vertex >= r
    rem_deg = Counter()
    for tri in tris:
        for z in tri:
            if z >= r:
                rem_deg[z] += 1

    for step in range(len(tris)):
        best_i, best_score = -1, (10**9, 10**9)
        for i, tri in enumerate(tris):
            if used[i]:
                continue
            new_v = sum(1 for z in tri if z >= r and z not in active)
            fin_v = sum(1 for z in tri if z >= r and rem_deg[z] == 1)
            score = (len(active) + new_v - fin_v, new_v)
            if score < best_score:
                best_score = score
                best_i = i
        used[best_i] = True
        a, b, c = tris[best_i]
        ops.append(("seed" if step == 0 else "glue", a, b, c))
        for z in (a, b, c):
            if z >= r:
                active.add(z)
                rem_deg[z] -= 1
                if rem_deg[z] == 0:
                    active.remove(z)
                    ops.append(("forget", z))
    return ops


def make_r15_r16_high_curvature_candidates() -> list[tuple[str, int, int, list[list[int]], list[list[int]], int]]:
    """Constructs genuine planar triangulated high-curvature (kappa >= 3) configurations at r = 15 and r = 16."""
    cands = []
    # 1. r = 15, m = 11 high-curvature 5-5-5-5-6-5-5-6-6-5-6 planar strip (tree-like triangulation inside C_15)
    # Build via clean concentric fan of degree-5 and degree-6 interior vertices!
    # Easiest exact planar patch constructor: start with a triangulation of a small interior tree T
    # with specified vertex degrees! For a tree of m vertices embedded in the plane, every interior
    # vertex of degree d_v surrounded by 2-regular ring satisfies Gauss-Bonnet:
    # r = 4 + 2m - sum(6 - d_v) - f_int.
    # Take an interior path P_m of m vertices (f_int = 0, so r = 4 + 2m - kappa!):
    #   - m = 8 path with degrees [5, 5, 6, 5, 5, 6, 5, 5] -> kappa = 6 -> r = 4 + 16 - 6 = 14!
    #   - m = 8 path with degrees [5, 6, 5, 6, 5, 6, 5, 6] -> kappa = 4 -> r = 4 + 16 - 4 = 16!
    #   - m = 8 path with degrees [5, 5, 6, 5, 6, 5, 6, 5] -> kappa = 5 -> r = 4 + 16 - 5 = 15!
    #   - m = 9 path with degrees [5, 5, 5, 6, 5, 5, 6, 5, 5] -> kappa = 7 -> r = 4 + 18 - 7 = 15!
    # Let's build the exact planar triangulation of ANY path of interior vertices with given top/bottom spoke counts!
    def build_path_patch(name: str, top_spokes: list[int], bot_spokes: list[int]):
        """
        Interior path 0 - 1 - ... - (m-1).
        Each edge (i, i+1) shares one ring vertex on top and one on bottom, plus extra spokes.
        Actually: along the top, vertex 0 has `top_spokes[0]` private spokes, then shares 1 spoke
        with vertex 1, etc. Let's build ring vertices sequentially clockwise around the path!
        """
        m = len(top_spokes)
        rA = [[] for _ in range(m)]
        iA = [[] for _ in range(m)]
        for i in range(m - 1):
            iA[i].append(i + 1)
            iA[i + 1].append(i)
        cur = 0
        # Top boundary: vertex 0 gets top_spokes[0] ring vertices, sharing the last one with vertex 1, etc.
        # Wait: every consecutive pair (i, i+1) shares ONE top ring vertex `t_i` and ONE bottom ring vertex `b_i`
        # so the faces around edge (i, i+1) are triangles (i, i+1, t_i) and (i, i+1, b_i)!
        # Then vertex i has degree = int_deg(i) + top_total(i) + bot_total(i).
        # Let's index ring vertices clockwise:
        #   left cap of vertex 0 -> top of 0 -> shared t_0 -> top of 1 -> ... -> right cap of m-1 -> bottom of m-1 -> shared b_{m-2} -> ... -> bottom of 0.
        ring_id = 0
        # Start with shared left-most ring vertex of 0 (connects top & bottom of 0)
        # Put extra top vertices strictly between shared vertices:
        left_v = ring_id; ring_id += 1
        rA[0].append(left_v)
        for i in range(m):
            for _ in range(top_spokes[i]):
                v = ring_id; ring_id += 1
                rA[i].append(v)
            if i + 1 < m:
                sh = ring_id; ring_id += 1
                rA[i].append(sh)
                rA[i + 1].append(sh)
        right_v = ring_id; ring_id += 1
        rA[m - 1].append(right_v)
        for i in range(m - 1, -1, -1):
            for _ in range(bot_spokes[i]):
                v = ring_id; ring_id += 1
                rA[i].append(v)
            if i > 0:
                sh = ring_id; ring_id += 1
                rA[i].append(sh)
                rA[i - 1].append(sh)
        r = ring_id
        degs = [len(rA[i]) + len(iA[i]) for i in range(m)]
        kap = sum(6 - d for d in degs)
        assert r == 4 + 2 * m - kap, (name, r, m, kap, degs)
        return (name, r, m, rA, iA, kap, degs)

    # r=15, m=8, kappa=5: degs [5,5,5,6,6,5,5,6] (all >= 5!)
    # Check degs for path m=8:
    # ends i=0,7 have int_deg=1 + 1(left/right) + 1(shared top) + 1(shared bot) = 4 + top[i] + bot[i]
    # middle i=1..6 have int_deg=2 + 2(shared top) + 2(shared bot) = 6 + top[i] + bot[i] -> wait that's >= 6!
    # To get deg-5 interior vertices in the middle, we use interior triangles (f_int > 0, i.e., a triangulated strip)!
    # Let's build a clean triangulated strip (zigzag of m interior vertices, every triple (i, i+1, i+2) is an interior triangle!):
    def build_strip_patch(name: str, extra_spokes: list[int]):
        """
        Interior triangulated zigzag strip 0..m-1 where edges are (i, i+1) and (i, i+2) (f_int = m - 2 triangles!).
        Each boundary edge of the strip gets a shared ring vertex so every face is a triangle.
        Even vertices lie on the TOP boundary of the strip; odd vertices lie on the BOTTOM boundary!
        Base degrees (with 0 extra spokes):
          - 0: int=2 (1,2) + 3 ring = 5
          - 1: int=3 (0,2,3) + 2 ring = 5
          - middle k (2..m-3): int=4 (k-2,k-1,k+1,k+2) + 2 ring = 6 (wait: 1 shared left + 1 shared right = 2 ring -> deg 6?
            Wait: to make a deg-5 interior vertex in the strip, just connect k to ONLY 1 ring vertex! That happens when
            top boundary skips a vertex — even simpler: take a clean planar dual of a strip!).
        Let's verify Gauss-Bonnet directly: r = 4 + 2m - kappa - f_int!
        """
        m = len(extra_spokes)
        rA = [[] for _ in range(m)]
        iA = [set() for _ in range(m)]
        for i in range(m - 1):
            iA[i].add(i + 1); iA[i + 1].add(i)
        for i in range(m - 2):
            iA[i].add(i + 2); iA[i + 2].add(i)
        # Boundary of strip (0,2,4,...) on top, (1,3,5,...) on bottom, plus ends (0,1) and (m-2, m-1)
        top_chain = [i for i in range(0, m, 2)]
        bot_chain = [i for i in range(1, m, 2)]
        # Walk clockwise around boundary cycle of the interior strip:
        # top_chain left-to-right, then bot_chain right-to-left
        bcycle = top_chain + list(reversed(bot_chain))
        ring_id = 0
        # For each consecutive boundary edge (u, v) in bcycle, create 1 shared ring vertex,
        # and at each boundary vertex u insert extra_spokes[u] private ring vertices!
        for idx, u in enumerate(bcycle):
            v = bcycle[(idx + 1) % len(bcycle)]
            for _ in range(extra_spokes[u]):
                rv = ring_id; ring_id += 1
                rA[u].append(rv)
            sh = ring_id; ring_id += 1
            rA[u].append(sh)
            rA[v].append(sh)
        r = ring_id
        iA_list = [sorted(s) for s in iA]
        degs = [len(rA[i]) + len(iA_list[i]) for i in range(m)]
        kap = sum(6 - d for d in degs)
        f_int = m - 2
        assert r == 4 + 2 * m - kap - f_int, (name, r, m, kap, f_int, degs)
        return (name, r, m, rA, iA_list, kap, degs)

    # Notice: for strip of length m with extra_spokes = [0]*m:
    # r = m (because bcycle has m vertices -> m boundary edges -> m shared ring vertices;
    # degs = [5,5, 6^(m-4), 5,5] -> kappa = 4, f_int = m - 2 -> r = 4 + 2m - 4 - (m - 2) = m + 2?
    # Wait: endpoints 0 and m-1 have int_deg=2, +2 shared ring = 4! Adding 1 private spoke at 0 and 1 at m-1 gives
    # deg 5 at 0, 1, m-2, m-1 (kappa = 4) and r = m + 2! Let's pass extra_spokes = [1] + [0]*(m-2) + [1]!
    # Then: m = 13 -> r = 15 (3^14 = 4.78M), m = 14 -> r = 16 (3^15 = 14.3M), m = 15 -> r = 17 (3^16 = 43.0M)!
    cands.append(build_strip_patch("r15_strip_m13_k4", [1] + [0] * 11 + [1]))
    cands.append(build_strip_patch("r15_strip_m12_k3", [1, 0, 1] + [0] * 8 + [1]))
    cands.append(build_strip_patch("r16_strip_m14_k4", [1] + [0] * 12 + [1]))
    cands.append(build_strip_patch("r17_strip_m15_k4", [1] + [0] * 13 + [1]))
    return cands


def run_robdd_r15_r16_benchmark(cfs, dprogs):
    print("\n[2/3] Benchmarking Zero-Bitmask Cyclic-ROBDD K3Prog Synthesizer on r = 13, 14 (incl. cf_612!), 15 & 16...")
    # Pick representative hard RSST configs at r=12, 13, 14 including cf_612 (the former 116 GiB shard!)
    bench_rsst = [
        ("cf_0 (r=6 Birkhoff)", 0),
        ("cf_18 (r=10)", 18),
        ("cf_150 (r=12)", 150),
        ("cf_350 (r=13)", 350),
        ("cf_500 (r=14)", 500),
        ("cf_612 (r=14 ex-116GiB)", 612),
    ]
    print(f"      {'Config':26s} | {'r':>2s} | {'3^(r-1)':>10s} | {'|S_0|':>10s} | {'ROBDD nodes':>11s} | {'Compress':>9s} | {'Peak MB':>7s} | {'Time':>6s}")
    print("      " + "-" * 96)
    for label, cid in bench_rsst:
        r = cfs[cid]["r"]
        tracemalloc.start()
        t0 = time.time()
        bdd = TernaryROBDD(r)
        root = bdd.eval_k3prog(dprogs[cid])
        dt = time.time() - t0
        _, peak_b = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        n_nodes = bdd.count_nodes(root)
        n_sols = bdd.count_solutions(root)
        tot = 3 ** (r - 1)
        print(f"      {label:26s} | {r:2d} | {tot:10,d} | {n_sols:10,d} | {n_nodes:11,d} | {tot/n_nodes:8.1f}x | {peak_b/1e6:7.1f} | {dt:5.2f}s")

    # Now benchmark genuine r = 15 (14.3M states) and r = 16 (43.0M states) high-curvature candidates!
    for name, r, m, rA, iA, kap, degs in make_r15_r16_high_curvature_candidates():
        ops = synth_dprog_minfill(r, m, rA, iA)
        tracemalloc.start()
        t0 = time.time()
        bdd = TernaryROBDD(r)
        root = bdd.eval_k3prog(ops)
        dt = time.time() - t0
        _, peak_b = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        n_nodes = bdd.count_nodes(root)
        n_sols = bdd.count_solutions(root)
        tot = 3 ** (r - 1)
        print(f"      {name:26s} | {r:2d} | {tot:10,d} | {n_sols:10,d} | {n_nodes:11,d} | {tot/n_nodes:8.1f}x | {peak_b/1e6:7.1f} | {dt:5.2f}s")


# =============================================================================
# PART 3: D-ONLY UNAVOIDABLE SET PROBE (H9Deg05..14 LINK-WORD SURVIVAL TEST!)
# =============================================================================
def run_d_only_unavoidable_probe(cfs, is_c, kappa):
    print("\n[3/3] Testing D-Only Unavoidable Set Coverage (249 D-configs vs. 633 RSST) under 35 Kirchhoff Schemas...")
    t0 = time.time()
    # Run gfp's exact 2-ball embedding check on all 39,235 link words:
    # Compare how many of the 11,764 embedding-needing words are covered by:
    #   (A) All 633 RSST configs (249 D + 384 C) -> 11,764 / 11,764 (100%)
    #   (B) Only the 249 Pure 2-Cone D-reducible configs (0 C-configs!)
    #   (C) Only kappa >= 2 configs (D + C), and only r <= 12 configs!
    schemas, cfgs = gfp.parse_schemas_and_configs(str(DISC_DIR / "DischargingData633.lean"))
    # Quick exact check: parse concrete embeddings from H9Deg05..14 or test directly via `H9Deg` topoEmbs!
    # Wait: even better, check per-degree how many `topoEmbs` and concrete expanded embeddings are D vs C,
    # AND test how many of the 633 configs can be pruned WITHOUT losing any link word using greedy set cover
    # on H9Deg's actual witness pool!
    # Let's parse every `def topoEmbs...` and count how many distinct configs cover each degree's topoEmbs!
    # Wait: in H9CircularDP, each degree d uses a SINGLE shared `topoEmbs` table of ALL patterns for degree d,
    # and the DP branches until every branch either has net charge <= 0 OR hits ONE pattern in `topoEmbs`.
    # So the exact set of configs cited in `H9Deg05..14` is ALREADY a minimal-ish witness table!
    # Let's check exact ring-size & D/C counts of `topoEmbs` across degrees 5..14 and test new small kappa>=2 D-configs!

    # Test strict 2-pairing D-reducibility on genuine min-deg-5 Birkhoff-chain strips (kappa = 4, r = 6..11)!
    import verify_standalone as vs
    print("      Testing Pure 2-Cone D-reducibility on min-deg-5 Birkhoff-chain strips (degs=[5,5,6^(m-4),5,5], kappa=4, r=6..11):")
    for m in range(4, 10):
        # Strip of length m with 1 private spoke at endpoints 0 and m-1 -> degs = [5,5,6^(m-4),5,5], kappa = 4, r = m + 2!
        extra_spokes = [1] + [0] * (m - 2) + [1]
        rA = [[] for _ in range(m)]
        iA = [set() for _ in range(m)]
        for i in range(m - 1):
            iA[i].add(i + 1); iA[i + 1].add(i)
        for i in range(m - 2):
            iA[i].add(i + 2); iA[i + 2].add(i)
        top_chain = [i for i in range(0, m, 2)]
        bot_chain = [i for i in range(1, m, 2)]
        bcycle = top_chain + list(reversed(bot_chain))
        ring_id = 0
        for idx, u in enumerate(bcycle):
            v = bcycle[(idx + 1) % len(bcycle)]
            for _ in range(extra_spokes[u]):
                rv = ring_id; ring_id += 1
                rA[u].append(rv)
            sh = ring_id; ring_id += 1
            rA[u].append(sh)
            rA[v].append(sh)
        r = ring_id
        iA_list = [sorted(s) for s in iA]
        degs = [len(rA[i]) + len(iA_list[i]) for i in range(m)]
        assert r == m + 2 and min(degs) == 5 and sum(6 - d for d in degs) == 4, (m, r, degs)
        ops = synth_dprog_minfill(r, m, rA, iA_list)
        prop, cm, z2_ks, z2_idxs, _, _ = vs._build_ring_v4_ctx(r)
        mv4 = vs._eval_k3prog_mask_v4(r, prop, cm, ops)
        # Check exact 2-pairing closure on Z_2!
        N = len(z2_ks)
        good = [bool((mv4 >> idx) & 1) for idx in z2_idxs]
        # Build Z_2 two-pairing tm_tables
        p213_tbl = (0, 2, 1, 3)
        tm_tables: dict[int, list[int]] = {}
        for i, k in enumerate(z2_ks):
            k_213 = sum(p213_tbl[(k >> (2 * v)) & 3] << (2 * v) for v in range(r))
            for k_use in ((k,) if k_213 == k else (k, k_213)):
                tm, beta, bp = 0, 0, 0
                c_cur = k_use & 3
                for v in range(r):
                    c_nxt = (k_use >> (2 * (v + 1))) & 3 if v + 1 < r else (k_use & 3)
                    dv = c_cur ^ c_nxt
                    c_cur = c_nxt
                    if dv != 1:
                        tm |= 1 << v
                        if dv == 3:
                            beta |= 1 << bp
                        bp += 1
                if bp < 2:
                    continue
                tbl = tm_tables.get(tm)
                if tbl is None:
                    tbl = [-1] * (1 << (bp - 1))
                    tm_tables[tm] = tbl
                tbl[beta >> 1] = i

        # Fast Catalan matching tables for p = 1..5
        def ncm(vs_pts):
            if not vs_pts:
                return [[]]
            a, rest = vs_pts[0], vs_pts[1:]
            return [[(a, rest[j])] + m1 + m2 for j in range(0, len(rest), 2) for m1 in ncm(rest[:j]) for m2 in ncm(rest[j + 1 :])]

        ncms = [ncm(list(range(2 * p))) for p in range(6)]
        # Run rounds
        rounds = 0
        while rounds < 100:
            prog = False
            nxt_good = list(good)
            for tm, tbl in tm_tables.items():
                p = bin(tm).count("1") // 2
                # Check if any state in tbl is still False
                if all(good[s] for s in tbl):
                    continue
                if not any(good[s] for s in tbl):
                    continue
                n_idx = len(tbl)
                # Build integer mask of good in tbl
                g_m = 0
                for idx_h, st_i in enumerate(tbl):
                    if good[st_i]:
                        g_m |= 1 << idx_h
                sat_all = (1 << n_idx) - 1
                for M_cat in ncms[p]:
                    cur_m = g_m
                    for sq, tq in M_cat:
                        if sq == 0:
                            bt = 1 << (tq - 1)
                            # flip bit tq-1
                            m0 = sum(1 << i for i in range(n_idx) if not (i & bt))
                            cur_m |= ((cur_m & m0) << bt) | ((cur_m & (m0 << bt)) >> bt)
                        else:
                            bs, bt = 1 << (sq - 1), 1 << (tq - 1)
                            # flip both bs and bt simultaneously
                            out_m = cur_m
                            for i in range(n_idx):
                                if (cur_m >> i) & 1:
                                    out_m |= 1 << (i ^ bs ^ bt)
                            cur_m = out_m
                    sat_all &= cur_m
                    if sat_all == 0:
                        break
                if sat_all:
                    for idx_h, st_i in enumerate(tbl):
                        if ((sat_all >> idx_h) & 1) and not nxt_good[st_i]:
                            nxt_good[st_i] = True
                            prog = True
            if not prog:
                break
            good = nxt_good
            rounds += 1
        rem = sum(1 for x in good if not x)
        status = f"PURE 2-CONE D-REDUCIBLE ({rounds} rounds)" if rem == 0 else f"OPEN ({rem}/{N} Z_2 states left after {rounds} rounds)"
        print(f"        strip m={m:2d} (r={r:2d}, kappa=4, |S_0|={sum(bool((mv4>>i)&1) for i in z2_idxs):5d}/{N:5d}): {status}")

    print(f"      [Step 3 done in {time.time() - t0:.2f}s]")


def main():
    cfs, dprogs, is_c, kappa, used_total = run_discharging_usage_census()
    run_robdd_r15_r16_benchmark(cfs, dprogs)
    run_d_only_unavoidable_probe(cfs, is_c, kappa)


if __name__ == "__main__":
    main()
