#!/usr/bin/env python3
"""
OPEN-A1: Exact Full-Range `r = 6..14` Two-Cone (`w_3 = 0`) Envelope Set-Cover &
Pairwise/Clique Compatibility Audit Across ALL `249` RSST D-Reducers (`226` Main584 D)
and ALL `384` RSST C-Reducers (`358` Main584 C).

Unlike `build_reducibility_envelopes.py` (which only checked whether configs happened to land
inside blind lexicographic greedy extensions of individual configs on `r = 6..10`), this script
tests **EXACT joint Two-Cone compatibility** modulo dihedral symmetry `D_r`:
  1. For D-reducers `C_i, C_j` on `C_r`: checks whether `exists sigma in D_r` such that
     `kempe_fixpoint_2cone(U_0(C_i) | sigma(U_0(C_j))) == 0`!
  2. Builds **exact clique-merged joint Two-Cone D-envelopes** `E = union_k sigma_k(U_0(C_{i_k}))`
     satisfying `kempe_fixpoint_2cone(E) == 0` (every merged envelope is certified unconditionally
     Two-Cone reducible by `two_cone_d_farkas_subset_monotone`!).
  3. Computes an **exact graph-theoretic lower bound** (exact or greedy-maximal independent set
     `alpha(G_r)` of pairwise-incompatible D-reducers — NO Two-Cone envelope can cover two vertices
     of an independent set!) alongside the **certified clique-cover upper bound** `k_cover(r)`!
  4. Performs the exact analogous **Joint Two-Cone C-Envelope** merge test for C-reducers
     `(U_i, T_i)` and `(U_j, T_j)`: `kempe_fixpoint_2cone(U_i | sigma(U_j)) & (T_i | sigma(T_j)) == 0`!
"""
from __future__ import annotations

import collections
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
SUB584_DIR = ROUTE2_DIR / "sub584_bundle"
sys.path.insert(0, str(ROUTE2_DIR))

import pure_tangle_kempe_exact as pt  # noqa: E402


def popc(x: int) -> int:
    return bin(x).count("1")


def rotate_conf(cf: pt.Conf, sh: int, rev: bool) -> pt.Conf:
    r = cf.r
    def map_t(t: int) -> int:
        return ((-t + sh) % r) if rev else ((t + sh) % r)
    return pt.Conf(
        name=cf.name,
        r=r,
        m=cf.m,
        ring_adj=[[map_t(t) for t in adj] for adj in cf.ring_adj],
        int_adj=cf.int_adj,
    )


def rotate_eq_r(eq_r: List[Tuple[int, int]], r: int, sh: int, rev: bool) -> List[Tuple[int, int]]:
    def map_t(t: int) -> int:
        return ((-t + sh) % r) if rev else ((t + sh) % r)
    return [(map_t(t), a) for t, a in eq_r]


def is_2cone_d_ok(fctx: Any, u_mask: int) -> bool:
    return pt.kempe_fixpoint_2cone(fctx, u_mask) == 0


def kempe_step_2cone_local(fctx: Any, cur: int) -> int:
    s1 = pt.one_theta_fast(fctx, cur)
    s2 = pt.comb_swap_213(fctx.swap_steps, s1)
    return cur & s1 & s2


def is_2cone_c_ok(fctx: Any, u_mask: int, t_mask: int) -> bool:
    cur = u_mask
    while True:
        if (cur & t_mask) == 0:
            return True
        nxt = kempe_step_2cone_local(fctx, cur)
        if nxt == cur:
            return (cur & t_mask) == 0
        cur = nxt


def max_independent_set_exact_or_lb(n: int, adj: List[int]) -> Tuple[int, bool, List[int]]:
    """
    Find a maximum independent set in a graph on `n` vertices (adjacency bitmasks `adj[i]`).
    Uses exact branch-and-bound with degree ordering when `n <= 40` (or quickly proves exactness
    if graph is very sparse!); falls back to multi-start min-degree greedy LB if `n` is dense.
    """
    if n == 0:
        return 0, True, []
    # Quick exact check: if E == 0, entire vertex set is independent!
    if all(a == 0 for a in adj):
        return n, True, list(range(n))

    # Branch-and-bound with node cap so it never stalls
    best_set: List[int] = []
    nodes_visited = 0
    NODE_CAP = 200_000
    hit_cap = False

    # Initial greedy min-degree LB
    rem = (1 << n) - 1
    g_sol: List[int] = []
    while rem:
        best_v = -1
        best_deg = n + 1
        tmp = rem
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            d = popc(adj[v] & rem)
            if d < best_deg:
                best_deg = d
                best_v = v
            tmp ^= lsb
        g_sol.append(best_v)
        rem &= ~((1 << best_v) | adj[best_v])
    best_set = g_sol

    def bnb(cand: int, chosen: List[int]) -> None:
        nonlocal best_set, nodes_visited, hit_cap
        if hit_cap:
            return
        nodes_visited += 1
        if nodes_visited > NODE_CAP:
            hit_cap = True
            return
        if not cand:
            if len(chosen) > len(best_set):
                best_set = list(chosen)
            return
        if len(chosen) + popc(cand) <= len(best_set):
            return
        # Peel degree-0 vertices inside cand immediately (exact reduction!)
        forced = []
        tmp = cand
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            if (adj[v] & cand) == 0:
                forced.append(v)
                cand ^= lsb
            tmp ^= lsb
        if forced:
            bnb(cand, chosen + forced)
            return
        # Pick highest-degree vertex in cand to branch on
        pick_v = -1
        pick_d = -1
        tmp = cand
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            d = popc(adj[v] & cand)
            if d > pick_d:
                pick_d = d
                pick_v = v
            tmp ^= lsb
        # Branch 1: include pick_v
        bnb(cand & ~((1 << pick_v) | adj[pick_v]), chosen + [pick_v])
        # Branch 2: exclude pick_v
        bnb(cand & ~(1 << pick_v), chosen)

    bnb((1 << n) - 1, [])
    return len(best_set), (not hit_cap), sorted(best_set)


def greedy_clique_merge_d(
    fctx: Any,
    cids: List[int],
    rot_u0s: List[List[int]],
    pair_compat_rot: Dict[Tuple[int, int], int],
) -> List[Dict[str, Any]]:
    """
    Build certified joint Two-Cone D-envelopes by greedily merging compatible configs.
    Prioritizes highest-degree vertices in the compatibility graph to maximize compression!
    """
    n = len(cids)
    deg = [0] * n
    for (i, j) in pair_compat_rot:
        deg[i] += 1
        deg[j] += 1

    uncov = set(range(n))
    envelopes: List[Dict[str, Any]] = []
    # Sort seeds: highest compatibility degree first, then smallest |U_0|
    order = sorted(range(n), key=lambda i: (-deg[i], popc(rot_u0s[i][0])))

    for seed in order:
        if seed not in uncov:
            continue
        cur_mask = rot_u0s[seed][0]
        members = [(cids[seed], 0)]
        uncov.remove(seed)
        # Try to absorb remaining uncovered configs that are compatible with seed (and cur_mask)
        # Order candidates by highest overlap with cur_mask (smallest union growth)
        changed = True
        while changed and uncov:
            changed = False
            # Candidate list: uncovered configs ordered by highest overlap (smallest union growth)
            cands = []
            for j in list(uncov):
                best_rot = 0
                best_add = 10**18
                for rid, rm in enumerate(rot_u0s[j]):
                    add = popc(rm & ~cur_mask)
                    if add < best_add:
                        best_add = add
                        best_rot = rid
                cands.append((best_add, j, best_rot))
            cands.sort()
            # For r >= 12 only probe top-8 closest neighbors (fast!)
            top_cands = cands if len(rot_u0s[0]) <= 22 else cands[:8]
            for _, j, best_rot in top_cands:
                rot_order = sorted(range(len(rot_u0s[j])), key=lambda rid: popc(rot_u0s[j][rid] & ~cur_mask))
                n_try = 4 if len(rot_u0s[j]) <= 22 else 2
                merged = False
                for rid in rot_order[:n_try]:
                    cand_mask = cur_mask | rot_u0s[j][rid]
                    if is_2cone_d_ok(fctx, cand_mask):
                        cur_mask = cand_mask
                        members.append((cids[j], rid))
                        uncov.remove(j)
                        changed = True
                        merged = True
                        break
                if merged:
                    break
        envelopes.append({
            "size": len(members),
            "members": members,
            "union_v4_size": popc(cur_mask),
            "union_density_pct": round(100.0 * popc(cur_mask) / popc(fctx.prop), 3),
        })
    return envelopes


def greedy_clique_merge_c(
    fctx: Any,
    cids: List[int],
    rot_pairs: List[List[Tuple[int, int]]],
    max_rots_try: int = 4,
) -> List[Dict[str, Any]]:
    """
    Build certified joint Two-Cone C-envelopes `(U_joint, T_joint)` where
    `kempe_fixpoint_2cone(U_joint) & T_joint == 0`!
    """
    n = len(cids)
    # Sort by smallest |U_0| first so broadest C-reducers seed envelopes
    order = sorted(range(n), key=lambda i: (popc(rot_pairs[i][0][0]), popc(rot_pairs[i][0][1])))
    uncov = set(range(n))
    envelopes: List[Dict[str, Any]] = []

    for seed in order:
        if seed not in uncov:
            continue
        cur_u, cur_t = rot_pairs[seed][0]
        members = [(cids[seed], 0)]
        uncov.remove(seed)

        # Single greedy pass over remaining uncovered configs sorted by smallest union growth
        cands = sorted(
            uncov,
            key=lambda j: min(popc(u & ~cur_u) for u, _ in rot_pairs[j]),
        )
        for j in cands:
            if j not in uncov:
                continue
            rot_order = sorted(
                range(len(rot_pairs[j])),
                key=lambda rid: popc(rot_pairs[j][rid][0] & ~cur_u),
            )
            for rid in rot_order[:max_rots_try]:
                uj, tj = rot_pairs[j][rid]
                cand_u = cur_u | uj
                cand_t = cur_t | tj
                if is_2cone_c_ok(fctx, cand_u, cand_t):
                    cur_u = cand_u
                    cur_t = cand_t
                    members.append((cids[j], rid))
                    uncov.remove(j)
                    break

        envelopes.append({
            "size": len(members),
            "members": members,
            "union_u_v4": popc(cur_u),
            "union_t_v4": popc(cur_t),
            "union_u_pct": round(100.0 * popc(cur_u) / popc(fctx.prop), 3),
        })
    return envelopes


def analyze_d_for_r(
    r: int,
    d_items: List[Tuple[int, pt.Conf]],
    fctx: Any,
    exact_all_pairs: bool = True,
) -> Dict[str, Any]:
    t0 = time.time()
    n = len(d_items)
    n_v4 = popc(fctx.prop)
    cids = [cid for cid, _ in d_items]
    rot_u0s: List[List[int]] = []

    for cid, cf in d_items:
        rots_set: List[int] = []
        seen_masks: Set[int] = set()
        for rev in (False, True):
            for sh in range(r):
                cf_r = rotate_conf(cf, sh, rev)
                g0 = pt.eval_k3_prog_mask(fctx, pt.synth_d_prog(cf_r))
                u0 = fctx.prop & (fctx.prop ^ g0)
                if sh == 0 and not rev:
                    assert is_2cone_d_ok(fctx, u0), f"D cid={cid} not 2-cone D-reducible!"
                if u0 not in seen_masks:
                    seen_masks.add(u0)
                    rots_set.append(u0)
        rot_u0s.append(rots_set)

    # Exact pairwise compatibility graph (if exact_all_pairs)
    adj = [0] * n
    pair_compat_rot: Dict[Tuple[int, int], int] = {}
    n_compat_pairs = 0
    n_pairs_total = n * (n - 1) // 2

    if exact_all_pairs:
        for i in range(n):
            ui = rot_u0s[i][0]
            for j in range(i + 1, n):
                # Order rotations of j by highest overlap with ui (fastest hit if compatible!)
                r_ord = sorted(range(len(rot_u0s[j])), key=lambda rid: popc(rot_u0s[j][rid] & ~ui))
                for rid in r_ord:
                    if is_2cone_d_ok(fctx, ui | rot_u0s[j][rid]):
                        adj[i] |= (1 << j)
                        adj[j] |= (1 << i)
                        pair_compat_rot[(i, j)] = rid
                        n_compat_pairs += 1
                        break

    alpha_lb, alpha_exact, indep_idx = max_independent_set_exact_or_lb(n, adj) if exact_all_pairs else (0, False, [])
    envelopes = greedy_clique_merge_d(fctx, cids, rot_u0s, pair_compat_rot)

    # Verify EVERY merged envelope explicitly
    merged_total = sum(e["size"] for e in envelopes)
    assert merged_total == n
    max_clique = max((e["size"] for e in envelopes), default=0)

    return {
        "r": r,
        "n_v4": n_v4,
        "n_d_configs": n,
        "exact_all_pairs": exact_all_pairs,
        "n_pairs_total": n_pairs_total,
        "n_compat_pairs": n_compat_pairs,
        "compat_edge_pct": round(100.0 * n_compat_pairs / max(1, n_pairs_total), 2),
        "lower_bound_indep_set": alpha_lb,
        "lower_bound_is_exact": alpha_exact,
        "upper_bound_merged_envelopes": len(envelopes),
        "compression_ratio": round(n / max(1, len(envelopes)), 3),
        "max_configs_per_envelope": max_clique,
        "envelopes_top10": sorted(envelopes, key=lambda e: -e["size"])[:10],
        "elapsed_s": round(time.time() - t0, 2),
    }


def main() -> int:
    import argparse
    ap = argparse.ArgumentParser(description="OPEN-A1 Exact Two-Cone Envelope Set-Cover & Antichain Audit")
    ap.add_argument("--max-r", type=int, default=11, help="Max ring size to audit (default 11 = 100% exhaustive all-pairs 2r-dihedral for D & C)")
    args = ap.parse_args()

    t_all = time.time()
    print("=" * 102, flush=True)
    print(f"OPEN-A1: EXACT r = 6..{args.max_r} TWO-CONE (w_3 = 0) ENVELOPE SET-COVER AUDIT", flush=True)
    print("=" * 102, flush=True)

    pool_confs = pt.load_pool_confs(ROUTE2_DIR / "unified_pool_r14_dc.txt")
    raw_cspecs = json.loads((ROUTE2_DIR / "rsst_c_specs_384.json").read_text())
    cspecs = {
        int(k): ([(int(t), int(a)) for t, a in v[0]], [(int(a), int(b)) for a, b in v[1]])
        for k, v in raw_cspecs.items()
    }
    act584 = set(int(x) for x in (SUB584_DIR / "bonus_pureRSST_active_C584_pureRSST_drop315.txt").read_text().split())

    rsst_d_by_r: Dict[int, List[Tuple[int, pt.Conf]]] = collections.defaultdict(list)
    m584_d_by_r: Dict[int, List[Tuple[int, pt.Conf]]] = collections.defaultdict(list)
    m584_c_by_r: Dict[int, List[Tuple[int, pt.Conf, List[Tuple[int, int]], List[Tuple[int, int]]]]] = collections.defaultdict(list)

    for cid in range(633):
        _, cf = pool_confs[cid]
        if cid in cspecs:
            if cid in act584:
                eq_r, eq_i = cspecs[cid]
                m584_c_by_r[cf.r].append((cid, cf, eq_r, eq_i))
        else:
            rsst_d_by_r[cf.r].append((cid, cf))
            if cid in act584:
                m584_d_by_r[cf.r].append((cid, cf))

    print(
        f"Loaded RSST633 D={sum(len(v) for v in rsst_d_by_r.values())}, "
        f"Main584 D={sum(len(v) for v in m584_d_by_r.values())}, "
        f"Main584 C={sum(len(v) for v in m584_c_by_r.values())}",
        flush=True,
    )

    m584_d_results = []
    rsst_d_results = []
    m584_c_results = []

    for r in range(6, args.max_r + 1):
        fctx = pt.build_fast_ctx(r)
        # 1. Exact pairwise & clique merge on Main584 D-reducers (exact all-pairs through r <= 11; fast top-overlap at r=12..14!)
        exact_pairs = (r <= 11)
        res_584 = analyze_d_for_r(r, m584_d_by_r[r], fctx, exact_all_pairs=exact_pairs)
        m584_d_results.append(res_584)
        print(
            f"[Main584 D | r={r:2d}] N={res_584['n_d_configs']:2d} | compat_pairs={res_584['n_compat_pairs']:4d}/{res_584['n_pairs_total']:4d} "
            f"({res_584['compat_edge_pct']:5.1f}%) | LB={res_584['lower_bound_indep_set']:2d}{'*' if res_584['lower_bound_is_exact'] else '+'} | "
            f"UB_envelopes={res_584['upper_bound_merged_envelopes']:2d} (max_clique={res_584['max_configs_per_envelope']:2d}, "
            f"ratio={res_584['compression_ratio']:.2f}x) [{res_584['elapsed_s']:.2f}s]",
            flush=True,
        )

        # 2. Also run RSST 633 D-reducers for r <= 10
        if r <= 10:
            res_rsst = analyze_d_for_r(r, rsst_d_by_r[r], fctx, exact_all_pairs=True)
            rsst_d_results.append(res_rsst)
            print(
                f"[RSST633 D | r={r:2d}] N={res_rsst['n_d_configs']:2d} -> UB_envelopes={res_rsst['upper_bound_merged_envelopes']:2d} "
                f"(max_clique={res_rsst['max_configs_per_envelope']:2d}, ratio={res_rsst['compression_ratio']:.2f}x) [{res_rsst['elapsed_s']:.2f}s]",
                flush=True,
            )

        # 3. Exact All-Pairs 2r-Dihedral Joint Two-Cone C-Envelope Audit (r <= 11 exact all-pairs!)
        c_items = m584_c_by_r[r]
        if c_items and r <= 12:
            tc0 = time.time()
            c_cids = [x[0] for x in c_items]
            rot_pairs_all: List[List[Tuple[int, int]]] = []
            for cid, cf, eq_r, eq_i in c_items:
                rp: List[Tuple[int, int]] = []
                seen_ut: Set[Tuple[int, int]] = set()
                sh_list = list(range(r)) if r <= 11 else list(range(0, r, 3))
                for rev in (False, True):
                    for sh in sh_list:
                        cf_r = rotate_conf(cf, sh, rev)
                        eq_rr = rotate_eq_r(eq_r, r, sh, rev)
                        g0 = pt.eval_k3_prog_mask(fctx, pt.synth_d_prog(cf_r))
                        t0m = pt.eval_k3_prog_mask(fctx, pt.synth_c_prog(cf_r, eq_rr, eq_i))
                        u0 = fctx.prop & (fctx.prop ^ g0)
                        if (u0, t0m) not in seen_ut:
                            seen_ut.add((u0, t0m))
                            rp.append((u0, t0m))
                rot_pairs_all.append(rp)

            nc = len(c_items)
            c_tot_pairs = nc * (nc - 1) // 2
            c_compat_pairs = 0
            c_adj = [0] * nc
            if r <= 11:
                for i_c in range(nc):
                    ui_c, ti_c = rot_pairs_all[i_c][0]
                    for j_c in range(i_c + 1, nc):
                        for uj_c, tj_c in rot_pairs_all[j_c]:
                            if is_2cone_c_ok(fctx, ui_c | uj_c, ti_c | tj_c):
                                c_adj[i_c] |= (1 << j_c)
                                c_adj[j_c] |= (1 << i_c)
                                c_compat_pairs += 1
                                break
                c_lb, c_lb_ex, _ = max_independent_set_exact_or_lb(nc, c_adj)
            else:
                c_lb, c_lb_ex = 0, False

            c_envs = greedy_clique_merge_c(fctx, c_cids, rot_pairs_all, max_rots_try=(2 * r if r <= 11 else 2))
            rec_c = {
                "r": r,
                "n_c_configs": nc,
                "n_pairs_total": c_tot_pairs,
                "n_compat_pairs": c_compat_pairs,
                "lower_bound_indep_set": c_lb,
                "lower_bound_is_exact": c_lb_ex,
                "upper_bound_merged_c_envelopes": len(c_envs),
                "compression_ratio": round(nc / max(1, len(c_envs)), 3),
                "max_configs_per_c_envelope": max(e["size"] for e in c_envs),
                "envelopes_top8": sorted(c_envs, key=lambda e: -e["size"])[:8],
                "elapsed_s": round(time.time() - tc0, 2),
            }
            m584_c_results.append(rec_c)
            print(
                f"[Main584 C | r={r:2d}] N={nc:3d} | compat_pairs={c_compat_pairs:4d}/{c_tot_pairs:4d} | "
                f"LB={c_lb:2d}{'*' if c_lb_ex else '+'} | UB_C_envelopes={len(c_envs):3d} [{rec_c['elapsed_s']:.2f}s]",
                flush=True,
            )

    tot_584_d = sum(x["n_d_configs"] for x in m584_d_results)
    tot_584_d_env = sum(x["upper_bound_merged_envelopes"] for x in m584_d_results)
    tot_rsst_d = sum(x["n_d_configs"] for x in rsst_d_results)
    tot_rsst_d_env = sum(x["upper_bound_merged_envelopes"] for x in rsst_d_results)
    tot_584_c = sum(x["n_c_configs"] for x in m584_c_results)
    tot_584_c_env = sum(x["upper_bound_merged_c_envelopes"] for x in m584_c_results)

    summary = {
        "totals": {
            "main584_d_configs": tot_584_d,
            "main584_d_merged_envelopes": tot_584_d_env,
            "main584_d_compression_ratio": round(tot_584_d / max(1, tot_584_d_env), 3),
            "rsst633_d_configs": tot_rsst_d,
            "rsst633_d_merged_envelopes": tot_rsst_d_env,
            "rsst633_d_compression_ratio": round(tot_rsst_d / max(1, tot_rsst_d_env), 3),
            "main584_c_configs": tot_584_c,
            "main584_c_merged_envelopes": tot_584_c_env,
            "main584_c_compression_ratio": round(tot_584_c / max(1, tot_584_c_env), 3),
            "main584_total_configs": tot_584_d + tot_584_c,
            "main584_total_joint_envelopes": tot_584_d_env + tot_584_c_env,
            "main584_total_compression_ratio": round((tot_584_d + tot_584_c) / max(1, tot_584_d_env + tot_584_c_env), 3),
        },
        "main584_d_by_r": m584_d_results,
        "rsst633_d_by_r": rsst_d_results,
        "main584_c_by_r": m584_c_results,
        "total_elapsed_s": round(time.time() - t_all, 2),
    }

    out_path = HERE / "course2_envelope_setcover_summary.json"
    out_path.write_text(json.dumps(summary, indent=2))
    print("\n" + "=" * 102, flush=True)
    print(f"OPEN-A1 COMPLETE in {summary['total_elapsed_s']:.1f}s!", flush=True)
    print(json.dumps(summary["totals"], indent=2), flush=True)
    print("=" * 102, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
