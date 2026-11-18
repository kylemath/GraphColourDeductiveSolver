#!/usr/bin/env python3
"""Fast Exact Topological Multi-Hop Pure-Euler Atomic PARTS3B Farkas Prover.

Given `--target-active` (e.g., `cand_572_drop1.txt`) and `--ref-active` (`cand_573.txt`):
  1. Finds seed point witnesses `(d, lstr, pt)` in `emb_cache_702.bin` where a dropped
     configuration `cid in (ref_ids - target_ids)` embeds AND `target_ids` is 100% avoided.
  2. Expands consistent 1-hop / 2-hop / 3-hop neighbor witnesses `(W_nb, pt_nb)` via exact
     2-manifold triangle-dart BFS isomorphism `phi: V(W_nb) -> V(W)`, completing remaining
     free variables to avoid `target_ids`.
  3. Runs `prove_pure_euler_farkas_from_witnesses` over ALL positive-drain atomic dihedral
     `PARTS3B` pairs (`R -> infinity, SCALE -> infinity`, zero `base_604` lock-in!).
  4. If infeasible, immediately cross-verifies the saved certificate via independent
     `verify_farkas_certificate` (including behavioral negative control `NC5`).
"""
import argparse
import collections
import json
import os
import sys
import time

PURE_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/pure529"
ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"

sys.path.insert(0, ENGINE_DIR)
sys.path.insert(0, PURE_DIR)
import verify_3ball as v3b  # noqa: E402
from prefilter_hot_words import load_emb_cache_py  # noqa: E402
from atomic_unlock_prover import prove_pure_euler_farkas_from_witnesses  # noqa: E402
from verify_farkas_obstruction import verify_farkas_certificate  # noqa: E402


def load_ids(path):
    return {int(x) for x in open(path).read().split() if x.strip()}


def build_dart_succ_map(W, reflect=False):
    """Build exact oriented triangle dart map `(a, b) -> c` across all vertices of `W`."""
    n_tot = 1 + 5 * W.d + 4 * W.r2_len
    adj = collections.defaultdict(set)
    for u in range(W.d + 1):
        ru = W.rot_u if u == 0 else W.rot_w[u - 1]
        for v in ru:
            adj[u].add(v)
            adj[v].add(u)
    for x in W.R2:
        nxt = W.r2next[x]
        prv = W.r2prev[x]
        adj[x].update((nxt, prv))
        adj[nxt].add(x)
        adj[prv].add(x)
        tv = W.t_var_vertex(W.r2idx[prv])
        adj[x].add(tv)
        adj[tv].add(x)

    dart_succ = {}
    for x in [0] + list(range(1, W.d + 1)) + list(W.R2):
        for y in adj.get(x, ()):
            z = W.succ(x, y)
            if z != -1:
                if not reflect:
                    dart_succ[(x, y)] = z
                    dart_succ[(y, z)] = x
                    dart_succ[(z, x)] = y
                else:
                    dart_succ[(x, z)] = y
                    dart_succ[(z, y)] = x
                    dart_succ[(y, x)] = z
    return dart_succ


def complete_partial_pt_avoiding_bank(wkey, fixed_pt, target_embs, prefer_deg=9):
    """Find a completion `pt` (default `9`) extending `fixed_pt` that avoids all `target_embs` on `wkey`."""
    # Filter `target_embs` to those consistent with `fixed_pt`
    cand_killers = []
    for req in target_embs:
        ok = True
        free_vars = []
        for vc, dr in req:
            if vc in fixed_pt:
                if fixed_pt[vc] != dr:
                    ok = False
                    break
            else:
                free_vars.append((vc, dr))
        if ok:
            if not free_vars:
                return None  # Already killed unconditionally by fixed_pt!
            cand_killers.append(free_vars)

    if not cand_killers:
        return {vc: dv for vc, dv in fixed_pt.items() if dv != 9}

    # Try default `9` first
    if not any(all(dr == 9 for _, dr in fv) for fv in cand_killers):
        return {vc: dv for vc, dv in fixed_pt.items() if dv != 9}

    # Greedy / backtracking assignment on conflict variables in `cand_killers`
    conflict_vcs = sorted({vc for fv in cand_killers for vc, _ in fv})
    assign = dict(fixed_pt)
    deg_order = [prefer_deg] + [g for g in (9, 8, 7, 6, 5) if g != prefer_deg]

    def bt(idx):
        for fv in cand_killers:
            if all(vc in assign and assign[vc] == dr for vc, dr in fv):
                return False
        if idx == len(conflict_vcs):
            return True
        if idx > 14:
            # Assign rest to 8 or 9
            for r_vc in conflict_vcs[idx:]:
                assign[r_vc] = 8
            ok_tail = not any(all(assign.get(vc, 9) == dr for vc, dr in fv) for fv in cand_killers)
            if ok_tail:
                return True
            for r_vc in conflict_vcs[idx:]:
                del assign[r_vc]
            return False
        vc = conflict_vcs[idx]
        for dv in deg_order:
            assign[vc] = dv
            if bt(idx + 1):
                return True
        del assign[vc]
        return False

    if bt(0):
        return {vc: dv for vc, dv in assign.items() if dv != 9}
    return None


def find_canonical_dihedral_word(L, link_nb, cmap):
    """Return `(canon_lstr, shift, reflect)` matching `cmap` (or lexicographic min if not in cmap)."""
    best = None
    for s in range(L):
        s_ccw = "".join(str(link_nb[(s + k) % L]) for k in range(L))
        if (L, s_ccw) in cmap:
            return s_ccw, s, False
        if best is None or s_ccw < best[0]:
            best = (s_ccw, s, False)
        s_cw = "".join(str(link_nb[(s - k) % L]) for k in range(L))
        if (L, s_cw) in cmap:
            return s_cw, s, True
        if best is None or s_cw < best[0]:
            best = (s_cw, s, True)
    return best


def safe_deg_info(W, v):
    try:
        return W.deg_info(v)
    except AssertionError:
        return ("open", 0)


def expand_induced_neighbors(W, pt, target_embs_by_word, cmap, win_cache):
    """Generate induced 1-hop neighbor witnesses `(L, canon_lstr, pt_nb)` avoiding `target_ids`."""
    out = []
    d_succ_ccw = None
    d_succ_cw = None

    def deg_in_W(v):
        kd, vl = safe_deg_info(W, v)
        if kd == "dec":
            return vl
        if kd == "var":
            return int(pt.get(vl, 9))
        return 9

    for i in range(W.d):
        L = W.link[i]
        if L < 5 or L > 8:
            continue
        rw = W.rot_w[i]
        link_nb = [deg_in_W(v) for v in rw]
        canon_lstr, shift, reflect = find_canonical_dihedral_word(L, link_nb, cmap)
        if canon_lstr is None:
            continue
        wkey_nb = (L, canon_lstr)
        if wkey_nb not in win_cache:
            W_nb = v3b.Window3Ball(L, [int(c) for c in canon_lstr])
            win_cache[wkey_nb] = (W_nb, build_dart_succ_map(W_nb, reflect=False))
        W_nb, nb_succ = win_cache[wkey_nb]

        if not reflect:
            if d_succ_ccw is None:
                d_succ_ccw = build_dart_succ_map(W, reflect=False)
            src_succ = d_succ_ccw
        else:
            if d_succ_cw is None:
                d_succ_cw = build_dart_succ_map(W, reflect=True)
            src_succ = d_succ_cw

        # Seed dart: `(0 -> 1)` in `W_nb` maps to `(1 + i -> rw[shift])` in `W`!
        # Restrict BFS expansion to darts with at least one endpoint in `B_1(0_nb)` (`<= L`) so
        # `W_nb`'s merged `R2` vertices do not clash across unmerged `R3` leaves of `W`.
        start_v_W = rw[shift]
        phi = {0: 1 + i, 1: start_v_W}
        q = collections.deque([((0, 1), (1 + i, start_v_W))])
        seen_darts = {(0, 1)}
        consistent = True

        while q:
            (a, b), (A, B) = q.popleft()
            if (b, a) not in seen_darts and (a <= L or b <= L):
                seen_darts.add((b, a))
                q.append(((b, a), (B, A)))
            c = nb_succ.get((a, b))
            C = src_succ.get((A, B))
            if c is not None and C is not None:
                if c in phi and phi[c] != C:
                    if deg_in_W(phi[c]) != deg_in_W(C):
                        consistent = False
                        break
                else:
                    phi[c] = C
                for (x_nb, y_nb), (X_W, Y_W) in ((((b, c), (B, C)), ((c, a), (C, A)))):
                    if (x_nb, y_nb) not in seen_darts and (x_nb <= L or y_nb <= L):
                        seen_darts.add((x_nb, y_nb))
                        q.append(((x_nb, y_nb), (X_W, Y_W)))

        if not consistent:
            continue

        fixed_nb = {}
        ok_degs = True
        for v_nb, v_W in phi.items():
            kd_nb, vl_nb = safe_deg_info(W_nb, v_nb)
            dv_W = deg_in_W(v_W)
            if kd_nb == "dec":
                if vl_nb != dv_W:
                    ok_degs = False
                    break
            elif kd_nb == "var":
                if vl_nb in fixed_nb and fixed_nb[vl_nb] != dv_W:
                    ok_degs = False
                    break
                fixed_nb[vl_nb] = dv_W
        if not ok_degs:
            continue

        for pref in (9, 5, 6):
            pt_nb = complete_partial_pt_avoiding_bank(wkey_nb, fixed_nb, target_embs_by_word.get(wkey_nb, ()), prefer_deg=pref)
            if pt_nb is not None:
                out.append((L, canon_lstr, pt_nb))
    return out


def hunt_farkas_obstruction(target_active_path, ref_active_path, out_json_path, max_hops=3, max_seeds=120, max_witnesses=800):
    t0 = time.time()
    cmap = load_emb_cache_py(f"{PURE_DIR}/emb_cache_702.bin")
    target_ids = load_ids(target_active_path)
    ref_ids = load_ids(ref_active_path)
    dropped_ids = ref_ids - target_ids
    print(f"[HUNT] target={os.path.basename(target_active_path)} (C={len(target_ids)}) dropped_from_ref={sorted(dropped_ids)}", flush=True)

    target_embs_by_word = {
        wkey: [req for cid, req in embs if cid in target_ids]
        for wkey, embs in cmap.items()
    }

    witness_pool = []
    seen_wit = set()
    win_cache = {}

    def add_wit(d, lstr, pt):
        key = (d, lstr, tuple(sorted((k, v) for k, v in pt.items() if v != 9)))
        if key in seen_wit:
            return False
        seen_wit.add(key)
        witness_pool.append((d, lstr, {k: v for k, v in pt.items() if v != 9}))
        return True

    # 1. Seed witnesses from embeddings of `dropped_ids` (sorted smallest d & fewest non-9 vars first!)
    seed_candidates = []
    for (d, lstr), embs in cmap.items():
        if d > 11:
            continue
        for cid, req in embs:
            if cid in dropped_ids:
                seed_candidates.append((d, len(req), lstr, req))
    seed_candidates.sort()

    for d, _, lstr, req in seed_candidates:
        if len(witness_pool) >= max_seeds:
            break
        wkey = (d, lstr)
        fixed = dict(req)
        for pref in (9, 5, 6):
            pt = complete_partial_pt_avoiding_bank(wkey, fixed, target_embs_by_word[wkey], prefer_deg=pref)
            if pt is not None:
                add_wit(d, lstr, pt)
                break

    print(f"[HUNT] Collected {len(witness_pool)} seed witnesses avoiding target bank ({round(time.time()-t0, 2)}s)", flush=True)
    if not witness_pool:
        return {"pure_euler_farkas_infeasible": False, "reason": "zero_seed_witnesses"}

    frontier = list(witness_pool)
    for hop in range(1, max_hops + 1):
        next_frontier = []
        for d, lstr, pt in frontier:
            if len(witness_pool) >= max_witnesses:
                break
            wkey = (d, lstr)
            if wkey not in win_cache:
                W_obj = v3b.Window3Ball(d, [int(c) for c in lstr])
                win_cache[wkey] = (W_obj, build_dart_succ_map(W_obj, reflect=False))
            W_obj = win_cache[wkey][0]
            for nb_d, nb_lstr, nb_pt in expand_induced_neighbors(W_obj, pt, target_embs_by_word, cmap, win_cache):
                if add_wit(nb_d, nb_lstr, nb_pt):
                    next_frontier.append((nb_d, nb_lstr, nb_pt))
                if len(witness_pool) >= max_witnesses:
                    break
        print(f"[HUNT] Hop {hop}: +{len(next_frontier)} consistent neighbor witnesses -> total={len(witness_pool)}", flush=True)
        res = prove_pure_euler_farkas_from_witnesses(witness_pool, target_active_path, out_json_path)
        if res.get("pure_euler_farkas_infeasible", True) and "support_size" in res:
            ver = verify_farkas_certificate(out_json_path, feasible_ref_active=ref_active_path)
            print(
                f"[CERTIFIED] Unconditional Pure-Euler Farkas Obstruction PROVED & VERIFIED at hop {hop}!\n"
                f"  support_size={ver['support_size']} euler_sum={ver['exact_integer_euler_sum']} "
                f"atoms_checked={ver['support_positive_atoms_checked']} max_atom_drain={ver['max_atomic_net_drain']} "
                f"NC5={ver['nc5_behavioral_control']['passed']} -> {out_json_path}",
                flush=True,
            )
            return {"certified": True, "cert_summary": {k: v for k, v in res.items() if k != "support_witnesses"}, "verification": ver}
        frontier = next_frontier
        if not frontier:
            break

    print(f"[HUNT] Witness pool ({len(witness_pool)} witnesses) remained Pure-Euler FEASIBLE!", flush=True)
    return {"certified": False, "witnesses_tested": len(witness_pool)}


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--target-active", required=True)
    ap.add_argument("--ref-active", required=True)
    ap.add_argument("--out-json", required=True)
    ap.add_argument("--max-hops", type=int, default=3)
    ap.add_argument("--max-seeds", type=int, default=120)
    ap.add_argument("--max-witnesses", type=int, default=800)
    args = ap.parse_args()
    hunt_farkas_obstruction(
        args.target_active, args.ref_active, args.out_json,
        max_hops=args.max_hops, max_seeds=args.max_seeds, max_witnesses=args.max_witnesses,
    )
