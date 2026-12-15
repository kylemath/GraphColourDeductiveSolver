#!/usr/bin/env python3
"""
Direction 2C: Minimal Contraction Size `min |X|` & Exact Obstruction Law
for ALL 113 Multi-Edge (`|X| >= 2`) Active C-Reducers in `Main584`.

We already proved `245 / 358` (`68.4%`) is the exact sharp maximum of `|X| = 1` Two-Cone
C-reducers (`0 / 113` multi-edge reducers simplify to `|X| = 1`). This script:
  1. Separates WHY `|X| = 1` fails on each of the `113` configs:
       - `0` valid `check_c_rot` single edges (purely topological: every edge lies in a
         blocking triangle / ring-chord), vs.
       - valid `check_c_rot` single edges exist, yet every one leaves `(rem_2c & tgt) != 0`
         (true Kempe-tangle obstruction; records `min |(rem_2c & tgt)|`).
  2. Exhaustively tests ALL valid `|X| = 2` edge-sets (interior-interior first, then
     mixed ring-interior, then ring-ring) across all `113` multi-edge C-reducers to find
     how many simplify from `|X| in {3, 4, 5}` down to **`|X| = 2`** in Two-Cone (`w_3 = 0`)!
  3. Compares topological invariants of `|X| = 1` (`245`) vs `|X| = 2` vs `|X| >= 3`.
"""
from __future__ import annotations

import collections
import json
import multiprocessing as mp
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
sys.path.insert(0, str(ROUTE2_DIR))
sys.path.insert(0, str(HERE))

import pure_tangle_kempe_exact as pt  # noqa: E402
import compress_584_twocone_schemas as cs  # noqa: E402


def is_valid_loopless_contraction(
    cf: pt.Conf,
    eq_r: List[Tuple[int, int]],
    eq_i: List[Tuple[int, int]],
    rot: List[List[Tuple[int, int]]],
) -> bool:
    """Verify valid planar rotation contraction AND zero uncontracted self-loops in C/X."""
    lbl = pt.build_lbl(cf.r, cf.m, eq_r, eq_i)
    if lbl is None or not pt.check_c_rot(cf, eq_r, eq_i, lbl, rot):
        return False
    rep = pt.build_c_rep(cf.r, cf.m, eq_r, eq_i)
    eq_r_set = set(eq_r)
    eq_i_sym = set(eq_i) | {(b, a) for a, b in eq_i}
    for t in range(cf.r):
        if rep[t] == rep[(t + 1) % cf.r]:
            return False
    for a in range(cf.m):
        for t in cf.ring_adj[a]:
            if (t, a) not in eq_r_set and rep[t] == rep[cf.r + a]:
                return False
        for b in cf.int_adj[a]:
            if (a, b) not in eq_i_sym and rep[cf.r + a] == rep[cf.r + b]:
                return False
    return True


def _worker_c2(args: Tuple[int, List[Tuple[int, pt.Conf, List[List[Tuple[int, int]]], int, int]]]) -> List[Dict[str, Any]]:
    r_val, items = args
    fctx = pt.build_fast_ctx(r_val)
    out: List[Dict[str, Any]] = []

    for u, cf, rot, orig_eq_r, orig_eq_i in items:
        dprog = pt.synth_d_prog(cf)
        g0 = pt.eval_k3_prog_mask(fctx, dprog)
        u0 = fctx.prop & (fctx.prop ^ g0)
        rem_2c = pt.kempe_fixpoint_2cone(fctx, u0)

        int_edges: List[Tuple[int, int]] = []
        for a in range(cf.m):
            for b in cf.int_adj[a]:
                if a < b:
                    int_edges.append((a, b))
        ring_edges: List[Tuple[int, int]] = []
        for a in range(cf.m):
            for t in cf.ring_adj[a]:
                ring_edges.append((t, a))

        # 1. Diagnose WHY |X| = 1 fails on this config!
        n_valid_c1_int = 0
        n_valid_c1_ring = 0
        min_c1_rem_bits = None
        for a, b in int_edges:
            if not is_valid_loopless_contraction(cf, [], [(a, b)], rot):
                continue
            cprog = pt.synth_c_prog(cf, [], [(a, b)])
            if cprog is None or not pt.check_c_prog(cf, [], [(a, b)], cprog):
                continue
            tgt = pt.eval_k3_prog_mask(fctx, cprog)
            if tgt == 0:
                continue
            n_valid_c1_int += 1
            ov = bin(rem_2c & tgt).count("1")
            if min_c1_rem_bits is None or ov < min_c1_rem_bits:
                min_c1_rem_bits = ov

        for t, a in ring_edges:
            if not is_valid_loopless_contraction(cf, [(t, a)], [], rot):
                continue
            cprog = pt.synth_c_prog(cf, [(t, a)], [])
            if cprog is None or not pt.check_c_prog(cf, [(t, a)], [], cprog):
                continue
            tgt = pt.eval_k3_prog_mask(fctx, cprog)
            if tgt == 0:
                continue
            n_valid_c1_ring += 1
            ov = bin(rem_2c & tgt).count("1")
            if min_c1_rem_bits is None or ov < min_c1_rem_bits:
                min_c1_rem_bits = ov

        # 2. If orig_X > 2 (or orig_eq_r > 0 and orig_X == 2), search for |X| = 2 Two-Cone C-reduction!
        orig_X = orig_eq_r + orig_eq_i
        c2_type = None
        c2_witness = None

        if orig_X == 2 and orig_eq_r == 0:
            c2_type = "already_2int"
        else:
            # 2a. Try ALL pairs of interior edges (0 ring merges!)
            for i in range(len(int_edges)):
                for j in range(i + 1, len(int_edges)):
                    eq_i = [int_edges[i], int_edges[j]]
                    if not is_valid_loopless_contraction(cf, [], eq_i, rot):
                        continue
                    cprog = pt.synth_c_prog(cf, [], eq_i)
                    if cprog is None or not pt.check_c_prog(cf, [], eq_i, cprog):
                        continue
                    tgt = pt.eval_k3_prog_mask(fctx, cprog)
                    if tgt != 0 and (rem_2c & tgt) == 0:
                        c2_type = "found_2int"
                        c2_witness = {"eq_r": [], "eq_i": [list(e) for e in eq_i], "tgt_bits": bin(tgt).count("1")}
                        break
                if c2_type is not None:
                    break

            # 2b. If orig_X == 2 (and had ring merge), mark already_2other; else test mixed & 2ring!
            if c2_type is None and orig_X == 2:
                c2_type = "already_2other"

            if c2_type is None and orig_X > 2:
                # Try 1 ring edge + 1 interior edge
                for re in ring_edges:
                    for ie in int_edges:
                        eq_r = [re]
                        eq_i = [ie]
                        if not is_valid_loopless_contraction(cf, eq_r, eq_i, rot):
                            continue
                        cprog = pt.synth_c_prog(cf, eq_r, eq_i)
                        if cprog is None or not pt.check_c_prog(cf, eq_r, eq_i, cprog):
                            continue
                        tgt = pt.eval_k3_prog_mask(fctx, cprog)
                        if tgt != 0 and (rem_2c & tgt) == 0:
                            c2_type = "found_1ring_1int"
                            c2_witness = {"eq_r": [list(re)], "eq_i": [list(ie)], "tgt_bits": bin(tgt).count("1")}
                            break
                    if c2_type is not None:
                        break

            if c2_type is None and orig_X > 2:
                # Try 2 ring edges
                for i in range(len(ring_edges)):
                    for j in range(i + 1, len(ring_edges)):
                        eq_r = [ring_edges[i], ring_edges[j]]
                        if not is_valid_loopless_contraction(cf, eq_r, [], rot):
                            continue
                        cprog = pt.synth_c_prog(cf, eq_r, [])
                        if cprog is None or not pt.check_c_prog(cf, eq_r, [], cprog):
                            continue
                        tgt = pt.eval_k3_prog_mask(fctx, cprog)
                        if tgt != 0 and (rem_2c & tgt) == 0:
                            c2_type = "found_2ring"
                            c2_witness = {"eq_r": [list(e) for e in eq_r], "eq_i": [], "tgt_bits": bin(tgt).count("1")}
                            break
                    if c2_type is not None:
                        break

        out.append({
            "cid": u,
            "name": cf.name,
            "r": r_val,
            "m": cf.m,
            "orig_eq_r": orig_eq_r,
            "orig_eq_i": orig_eq_i,
            "orig_X": orig_X,
            "n_valid_c1_int": n_valid_c1_int,
            "n_valid_c1_ring": n_valid_c1_ring,
            "min_c1_rem_bits": min_c1_rem_bits,
            "c2_type": c2_type or "needs_ge3",
            "c2_witness": c2_witness,
        })
    return out


def main() -> int:
    t0 = time.time()
    print("=" * 96, flush=True)
    print("DIRECTION 2C: MINIMAL |X| = 2 SIMPLIFICATION & |X| = 1 OBSTRUCTION LAW (113 MULTI-EDGE C)", flush=True)
    print("=" * 96, flush=True)

    act584 = [int(x) for x in (cs.SUB584_DIR / "bonus_pureRSST_active_C584_pureRSST_drop315.txt").read_text().split()]
    pool_confs = pt.load_pool_confs(ROUTE2_DIR / "unified_pool_r14_dc.txt")
    raw_cspecs = json.loads((ROUTE2_DIR / "rsst_c_specs_384.json").read_text())
    cspecs = {
        int(k): ([(int(t), int(a)) for t, a in v[0]], [(int(a), int(b)) for a, b in v[1]])
        for k, v in raw_cspecs.items()
    }
    c_cids = sorted(u for u in act584 if u in cspecs)
    multi_c = [u for u in c_cids if not (len(cspecs[u][0]) == 0 and len(cspecs[u][1]) == 1)]

    by_r = collections.defaultdict(list)
    for u in multi_c:
        meta, cf = pool_confs[u]
        eq_r, eq_i = cspecs[u]
        by_r[cf.r].append((u, cf, meta["rot"], len(eq_r), len(eq_i)))

    shards = []
    for r_val, items in sorted(by_r.items()):
        chunk = 4 if r_val >= 13 else 10
        for i in range(0, len(items), chunk):
            shards.append((r_val, items[i:i + chunk]))

    n_cpu = min(8, mp.cpu_count())
    print(f"Running {len(multi_c)} multi-edge C-reducers across {len(shards)} shards on {n_cpu} workers...", flush=True)
    results: List[Dict[str, Any]] = []
    with mp.Pool(n_cpu) as pool:
        for batch in pool.imap_unordered(_worker_c2, shards):
            results.extend(batch)
    results.sort(key=lambda x: (x["r"], x["cid"]))

    c2_counts = collections.Counter(x["c2_type"] for x in results)
    orig_x_counts = collections.Counter(x["orig_X"] for x in results)
    no_valid_c1 = sum(1 for x in results if x["n_valid_c1_int"] + x["n_valid_c1_ring"] == 0)
    no_valid_c1_int = sum(1 for x in results if x["n_valid_c1_int"] == 0)
    has_valid_c1 = len(results) - no_valid_c1

    # Count how many orig_X >= 3 dropped to |X| = 2!
    orig_ge3 = [x for x in results if x["orig_X"] >= 3]
    dropped_ge3_to_2 = [x for x in orig_ge3 if x["c2_type"] != "needs_ge3"]
    still_ge3 = [x for x in orig_ge3 if x["c2_type"] == "needs_ge3"]

    elapsed = round(time.time() - t0, 2)
    print(f"Completed in {elapsed}s:", flush=True)
    print(f"  Original |X| distribution among 113 multi-edge: {dict(sorted(orig_x_counts.items()))}", flush=True)
    print(f"  |X|=1 Obstruction diagnosis:", flush=True)
    print(f"    0 valid |X|=1 (int OR ring) contractions (purely topological): {no_valid_c1} / {len(results)}", flush=True)
    print(f"    0 valid |X|=1 interior-only contractions:                      {no_valid_c1_int} / {len(results)}", flush=True)
    print(f"    >=1 valid |X|=1 contraction exists, blocked by Kempe tangle:   {has_valid_c1} / {len(results)}", flush=True)
    print(f"  |X|=2 Simplification results: {dict(c2_counts)}", flush=True)
    print(f"  Orig |X| >= 3 ({len(orig_ge3)}) -> simplified to |X| = 2: {len(dropped_ge3_to_2)} / {len(orig_ge3)}; strictly >= 3: {len(still_ge3)}", flush=True)
    if dropped_ge3_to_2:
        print(f"  Sample simplified (orig >= 3 -> |X|=2): {[(x['cid'], x['name'], x['orig_X'], x['c2_type']) for x in dropped_ge3_to_2[:10]]}", flush=True)

    out_path = HERE / "classify_min_c_contractions_summary.json"
    out_path.write_text(json.dumps({
        "n_multi_c": len(results),
        "orig_X_counts": dict(sorted(orig_x_counts.items())),
        "no_valid_c1_any": no_valid_c1,
        "no_valid_c1_int": no_valid_c1_int,
        "kempe_blocked_c1": has_valid_c1,
        "c2_type_counts": dict(c2_counts),
        "n_orig_ge3": len(orig_ge3),
        "n_dropped_ge3_to_2": len(dropped_ge3_to_2),
        "n_strictly_ge3": len(still_ge3),
        "elapsed_s": elapsed,
        "results": results,
    }, indent=2))
    print(f"Saved: {out_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
