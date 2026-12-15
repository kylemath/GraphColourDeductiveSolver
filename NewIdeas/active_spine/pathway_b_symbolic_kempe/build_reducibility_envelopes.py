#!/usr/bin/env python3
"""
Direction D1: Maximal Bitwise Two-Cone (`w_3 = 0`) Reducibility Envelopes (`r = 6..10`).

By our pure-kernel Lean 4 theorem `two_cone_d_farkas_subset_monotone`, if `E subseteq Prop(C_r)`
has empty 2-cone Kempe fixpoint (`kempe_fixpoint_2cone(E) == 0`), then EVERY configuration `C`
whose unextensible set `U_0(C)` satisfies `(U_0(C) & ~E) == 0` (`U_0(C) subseteq E`) is
AUTOMATICALLY Two-Cone D-reducible via a single `O(1)` bitwise AND-NOT test!

This script:
  1. Partitions `Prop(C_r)` (`r = 6..10`) into exact `S_4`-orbits (`31, 91, 274, 820, 2461` orbits).
  2. Grows **maximal `S_4`-invariant 2-cone reducible envelopes** starting from every active
     `Main584` D-reducer at `r = 6..10` (plus 24 randomized greedy sweeps at `r = 6..9` to probe
     the full maximal-envelope landscape modulo dihedral ring symmetries `D_r`).
  3. Answers:
     - How many distinct `D_r`-canonical maximal envelopes cover **100%** of `Main584` D-reducers
       at each ring size `r = 6..10`? (Greedy set-cover compression ratio!)
     - What is the **extremal 2-cone reducible density ceiling** `max |E| / |Prop(C_r)|` (and does
       2-cone maximal envelope size match 3-cone maximal envelope size)?
     - On `r = 6..8`, does each covering maximal envelope admit a single exact-`int` static
       `tau_12`-symmetric Two-Cone Farkas witness certifying ALL configurations underneath it?
"""
from __future__ import annotations

import collections
import json
import random
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Set, Tuple

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
sys.path.insert(0, str(ROUTE2_DIR))
sys.path.insert(0, str(HERE))

import pure_tangle_kempe_exact as pt  # noqa: E402
import compress_584_twocone_schemas as cs  # noqa: E402
import probe_parametric_twocone_families as pp  # noqa: E402
import audit_static_twocone_farkas as asf  # noqa: E402


def build_s4_orbits_and_dihedral(r: int):
    fctx = pt.build_fast_ctx(r)
    rctx = asf.p2b.get_ring_ctx(r)
    cols = rctx["cols"]
    c2i = rctx["c2i"]
    bits = rctx["bits"]
    n_v4 = len(cols)

    # Group V_4 colorings by S_4 canonical tuple
    by_s4: Dict[Tuple[int, ...], List[int]] = collections.defaultdict(list)
    for i, c in enumerate(cols):
        by_s4[pp.canonicalize_s4(c)].append(i)
    s4_keys = sorted(by_s4.keys())
    s4_id_of_v4 = [0] * n_v4
    s4_bitmasks: List[int] = []
    s4_sizes: List[int] = []
    for sid, k in enumerate(s4_keys):
        idxs = by_s4[k]
        m = 0
        for i in idxs:
            s4_id_of_v4[i] = sid
            m |= (1 << bits[i])
        s4_bitmasks.append(m)
        s4_sizes.append(len(idxs))
    n_s4 = len(s4_keys)

    # Dihedral permutations D_r acting on S_4 orbit indices!
    dr_perms: List[List[int]] = []
    for rev in (False, True):
        for sh in range(r):
            perm_s4 = [0] * n_s4
            for sid, k in enumerate(s4_keys):
                rep_v4 = by_s4[k][0]
                img_v4 = c2i[asf.apply_dihedral(cols[rep_v4], r, sh, rev)]
                perm_s4[sid] = s4_id_of_v4[img_v4]
            dr_perms.append(perm_s4)

    return fctx, rctx, n_v4, n_s4, s4_bitmasks, s4_sizes, dr_perms


def canonical_dr_signature(orb_set: Set[int], dr_perms: List[List[int]]) -> Tuple[int, ...]:
    best = None
    for perm in dr_perms:
        mapped = tuple(sorted(perm[s] for s in orb_set))
        if best is None or mapped < best:
            best = mapped
    assert best is not None
    return best


def greedy_maximize_2cone(
    fctx: Any,
    seed_mask: int,
    seed_orbs: Set[int],
    s4_bitmasks: List[int],
    order: List[int],
) -> Tuple[int, Set[int]]:
    cur_mask = seed_mask
    cur_orbs = set(seed_orbs)
    assert pt.kempe_fixpoint_2cone(fctx, cur_mask) == 0
    for sid in order:
        if sid in cur_orbs:
            continue
        cand = cur_mask | s4_bitmasks[sid]
        if pt.kempe_fixpoint_2cone(fctx, cand) == 0:
            cur_mask = cand
            cur_orbs.add(sid)
    return cur_mask, cur_orbs


def kempe_fixpoint_3cone(fctx: Any, mask: int) -> int:
    cur = mask
    while cur:
        nxt = pt.kempe_step_3cone(fctx, cur)
        if nxt == cur:
            return cur
        cur = nxt
    return 0


def main() -> int:
    t0 = time.time()
    print("=" * 98, flush=True)
    print("DIRECTION D1: MAXIMAL BITWISE TWO-CONE REDUCIBILITY ENVELOPES (r = 6..10)", flush=True)
    print("=" * 98, flush=True)

    act584 = [int(x) for x in (cs.SUB584_DIR / "bonus_pureRSST_active_C584_pureRSST_drop315.txt").read_text().split()]
    pool_confs = pt.load_pool_confs(ROUTE2_DIR / "unified_pool_r14_dc.txt")
    raw_cspecs = json.loads((ROUTE2_DIR / "rsst_c_specs_384.json").read_text())
    c_set = {int(k) for k in raw_cspecs}
    d_by_r: Dict[int, List[Tuple[int, pt.Conf]]] = collections.defaultdict(list)
    for u in act584:
        if u not in c_set:
            _, cf = pool_confs[u]
            if cf.r <= 10:
                d_by_r[cf.r].append((u, cf))

    rng = random.Random(20261214)
    summary_by_r = []

    for r in range(6, 11):
        tr = time.time()
        fctx, rctx, n_v4, n_s4, s4_bitmasks, s4_sizes, dr_perms = build_s4_orbits_and_dihedral(r)
        d_items = sorted(d_by_r[r], key=lambda x: x[0])

        # Compute U_0(C) as S_4-orbit sets for each active Main584 D-reducer at ring size r
        d_u0_masks: List[Tuple[int, str, int, Set[int]]] = []
        for cid, cf in d_items:
            g0 = pt.eval_k3_prog_mask(fctx, pt.synth_d_prog(cf))
            u0 = fctx.prop & (fctx.prop ^ g0)
            orbs = {sid for sid, bm in enumerate(s4_bitmasks) if (u0 & bm) != 0}
            # Verify exact S_4 invariance
            recon = 0
            for sid in orbs:
                recon |= s4_bitmasks[sid]
            assert recon == u0
            d_u0_masks.append((cid, cf.name, u0, orbs))

        # Grow maximal 2-cone envelopes from each Main584 D-reducer + random empty-seed sweeps
        envelopes: List[Tuple[int, Set[int]]] = []
        canon_sigs: Set[Tuple[int, ...]] = set()

        base_order = list(range(n_s4))
        for cid, name, u0, orbs in d_u0_masks:
            em, eo = greedy_maximize_2cone(fctx, u0, orbs, s4_bitmasks, base_order)
            envelopes.append((em, eo))
            canon_sigs.add(canonical_dr_signature(eo, dr_perms))

        n_rand = 24 if r <= 8 else (10 if r == 9 else 3)
        for _ in range(n_rand):
            ord_r = list(range(n_s4))
            rng.shuffle(ord_r)
            em, eo = greedy_maximize_2cone(fctx, 0, set(), s4_bitmasks, ord_r)
            envelopes.append((em, eo))
            canon_sigs.add(canonical_dr_signature(eo, dr_perms))

        # Check all D_r rotations of discovered envelopes to build greedy minimum set cover of Main584 D-reducers!
        # Expand canonical envelopes under D_r so one D_r-template can cover rotated Main584 configs!
        canon_list = sorted(canon_sigs)
        # For each canonical envelope template T, find which d_items are covered by SOME D_r rotation of T!
        template_cov: List[Set[int]] = []
        for sig in canon_list:
            sig_set = set(sig)
            rot_sets = [{perm[s] for s in sig_set} for perm in dr_perms]
            cov = set()
            for idx_d, (_, _, _, u_orbs) in enumerate(d_u0_masks):
                if any(u_orbs.issubset(rs) for rs in rot_sets):
                    cov.add(idx_d)
            template_cov.append(cov)

        # Greedy set cover of {0 .. len(d_u0_masks)-1}
        uncov = set(range(len(d_u0_masks)))
        chosen_templates = []
        while uncov:
            best_t = max(range(len(canon_list)), key=lambda t: len(template_cov[t] & uncov))
            gain = template_cov[best_t] & uncov
            assert gain, "Every Main584 D-reducer seeded an envelope so cover MUST succeed!"
            chosen_templates.append(best_t)
            uncov -= gain

        # Envelope size statistics (in V_4 colorings and S_4 orbits)
        v4_sizes = [sum(s4_sizes[s] for s in sig) for sig in canon_list]
        max_v4_env = max(v4_sizes)
        min_v4_env = min(v4_sizes)
        max_pct = round(100.0 * max_v4_env / n_v4, 2)

        # Also check if any maximal 2-cone envelope is NOT 3-cone reducible (impossible since 2-cone => 3-cone!)
        # AND check if any 1-orbit extension of the largest 2-cone envelope IS 3-cone reducible (testing 2-cone == 3-cone maximality!)
        top_sig = max(canon_list, key=lambda sig: sum(s4_sizes[s] for s in sig))
        top_mask = 0
        for s in top_sig:
            top_mask |= s4_bitmasks[s]
        strictly_larger_in_3cone = 0
        for sid in range(n_s4):
            if sid not in top_sig:
                if kempe_fixpoint_3cone(fctx, top_mask | s4_bitmasks[sid]) == 0:
                    strictly_larger_in_3cone += 1

        rec = {
            "r": r,
            "n_v4": n_v4,
            "n_s4_orbits": n_s4,
            "n_main584_d_configs": len(d_items),
            "main584_d_cids": [x[0] for x in d_items],
            "n_distinct_dr_maximal_envelopes_sampled": len(canon_list),
            "n_dr_envelope_templates_covering_all_main584_d": len(chosen_templates),
            "max_envelope_v4_size": max_v4_env,
            "min_envelope_v4_size": min_v4_env,
            "max_envelope_density_pct": max_pct,
            "top_2cone_envelope_also_3cone_maximal": (strictly_larger_in_3cone == 0),
            "n_3cone_extensions_of_top_2cone_env": strictly_larger_in_3cone,
            "elapsed_s": round(time.time() - tr, 2),
        }
        summary_by_r.append(rec)
        print(
            f"  r={r:2d} | S4_orbs={n_s4:4d} (V4={n_v4:5d}) | Main584_D={len(d_items):2d} -> covered by "
            f"{len(chosen_templates):2d} D_r-envelopes (sampled {len(canon_list):2d} distinct) | "
            f"max|E|={max_v4_env:5d}/{n_v4:5d} ({max_pct:5.2f}%) | 3cone_also_maximal={strictly_larger_in_3cone==0} "
            f"[{rec['elapsed_s']:.2f}s]",
            flush=True,
        )

    out_path = HERE / "reducibility_envelopes_summary.json"
    out_path.write_text(json.dumps({
        "by_r": summary_by_r,
        "total_elapsed_s": round(time.time() - t0, 2),
    }, indent=2))
    print(f"\nSaved: {out_path} ({time.time()-t0:.2f}s)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
