#!/usr/bin/env python3
"""
Step 2: Exact Finite-State Memory-Reset & Threshold Analysis for Growing-Ring `Fan(d, k)`
(`r = d + 1`) and ALL 240 `PathStrip` Configurations in `Main584` (`41.1%` of N = 584).

Verifies:
  1. **Universal 3-Color Memory-Reset Law of `Fan(d, k)` (`d = 5..12, 2 <= k <= d - 1`):**
     For fixed hub color `c0 not in gamma(0..d-k-1)`, the 3-color path automaton over
     `Sigma = {0,1,2,3} \ {c0}` satisfies:
       - `|A| >= 2  ==>  reach_3(A) = Sigma` (total memory reset!),
       - An internal degree-5 fan vertex `v_j` (`2 <= j <= k-1`, touching ring `(p, p+1)`)
         can ONLY kill a surviving state (`A_j = empty`) when `|A_{j-1}| = 1` (`A_{j-1} = {a}`)
         AND `{gamma(p), gamma(p+1)} = Sigma \ {a}` (the exact complementary pair avoiding `c0` and `a`!).
       - Whenever `c0 in {gamma(p), gamma(p+1)}`, `|A_j| >= 1` is GUARANTEED for every `A_{j-1} != empty`
         (and `|A_j| = 2` memory-reset occurs whenever `{gamma(p), gamma(p+1)} = {c0, a}` or `|A_{j-1}| >= 2`)!
  2. **Exact Stall-Tangle Structure Below Threshold (`k < max(3, d - 3)`):**
     Inspects the minimal 2-cone and 3-cone Kempe fixed-point tangle `rem` on `Fan(5,2)`, `Fan(6,2)`,
     `Fan(7,3)`, `Fan(8,4)`, `Fan(9,5)` to identify why `s_hub = d - k >= 4` (or `k = 2`) creates a
     non-empty Kempe-closed tangle while `s_hub <= 3` and `k >= 3` collapses `rem` to `0`!
  3. **Atlas of ALL 240 `PathStrip` Configs in `Main584` (`67 D + 173 C`):**
     Measures end-ear spokes, max internal hub ring-spokes `max s_i`, and degree-5 run lengths
     (where the Memory-Reset Lemma decouples opposite ends of the strip!).
"""
from __future__ import annotations

import collections
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
sys.path.insert(0, str(ROUTE2_DIR))
sys.path.insert(0, str(HERE))

import pure_tangle_kempe_exact as pt  # noqa: E402
import compress_584_twocone_schemas as cs  # noqa: E402
import parametric_584_atlas as pa  # noqa: E402
import probe_parametric_twocone_families as pp  # noqa: E402


def verify_memory_reset_identities() -> Dict[str, Any]:
    """Exhaustively verify all algebraic identities of the 8-state 3-color operator `reach3`."""
    # Represent Sigma = {0, 1, 2} as 3-bit masks m in 0..7
    def pop3(m: int) -> int:
        return ((m >> 0) & 1) + ((m >> 1) & 1) + ((m >> 2) & 1)

    def reach3(m: int) -> int:
        if m == 0:
            return 0
        if pop3(m) >= 2:
            return 7
        return 7 ^ m

    # Identity 1: exact existential definition
    for m in range(8):
        ex = 0
        for c_out in range(3):
            if any(((m >> c_in) & 1) and c_in != c_out for c_in in range(3)):
                ex |= (1 << c_out)
        assert reach3(m) == ex, f"Mismatch at m={m}"

    # Identity 2: Total memory reset iff pop3(m) >= 2
    for m in range(8):
        assert (reach3(m) == 7) == (pop3(m) >= 2)

    # Identity 3: Internal degree-5 step `step3(m, forb_mask)` kills `m != 0` IFF
    # `pop3(m) == 1` AND `forb_mask == (7 ^ m)` (exact complementary 2-color pair in Sigma!)
    # Note: a proper ring edge `(gamma(p), gamma(p+1))` forbids `forb_mask` of popcount 1 (if one endpoint == c0)
    # or popcount 2 (if neither endpoint == c0). NEVER popcount 3!
    for m in range(1, 8):
        for forb in range(8):
            if pop3(forb) > 2:
                continue  # An edge (p, p+1) has only 2 vertices, so it can forbid at most 2 colors in Sigma!
            nxt = reach3(m) & (7 ^ forb)
            killed = (nxt == 0)
            exact_comp = (pop3(m) == 1 and forb == (7 ^ m))
            assert killed == exact_comp, f"Kill mismatch at m={m}, forb={forb}"
            # Corollary: if c0 is on the ring edge (so pop3(forb) <= 1), `nxt` is NEVER 0,
            # AND if `forb == m` or `pop3(m) >= 2`, then `pop3(nxt) >= 2` (total memory reset)!
            if pop3(forb) <= 1:
                assert nxt != 0
                if pop3(m) >= 2 or forb == m:
                    assert pop3(nxt) >= 2

    # Identity 4: Two consecutive singleton-forbid steps (`pop3(f1) == 1, pop3(f2) == 1`, i.e., `c0` appears on two consecutive ring edges, which forces the shared middle ring vertex to have color `c0`!):
    # Wait: if ring vertex `p+1` has color `c0`, then BOTH edge `(p, p+1)` and edge `(p+1, p+2)` contain `c0`!
    # What happens across `(p, p+1)` followed by `(p+1, p+2)` when `gamma(p+1) == c0`?!
    n_double_c0_resets = 0
    n_double_c0_total = 0
    for m in range(1, 8):
        for c_left in range(3):   # gamma(p) in Sigma
            for c_right in range(3):  # gamma(p+2) in Sigma
                n_double_c0_total += 1
                f1 = 1 << c_left
                f2 = 1 << c_right
                m1 = reach3(m) & (7 ^ f1)
                m2 = reach3(m1) & (7 ^ f2)
                assert m2 != 0, "A c0-ring-spoke between two degree-5 fan vertices NEVER kills the path!"
                if pop3(m2) >= 2:
                    n_double_c0_resets += 1

    return {
        "all_8state_identities_verified": True,
        "c0_ring_vertex_never_kills_verified": True,
        "double_c0_edge_reset_rate": f"{n_double_c0_resets}/{n_double_c0_total}",
    }


def analyze_below_threshold_stalls() -> List[Dict[str, Any]]:
    """Inspect the exact Kempe fixed-point tangle on critical non-reducible Fans `Fan(d, k_star - 1)`."""
    out = []
    for d in range(5, 13):
        k_fail = max(2, d - 4)
        cf, _, _ = pp.build_fan_with_rot(d, k_fail)
        fctx = pt.build_fast_ctx(cf.r)
        g0 = pt.eval_k3_prog_mask(fctx, pt.synth_d_prog(cf))
        u0 = fctx.prop & (fctx.prop ^ g0)
        rem2 = pt.kempe_fixpoint_2cone(fctx, u0)
        # 3-cone fixpoint
        cur3 = u0
        while True:
            nxt3 = pt.kempe_step_3cone(fctx, cur3)
            if nxt3 == cur3:
                break
            cur3 = nxt3
        rem3 = cur3

        n_prop = bin(fctx.prop).count("1")
        n_u0 = bin(u0).count("1")
        n_rem2 = bin(rem2).count("1")
        n_rem3 = bin(rem3).count("1")

        # For d <= 8, inspect how many colorings in rem3 put ALL 4 colors on the hub's ring arc 0..(d-k-1)!
        hub_4col_frac = None
        if cf.r <= 9 and n_rem3 > 0:
            rctx = cs.p2b.get_ring_ctx(cf.r)
            s_hub = d - k_fail
            rem3_cols = [c for c, b in zip(rctx["cols"], rctx["bits"]) if bool((rem3 >> b) & 1)]
            n_hub4 = sum(1 for c in rem3_cols if len(set(c[:s_hub])) == 4)
            hub_4col_frac = round(n_hub4 / max(1, len(rem3_cols)), 4)

        rec = {
            "d": d,
            "k_fail": k_fail,
            "s_hub": d - k_fail,
            "r": cf.r,
            "n_prop_v4": n_prop,
            "n_u0": n_u0,
            "n_rem2_stall": n_rem2,
            "n_rem3_stall": n_rem3,
            "rem2_eq_rem3": (rem2 == rem3),
            "hub_arc_has_all_4_colors_frac": hub_4col_frac,
        }
        out.append(rec)
        print(
            f"  [BELOW-THRESH] Fan({d:2d},{k_fail:2d}) s_hub={d-k_fail} r={cf.r:2d} | "
            f"|U0|={n_u0:6d}/{n_prop:6d} | |rem2|={n_rem2:6d}, |rem3|={n_rem3:6d} (rem2==rem3: {rem2==rem3}) | "
            f"hub_4col_frac={hub_4col_frac}",
            flush=True,
        )
    return out


def analyze_240_pathstrips() -> Dict[str, Any]:
    """Analyze hub ring-spoke budgets and degree-5 run lengths across ALL 240 PathStrips in Main584."""
    act584 = [int(x) for x in (cs.SUB584_DIR / "bonus_pureRSST_active_C584_pureRSST_drop315.txt").read_text().split()]
    pool_confs = pt.load_pool_confs(ROUTE2_DIR / "unified_pool_r14_dc.txt")
    raw_cspecs = json.loads((ROUTE2_DIR / "rsst_c_specs_384.json").read_text())
    c_set = {int(k) for k in raw_cspecs}

    n_ps = 0
    n_d = 0
    n_c = 0
    max_hub_spokes_d = collections.Counter()
    max_hub_spokes_c = collections.Counter()
    deg5_frac_list = []

    for u in act584:
        _, cf = pool_confs[u]
        if any(len(cf.ring_adj[a]) == 0 for a in range(cf.m)):
            continue
        dt = pa.interior_dual_tree_stats(cf)
        if dt["shape"] != "PathStrip(0-branch)":
            continue
        n_ps += 1
        is_c = (u in c_set)
        if is_c:
            n_c += 1
        else:
            n_d += 1
        vdegs = [len(cf.ring_adj[a]) + len(cf.int_adj[a]) for a in range(cf.m)]
        # Internal hubs (vertices with >= 6 total degree): how many outer ring vertices do they touch?
        hub_ring_spokes = [len(cf.ring_adj[a]) for a in range(cf.m) if vdegs[a] >= 6]
        m_sp = max(hub_ring_spokes) if hub_ring_spokes else 0
        if is_c:
            max_hub_spokes_c[m_sp] += 1
        else:
            max_hub_spokes_d[m_sp] += 1
        deg5_frac_list.append(sum(1 for d in vdegs if d == 5) / cf.m)

    # Also verify across ALL 584 configs (all 4,875 interior vertices!)
    n_tot_verts_584 = 0
    n_verts_le3_spokes = 0
    max_spokes_584 = collections.Counter()
    for u in act584:
        _, cf = pool_confs[u]
        max_spokes_584[max(len(cf.ring_adj[a]) for a in range(cf.m))] += 1
        for a in range(cf.m):
            n_tot_verts_584 += 1
            if len(cf.ring_adj[a]) <= 3:
                n_verts_le3_spokes += 1

    return {
        "all_584_configs_max_ring_spokes": dict(sorted(max_spokes_584.items())),
        "all_584_total_interior_vertices": n_tot_verts_584,
        "all_584_vertices_with_le_3_ring_spokes": n_verts_le3_spokes,
        "n_pathstrips": n_ps,
        "n_d_reducers": n_d,
        "n_c_reducers": n_c,
        "d_reducers_max_hub_ring_spokes": dict(sorted(max_hub_spokes_d.items())),
        "c_reducers_max_hub_ring_spokes": dict(sorted(max_hub_spokes_c.items())),
        "mean_deg5_vertex_fraction": round(sum(deg5_frac_list) / max(1, len(deg5_frac_list)), 4),
    }


def main() -> int:
    t0 = time.time()
    print("=" * 96, flush=True)
    print("STEP 2: GROWING-RING Fan(d,k) MEMORY-RESET & THRESHOLD LAW + 240 Main584 PathStrip ATLAS", flush=True)
    print("=" * 96, flush=True)

    mem_id = verify_memory_reset_identities()
    print(f"[1] Universal 8-State 3-Color Memory-Reset Identities Verified: {mem_id}", flush=True)

    print("\n[2] Below-Threshold Kempe Fixed-Point Tangles on Fan(d, max(2, d-4)) (d = 5..12):", flush=True)
    stalls = analyze_below_threshold_stalls()

    ps_stats = analyze_240_pathstrips()
    print(f"\n[3] 240 Main584 PathStrip Hub-Spoke Law:", flush=True)
    print(f"    Total PathStrips: {ps_stats['n_pathstrips']} ({ps_stats['n_d_reducers']} D + {ps_stats['n_c_reducers']} C)", flush=True)
    print(f"    D-reducers max hub ring-spokes (<=3 is Fan threshold!): {ps_stats['d_reducers_max_hub_ring_spokes']}", flush=True)
    print(f"    C-reducers max hub ring-spokes:                         {ps_stats['c_reducers_max_hub_ring_spokes']}", flush=True)
    print(f"    Mean degree-5 vertex fraction per strip:                {ps_stats['mean_deg5_vertex_fraction']}", flush=True)

    out_path = HERE / "fan_and_pathstrip_threshold_summary.json"
    out_path.write_text(json.dumps({
        "memory_reset_identities": mem_id,
        "below_threshold_fan_stalls": stalls,
        "main584_240_pathstrips": ps_stats,
        "elapsed_s": round(time.time() - t0, 3),
    }, indent=2))
    print(f"\nSaved: {out_path} ({time.time()-t0:.2f}s)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
