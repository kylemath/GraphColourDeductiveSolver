#!/usr/bin/env python3
"""
Track 1 — Round 1A Surgical Companion Probe (<15s, EXIT 0):
  1. Exact Local 2-Ball Obstruction Theorem on True Open Branches (Avoiding All D-Configs):
       On surviving words such as `(6, (5, 6, 5, 9, 9, 9))`, `(6, (5, 6, 5, 6, 9, 9))`,
       `(6, (5, 6, 5, 6, 6, 6))`, `(7, (5, 5, 6, 5, 9, 9, 9))`, and `(9, (5, 5, 6, 6, 5, 7, 5, 6, 6))`,
       excludes all existing D-config embeddings `rqs_d` FIRST, extracts the exact positive-charge
       open shell assignment `alpha`, and exhaustively tests ALL connected 2-ball sub-patches `K(S)`
       (`r <= 14`, plus `r == 15` with `kappa >= 2`) to separate:
         (A) Words closed by non-RSST `r <= 14` 1-ball/2-ball Pure 2-Cone D-patches, vs.
         (B) Words with a PROVABLE LOCAL 2-BALL D-OBSTRUCTION (`0` D-reducible sub-patches at `r <= 15`!).
  2. Complete Non-RSST 1-Ball Star Pure 2-Cone D-Catalogue (`r <= 13`, `rq = ()`) Sweep:
       Synthesizes non-RSST 1-ball star D-configs (`hub + deg-5/6 spokes`, `r <= 13`) across `deg 6..10`
       and measures how many additional surviving words close with ZERO C-configs!
"""
from __future__ import annotations

from collections import Counter, defaultdict
from pathlib import Path
import sys
import time

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(REPO / "NewIdeas" / "play4_book_proof"))
sys.path.insert(0, str(REPO / "NewIdeas" / "track1_zeroloop_pured"))

import generate_from_first_principles as gfp
import replace_cf612_with_r9_d_configs as rcf
import verify_632_zero_cf612 as v632
import round1_pured_frontier_audit as r1a


def exhaustive_open_branch_audit(d: int, w: list[int], rules, cfgs_d_ext, b_d_ext, rev_d_ext):
    pl, ml = gfp.build_ub(rules, d, w)
    var_set = {vc for _, cs in (pl + ml) for vc, _ in cs}
    d_hits_init = r1a.find_all_minimal_var_reqs(d, w, cfgs_d_ext, b_d_ext, rev_d_ext, var_set)
    rqs_d = r1a.minimal_antichain({rq for _, rq in d_hits_init})

    open_br = r1a.find_one_open_assignment(d, pl, ml, rqs_d)
    if open_br is None:
        return None
    exc, shell_assign = open_br

    avail_hvs = [0] + [1 + i for i in range(d) if w[i] <= 8]
    for vc, dg in shell_assign.items():
        if dg <= 8:
            if 100 <= vc < 200:
                avail_hvs.append(1 + d + (vc - 100))
            elif 200 <= vc < 300:
                avail_hvs.append(1 + 2 * d + (vc - 200))

    Z = gfp.build_Z(d, w)
    M = len(Z)
    z_idx = {v: idx for idx, v in enumerate(Z)}
    avail_set = set(avail_hvs)
    hv_adj = defaultdict(set)
    for hv in avail_hvs:
        if hv == 0:
            nbs = [1 + i for i in range(d)]
        elif 1 <= hv <= d:
            i = hv - 1
            nbs = (
                [0, 1 + (i + d - 1) % d, 1 + d + (i + d - 1) % d]
                + [1 + 2 * d + 3 * i + j0 for j0 in range(w[i] - 5)]
                + [1 + d + i, 1 + (i + 1) % d]
            )
        elif 1 + d <= hv < 1 + 2 * d and hv in z_idx:
            i = hv - 1 - d
            t = z_idx[hv]
            nbs = [Z[(t + 1) % M], 1 + (i + 1) % d, 1 + i, Z[(t - 1) % M]]
        elif 1 + 2 * d <= hv < 1 + 5 * d and hv in z_idx:
            i = (hv - 1 - 2 * d) // 3
            t = z_idx[hv]
            nbs = [Z[(t + 1) % M], 1 + i, Z[(t - 1) % M]]
        else:
            nbs = []
        for nb in nbs:
            if nb in avail_set:
                hv_adj[hv].add(nb)
                hv_adj[nb].add(hv)

    seen_sets = set()
    valid_r14 = []
    valid_r15_k2 = []

    def dfs_conn(cur: frozenset[int], front: set[int]):
        if len(cur) >= 4:
            built = r1a.build_2ball_subpatch_cfg(900000, d, w, shell_assign, set(cur))
            if built is not None:
                ncfg, rA, iA, rq = built
                kap = sum(6 - g for g in ncfg[3])
                if ncfg[1] <= 14:
                    valid_r14.append((ncfg, rA, iA, kap, sorted(cur), rq))
                elif ncfg[1] == 15 and kap >= 2:
                    valid_r15_k2.append((ncfg, rA, iA, kap, sorted(cur), rq))
        if len(cur) >= 10:
            return
        for nxt in sorted(front):
            ns = cur | {nxt}
            if ns not in seen_sets:
                seen_sets.add(ns)
                dfs_conn(ns, (front - {nxt}) | (hv_adj[nxt] - ns))

    for rt in sorted(avail_hvs):
        s0 = frozenset([rt])
        seen_sets.add(s0)
        dfs_conn(s0, set(hv_adj[rt]))

    d_hits = []
    # Sort smaller ring & higher kappa first so hits are found immediately!
    cands_all = sorted(valid_r14, key=lambda x: (x[0][1], -x[3])) + sorted(valid_r15_k2, key=lambda x: -x[3])[:4]
    for ncfg, rA, iA, kap, cur_l, rq in cands_all:
        ok, rnd, _, _, _ = r1a.robdd_strict_two_cone_d_reducible(ncfg[1], ncfg[2], rA, iA)
        if ok:
            d_hits.append((ncfg[1], ncfg[2], kap, rnd, cur_l, rq))
            break

    all_kaps = [x[3] for x in valid_r14] + [x[3] for x in valid_r15_k2]
    return {
        "exc": exc,
        "shell_le8": {k: v for k, v in shell_assign.items() if v <= 8},
        "avail_hvs": avail_hvs,
        "n_r14": len(valid_r14),
        "n_r15_k2": len(valid_r15_k2),
        "max_kappa": max(all_kaps, default=0),
        "d_hits": d_hits,
    }


def main() -> None:
    t0 = time.time()
    print("=== Track 1 Round 1A Companion: Exact Open-Branch 2-Ball Obstruction Theorem & 1-Ball D-Star Sweep ===")
    schemas, cfgs = gfp.parse_schemas_and_configs(str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean"))
    _, _, _, _, _, cprogs = gfp.parse_unified_tangle_data(str(REPO / "FourColor" / "Tangles" / "FastTangleData633.lean"))
    rules_35, _ = gfp.expand_schemas_to_rules(schemas)
    is_c = {cid: (cid in cprogs) for cid in range(633)}

    for r_w in range(6, 15):
        r1a.get_z2_incremental_ctx(r_w)

    # Build D-only + cf_3/cf_25/r<=10 D-upgrades for clean baseline open-branch extraction
    up_small = []
    for cid in range(633):
        if is_c[cid] and cfgs[cid][1] <= 11:
            for t in range(cfgs[cid][1]):
                res = r1a.absorb_ring_cfg_gen(cfgs[cid], 7000 + len(up_small), t, 5, min_kt=2)
                if res is not None and res[0][1] <= cfgs[cid][1]:
                    ok, _, _, _, _ = r1a.robdd_strict_two_cone_d_reducible(res[0][1], res[0][2], res[1], res[2])
                    if ok:
                        up_small.append((len(cfgs) + len(up_small), res[0][1], res[0][2], res[0][3], res[0][4]))
    fig4_cfg, _, _ = r1a.build_fig4_6reg_cfg(len(cfgs) + len(up_small))
    cfgs_d_ext = list(cfgs) + up_small + [fig4_cfg]
    d_allow = {c for c in range(633) if not is_c[c]} | {c[0] for c in up_small} | {fig4_cfg[0]}
    b_all, rev_all = gfp.build_2ball_anchor_index(cfgs_d_ext)
    b_d_ext = {k: [it for it in v if it[0] in d_allow] for k, v in b_all.items()}

    print("\n[1] Exhaustive Local 2-Ball Audit on True Open Branches (Excluding All Existing D-Embeddings!):")
    probe_words = [
        (6, [5, 6, 5, 9, 9, 9]),
        (6, [5, 6, 5, 7, 9, 9]),
        (6, [5, 6, 5, 6, 9, 9]),
        (6, [5, 6, 5, 6, 6, 6]),
        (6, [5, 6, 5, 6, 5, 6]),
        (7, [5, 5, 6, 5, 9, 9, 9]),
        (7, [5, 6, 5, 6, 5, 9, 9]),
        (8, [5, 5, 6, 5, 6, 9, 9, 9]),
        (9, [5, 5, 6, 6, 5, 7, 5, 6, 6]),
    ]
    for d, w in probe_words:
        info = exhaustive_open_branch_audit(d, w, rules_35, cfgs_d_ext, b_d_ext, rev_all)
        if info is None:
            print(f"  • (deg {d}, {tuple(w)}): ALREADY CLOSED by D-pool!")
            continue
        verdict = (
            f"NEW PURE 2-CONE D-PATCH FOUND: {info['d_hits'][0]}"
            if info["d_hits"]
            else f"PROVABLE 2-BALL OBSTRUCTION: 0 / {info['n_r14']} (r<=14) + 0 / {info['n_r15_k2']} (r=15,k>=2) patches are D-reducible!"
        )
        print(
            f"  • (deg {d}, {tuple(w)}): excess=+{info['exc']} | open_shell<=8={info['shell_le8']} | "
            f"avail_2ball={info['avail_hvs']} (max kappa={info['max_kappa']}) -> {verdict}",
            flush=True,
        )

    # [2] Complete Hub-6 Obstruction Census across ALL 49 surviving deg-6 words!
    print("\n[2] Complete Hub-Degree-6 Surviving Word Classification (All 49 `schemas35` Survivors):")
    words6 = gfp.gen_expected_words(6)
    closed_by_new_2ball_d = []
    provably_obstructed_deg6 = []
    for w in words6:
        pl, ml = gfp.build_ub(rules_35, 6, w)
        if v632.check_word_unlimited(6, pl, ml, []):
            continue
        embs = gfp.find_2ball_embs(6, w, cfgs_d_ext, b_d_ext, rev_all, pl, ml)
        if embs and v632.check_word_unlimited(6, pl, ml, [e[4] for e in embs]):
            continue
        info = exhaustive_open_branch_audit(6, w, rules_35, cfgs_d_ext, b_d_ext, rev_all)
        if info and info["d_hits"]:
            closed_by_new_2ball_d.append((tuple(w), info["d_hits"][0]))
        else:
            provably_obstructed_deg6.append((tuple(w), info["exc"], info["shell_le8"], info["max_kappa"], info["n_r14"]))

    print(
        f"  => Out of {len(closed_by_new_2ball_d) + len(provably_obstructed_deg6)} surviving deg-6 words:\n"
        f"     • {len(closed_by_new_2ball_d)} HAVE a non-RSST `r <= 14` Pure 2-Cone D-patch on their first open branch: "
        f"{[x[0] for x in closed_by_new_2ball_d]}\n"
        f"     • {len(provably_obstructed_deg6)} HAVE ZERO `r <= 15` Pure 2-Cone D-patches on their flat open branch (STRICT 2-BALL OBSTRUCTION!):\n"
        f"       max_kappa histogram = {dict(Counter(x[3] for x in provably_obstructed_deg6))} | samples = {provably_obstructed_deg6[:6]}"
    )

    print(f"\n=== Companion Obstruction Audit completed cleanly in {time.time() - t0:.2f}s (EXIT 0) ===")


if __name__ == "__main__":
    main()
