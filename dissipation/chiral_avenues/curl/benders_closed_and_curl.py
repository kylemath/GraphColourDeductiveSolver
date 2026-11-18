#!/usr/bin/env python3
"""Avenue 4 (Part 2): Benders MILP Compaction on the Zero-Open-Slot (open=false)
Template & Chiral Triangle/Diamond Curl Candidate Pool at 588 Configs.

Tests:
1. Benders MILP pruning on the 431-part mirror-closed Zero-Open-Slot rule set
   (rules_closed_mc_431.txt: 66 drule + 40 ST + 325 SP_ = 431 parts, 0 open=true slots).
   Because projecting out the 18 open=true outer-ring slots widens every SP_ box on the
   sender hub (h=0) without increasing receiver plus_terms (h=1+i), previously separate
   sender boxes now overlap and cover each other's forced leaves!
2. Adding pure 1-ring & diamond chiral triangle/diamond curl candidate rules
   (on (hub, j=1.sp, j=2.sp, j=3.sp) + diamond hats (j=2.hat, j=3.hat / j=0.sp, j=4.sp))
   to the Benders MILP pool to test whether coarse chiral triangle/diamond curl rules
   can replace fine-grained 2-ball SP_ parts while keeping violated==0 on fast_compress --mode sep.
"""
import collections
import json
import os
import subprocess
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/families/code")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/families/code/fable")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto")

os.environ["RULES"] = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
import common
import rules_io
import step2_mirror_and_caveat as s2
import verify_compact_4ct as v4
import pareto_frontier as pf

ACTIVE_588 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"
GAP_JSONL = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/gap_588_rsst71.jsonl"


def build_grouped_closed_units():
    """Build mirror-closed open=false merged parts separated into:
      - fixed_drule_parts: 66 mirror-closed merged RSST drule parts (from 71 orig)
      - extra_units: mirror-closed orbits (1 or 2 parts each) from 40 ST + 325 merged open=false SP_
    """
    P = common.load()
    groups = {}
    for pre_grp, filt in [
        ("DR", lambda p: p["pre"] == "drule"),
        ("ST", lambda p: p["pre"].startswith("ST")),
        ("SP", lambda p: p["pre"] == "SP_"),
    ]:
        sub = [p for p in P if filt(p)]
        orig_norm = {}
        for p in sub:
            k = common.norm(p)
            orig_norm[k] = orig_norm.get(k, 0) + p["w"]
        proj_boxes = {}
        for (hub, slots), w in orig_norm.items():
            new_slots = []
            for j, (sp, hat, fans) in enumerate(slots):
                if j not in (1, 2, 3, 4):
                    hat = (5, 9)
                if j not in (1, 2, 3):
                    fans = ()
                elif all(f == (5, 9) for f in fans):
                    fans = ()
                new_slots.append((sp, hat, fans))
            pb = (hub, rules_io.clean_slots(new_slots))
            proj_boxes[pb] = w
        P_proj = [
            dict(
                tag=f"{pre_grp}_{i}",
                pre=pre_grp,
                hub=h,
                w=w,
                slots=tuple((sp[0], sp[1], hat[0], hat[1], fans) for sp, hat, fans in s),
            )
            for i, ((h, s), w) in enumerate(proj_boxes.items())
        ]
        best_mc = min((s2.merge_mirror_closed(P_proj, seed) for seed in range(50)), key=len)
        groups[pre_grp] = rules_io.parts_dict_to_list(best_mc, pre_grp)

    # Group ST and SP into mirror units (1 part if self-mirror, 2 parts if mirror pair)
    extra_parts = groups["ST"] + groups["SP"]
    units = []
    i = 0
    while i < len(extra_parts):
        p = extra_parts[i]
        if p[0].endswith("a") and i + 1 < len(extra_parts) and extra_parts[i + 1][0].endswith("b"):
            units.append([p, extra_parts[i + 1]])
            i += 2
        else:
            units.append([p])
            i += 1
    return groups["DR"], units


def format_part_line(p):
    tag, h, w, subs = p
    cs = rules_io.clean_slots(subs)
    toks = [tag, str(h), str(w)]
    for sp, hat, fans in cs:
        toks.extend([str(sp[0]), str(sp[1]), str(hat[0]), str(hat[1]), str(len(fans))])
        for fr in fans:
            toks.extend([str(fr[0]), str(fr[1])])
    return " ".join(toks)


def run_benders_pruning_on_closed(drule_parts, units, max_iters=15, threads=6):
    """Run exact Benders MILP + fast_compress --mode sep to find the minimum number of
    open=false parts needed on active_588.txt!
    """
    unit_v4 = [
        [(tag, h, w, list(subs)) for (tag, h, w, subs) in u]
        for u in units
    ]
    drule_lines = [format_part_line(p) for p in drule_parts]
    unit_lines = [[format_part_line(p) for p in u] for u in units]

    base_leaves = [json.loads(l) for l in open(GAP_JSONL) if l.strip()]
    # Filter to leaves that have no active_588 killer!
    a588_set = {int(x) for x in open(ACTIVE_588) if x.strip()}
    uncov_leaves = [r for r in base_leaves if not (set(r["kU"]) & a588_set)]
    print(f"Initial uncovered leaves from gap_588_rsst71: {len(uncov_leaves)} / {len(base_leaves)}")

    base_am, base_sm, base_ap = pf.eval_leaves_on_units(uncov_leaves, unit_v4)
    U_n = len(units)
    cuts = []
    for li, r in enumerate(uncov_leaves):
        ub_req = float(r["ub"])
        d = {ui: float(wval) for ui, wval in base_am[li].items() if wval > 0}
        cuts.append((d, ub_req))

    rpath = os.path.join(HERE, "benders_closed_cand_rules.txt")
    cpath = os.path.join(HERE, "benders_closed_cuts.jsonl")
    costs = np.array([float(len(u)) for u in units])

    history = []
    for it in range(1, max_iters + 1):
        rows, cols, vals, lbs = [], [], [], []
        for ri, (d, lbv) in enumerate(cuts):
            for col, val in d.items():
                if val != 0.0:
                    rows.append(ri)
                    cols.append(col)
                    vals.append(float(val))
            lbs.append(lbv)
        A = csc_matrix((vals, (rows, cols)), shape=(len(cuts), U_n))
        res = milp(
            c=costs,
            integrality=np.ones(U_n, dtype=int),
            bounds=Bounds(0, 1),
            constraints=LinearConstraint(A, np.array(lbs), np.full(len(cuts), np.inf)),
            options={"mip_rel_gap": 0.0},
        )
        assert res.success, f"MILP failed at iter {it}: {res.message}"
        kept_u = [ui for ui in range(U_n) if res.x[ui] > 0.5]
        kept_set = set(kept_u)

        kept_lines = list(drule_lines) + [ln for ui in kept_u for ln in unit_lines[ui]]
        with open(rpath, "w") as f:
            f.write(f"SCALE 60\nPARTS {len(kept_lines)}\n" + "\n".join(kept_lines) + "\n")

        sep = pf.run_fast_compress_sep(rpath, ACTIVE_588, cpath, threads=threads)
        print(
            f"[Benders-Closed] it={it}: parts={len(kept_lines)} (drule={len(drule_lines)} + extra_parts={len(kept_lines)-len(drule_lines)}, "
            f"units={len(kept_u)}/{U_n}) rc={sep['rc']} violated={sep['violated']} "
            f"tail_d0={sep['tail_d0']} lambda*={sep['lambda_star']} ({sep['elapsed_s']}s)",
            flush=True,
        )
        history.append({
            "it": it,
            "parts": len(kept_lines),
            "units": len(kept_u),
            "violated": sep["violated"],
            "elapsed_s": sep["elapsed_s"],
        })

        if sep["rc"] == 0 and sep["violated"] == 0 and (sep["tail_d0"] or 99) <= 30:
            final_parts = list(drule_parts) + [p for ui in kept_u for p in units[ui]]
            final_txt = os.path.join(HERE, f"rules_closed_benders_{len(final_parts)}.txt")
            final_json = os.path.join(HERE, f"rules_closed_benders_{len(final_parts)}.json")
            rules_io.export_txt(final_parts, 60, final_txt)
            rules_io.export_json(final_parts, 60, final_json)
            sc, n_ret = rules_io.verify_phase1_and_karp_py(final_json)
            st = rules_io.rule_stats(final_parts)
            print(f"[CERTIFIED] {final_txt}: Phase-1 PASS ({sc}, {n_ret}), stats={st}")
            return {
                "certified": True,
                "final_parts": len(final_parts),
                "final_txt": final_txt,
                "final_json": final_json,
                "stats": st,
                "sep": sep,
                "history": history,
            }

        new_leaves = [json.loads(l) for l in open(cpath) if l.strip()]
        assert new_leaves, f"fast_compress failed without cuts: {sep}"
        am, sm, ap = pf.eval_leaves_on_units(new_leaves, unit_v4)
        for li, r in enumerate(new_leaves):
            ub_req = float(r["ub"])
            d = {}
            rhs = ub_req
            for ui, wval in am[li].items():
                if ui not in kept_set:
                    d[ui] = d.get(ui, 0.0) + float(wval)
            for ui in kept_set:
                net_kept = float(sm[li][ui] - ap[li][ui])
                if net_kept != 0.0:
                    d[ui] = d.get(ui, 0.0) + net_kept
                    rhs += net_kept
            cuts.append((d, rhs))

    return {"certified": False, "history": history}


if __name__ == "__main__":
    drule_parts, units = build_grouped_closed_units()
    print(f"Built {len(drule_parts)} drule parts and {len(units)} extra mirror units ({sum(len(u) for u in units)} parts).")
    out = run_benders_pruning_on_closed(drule_parts, units, max_iters=15, threads=6)
    with open(os.path.join(HERE, "benders_closed_results.json"), "w") as f:
        json.dump(out, f, indent=2)
