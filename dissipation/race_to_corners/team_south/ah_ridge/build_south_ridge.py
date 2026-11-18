#!/usr/bin/env python3
"""Build South Hill (AH-77, AHK-76, and High-Ridge) rule tables and check minimum R at C=1476, 1936."""
import collections
import json
import os
import sys
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
sys.path.insert(0, FAM_CODE)
sys.path.insert(1, BEAT_DIR)
from parts import parse as parse_parts  # noqa: E402
from mir import mirror  # noqa: E402
import verify_compact_4ct as v4  # noqa: E402

RULES_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
GAP_JSONL = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/gap_588_rsst71.jsonl"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge"


def to_v4_subs(slots):
    return [((sp_lo, sp_hi), (h_lo, h_hi), tuple(fans)) for (sp_lo, sp_hi, h_lo, h_hi, fans) in slots]


def canon_mirror_key(p):
    k1 = (p["hub"], p["w"], p["slots"])
    k2 = (p["hub"], p["w"], mirror(p, t=2, hs=1, fan="with_spoke"))
    return min(k1, k2)


def format_part(tag, hub, w, slots):
    toks = [tag, str(hub), str(w)]
    for sp_lo, sp_hi, h_lo, h_hi, fans in slots:
        toks.extend([str(sp_lo), str(sp_hi), str(h_lo), str(h_hi), str(len(fans))])
        for flo, fhi in fans:
            toks.extend([str(flo), str(fhi)])
    return " ".join(toks)


def compute_alive_matrix(leaves, units, unit_v4):
    by_wkey = collections.defaultdict(list)
    for li, r in enumerate(leaves):
        by_wkey[(r["d"], r["link"])].append(li)
    l_net = [collections.defaultdict(int) for _ in range(len(leaves))]
    for wkey, lis in by_wkey.items():
        W = v4.Window2Ball(wkey[0], [int(c) for c in wkey[1]])
        ut = []
        for ui, (u, u_v4) in enumerate(zip(units, unit_v4)):
            for p, subs in zip(u, u_v4):
                hub, w = p["hub"], p["w"]
                if W.d == hub:
                    for a in range(W.d):
                        inst = v4.fit_part(W, 0, subs, a)
                        if inst is not None:
                            ut.append((ui, "minus" if w > 0 else "plus", abs(w), inst[0], inst[1]))
                for i, L in enumerate(W.link):
                    if L == hub:
                        inst = v4.fit_part(W, 1 + i, subs, L - 2)
                        if inst is not None and (w > 0 or not inst[1]):
                            ut.append((ui, "plus" if w > 0 else "minus", abs(w), inst[0], inst[1]))
        for li in lis:
            box = {v: set(rng) for v, rng in leaves[li]["vars"]}
            for ui, pm, w_abs, conds, is_open in ut:
                alive = True
                sure = not is_open
                for vc, lo, hi in conds:
                    dom = box.get(vc, {5, 6, 7, 8, 9})
                    if not any(lo <= val <= hi for val in dom):
                        alive = False
                        sure = False
                        break
                    if not all(lo <= val <= hi for val in dom):
                        sure = False
                if alive:
                    if pm == "minus":
                        l_net[li][ui] += w_abs
                    elif pm == "plus":
                        l_net[li][ui] -= w_abs
    return l_net


def solve_r_on_bank(leaves, alive_m, active_set, drule_unit_idxs, extra_unit_idxs, units, target_parts=None):
    """Solve MILP over units for a fixed active_set. If target_parts is set, constrain sum(len(u)*x_u) == target_parts."""
    U_n = len(units)
    uncov_leaves = [li for li, r in enumerate(leaves) if not (set(r["kU"]) & active_set)]
    print(f"  Uncovered gap leaves (not killed by active_set of {len(active_set)}): {len(uncov_leaves)} / {len(leaves)}")

    rows, cols, vals, lbs = [], [], [], []
    for ri, li in enumerate(uncov_leaves):
        # ub in gap_588_rsst71.jsonl is already the remaining charge above 0 AFTER the 71 drule parts!
        # Wait: let's check if drule units are in units and whether ub includes drule or not.
        # In pareto_frontier.py, drule_lines are fixed, and gap_588_rsst71 was generated WITH drule71!
        # So we only need extra_unit_idxs to cover ub_req!
        ub_req = float(leaves[li]["ub"])
        for ui, wval in alive_m[li].items():
            if ui not in set(drule_unit_idxs) and wval != 0:
                rows.append(ri)
                cols.append(ui)
                vals.append(float(wval))
        lbs.append(ub_req)

    # Fix drule units == 1
    drule_set = set(drule_unit_idxs)
    lb_vars = np.zeros(U_n)
    ub_vars = np.ones(U_n)
    for ui in drule_set:
        lb_vars[ui] = 1.0

    # Objective: if target_parts is None, minimize total parts; else maximize total alive weight (slack!)
    costs = np.zeros(U_n)
    if target_parts is None:
        for ui, u in enumerate(units):
            costs[ui] = float(len(u))
        con_lb = np.array(lbs)
        con_ub = np.array([np.inf] * len(uncov_leaves))
    else:
        for ui, u in enumerate(units):
            hit_w = sum(alive_m[li].get(ui, 0) for li in uncov_leaves)
            costs[ui] = -float(hit_w) - 0.01 * len(u)
        eq_row = len(uncov_leaves)
        for ui, u in enumerate(units):
            rows.append(eq_row)
            cols.append(ui)
            vals.append(float(len(u)))
        con_lb = np.array(lbs + [float(target_parts)])
        con_ub = np.array([np.inf] * len(uncov_leaves) + [float(target_parts)])

    A = csc_matrix((vals, (rows, cols)), shape=(len(con_lb), U_n))
    res = milp(
        c=costs,
        integrality=np.ones(U_n, dtype=int),
        bounds=Bounds(lb_vars, ub_vars),
        constraints=LinearConstraint(A, con_lb, con_ub),
        options={"mip_rel_gap": 0.0},
    )
    assert res.success, f"MILP failed: {res.message}"
    kept_u = [ui for ui in range(U_n) if res.x[ui] > 0.5]
    n_parts = sum(len(units[ui]) for ui in kept_u)
    return kept_u, n_parts


def split_units_to_target(units, target_r):
    """Split mirror-closed units on broad spoke degree intervals [sp_lo, sp_hi] to reach target_r parts."""
    cur_parts = [p for u in units for p in u]
    # Work on unit list so mirror closure is preserved at every split!
    u_list = [list(u) for u in units]
    total = sum(len(u) for u in u_list)
    idx = 0
    # Repeatedly split units with a spoke having sp_lo < sp_hi
    changed = True
    while total < target_r and changed:
        changed = False
        new_u_list = []
        for u in u_list:
            if total >= target_r:
                new_u_list.append(u)
                continue
            # Find a spoke in u[0] with sp_lo < sp_hi
            p0 = u[0]
            split_s = None
            for si, (sp_lo, sp_hi, h_lo, h_hi, fans) in enumerate(p0["slots"]):
                if sp_lo < sp_hi and len(fans) == 0:
                    split_s = si
                    break
            if split_s is None:
                new_u_list.append(u)
                continue
            sp_lo, sp_hi, h_lo, h_hi, fans = p0["slots"][split_s]
            mid = (sp_lo + sp_hi) // 2
            # Split u[0] into two parts; if len(u)==2, split u[1] at its mirror spoke!
            if len(u) == 1:
                # Self-symmetric: splitting one spoke breaks mirror symmetry unless we add both!
                s1 = list(p0["slots"])
                s1[split_s] = (sp_lo, mid, h_lo, h_hi, fans)
                s2 = list(p0["slots"])
                s2[split_s] = (mid + 1, sp_hi, h_lo, h_hi, fans)
                p_a = dict(p0, tag=p0["tag"] + "_s1", slots=tuple(s1))
                p_b = dict(p0, tag=p0["tag"] + "_s2", slots=tuple(s2))
                # Check mirror of p_a
                ma = mirror(p_a, t=2, hs=1, fan="with_spoke")
                if ma == p_a["slots"] and mirror(p_b, t=2, hs=1, fan="with_spoke") == p_b["slots"]:
                    new_u_list.append([p_a])
                    new_u_list.append([p_b])
                    total += 1
                    changed = True
                else:
                    # Keep as a single 2-part mirror pair if total + 1 <= target_r?
                    # Actually p_a and p_b are mirrors of each other if split_s is off-axis!
                    if ma == p_b["slots"]:
                        new_u_list.append([p_a, p_b])
                        total += 1
                        changed = True
                    else:
                        new_u_list.append(u)
            elif len(u) == 2:
                p1 = u[1]
                # Find mirror spoke of split_s in p1: for anchor 2, mirror of k is (4 - k) % hub
                hub = p0["hub"]
                ms = (4 - split_s) % hub
                msp_lo, msp_hi, mh_lo, mh_hi, mfans = p1["slots"][ms]
                if (msp_lo, msp_hi) != (sp_lo, sp_hi) or len(mfans) != 0:
                    new_u_list.append(u)
                    continue
                s0a = list(p0["slots"]); s0a[split_s] = (sp_lo, mid, h_lo, h_hi, fans)
                s0b = list(p0["slots"]); s0b[split_s] = (mid + 1, sp_hi, h_lo, h_hi, fans)
                s1a = list(p1["slots"]); s1a[ms] = (sp_lo, mid, mh_lo, mh_hi, mfans)
                s1b = list(p1["slots"]); s1b[ms] = (mid + 1, sp_hi, mh_lo, mh_hi, mfans)
                pa0 = dict(p0, tag=p0["tag"] + "_s1", slots=tuple(s0a))
                pa1 = dict(p1, tag=p1["tag"] + "_s1", slots=tuple(s1a))
                pb0 = dict(p0, tag=p0["tag"] + "_s2", slots=tuple(s0b))
                pb1 = dict(p1, tag=p1["tag"] + "_s2", slots=tuple(s1b))
                new_u_list.append([pa0, pa1])
                new_u_list.append([pb0, pb1])
                total += 2
                changed = True
            else:
                new_u_list.append(u)
        u_list = new_u_list
    return [p for u in u_list for p in u]


def write_rules(path, scale, parts_list):
    with open(path, "w") as f:
        f.write(f"SCALE {scale}\nPARTS {len(parts_list)}\n")
        for p in parts_list:
            f.write(format_part(p["tag"], p["hub"], p["w"], p["slots"]) + "\n")


def main():
    scale, parts = parse_parts(RULES_588)
    raw_lines = {}
    with open(RULES_588) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("SCALE") or line.startswith("PARTS"):
                continue
            tag = line.split()[0]
            raw_lines[tag] = line

    umap = collections.defaultdict(list)
    for p in parts:
        umap[canon_mirror_key(p)].append(p)
    units = list(umap.values())
    unit_v4 = [[to_v4_subs(p["slots"]) for p in u] for u in units]
    drule_idxs = [ui for ui, u in enumerate(units) if any(p["tag"].startswith("drule") for p in u)]
    extra_idxs = [ui for ui in range(len(units)) if ui not in set(drule_idxs)]

    leaves = []
    with open(GAP_JSONL) as f:
        for line in f:
            if line.strip():
                leaves.append(json.loads(line))
    print(f"Loaded {len(leaves)} gap leaves, {len(units)} mirror units ({len(parts)} parts)")
    alive_m = compute_alive_matrix(leaves, units, unit_v4)

    for c_val in [1476, 1936]:
        apath = f"{OUT_DIR}/active_c{c_val}.txt"
        with open(apath) as f:
            aset = set(int(x.strip()) for x in f if x.strip())
        kept_min, r_min = solve_r_on_bank(leaves, alive_m, aset, drule_idxs, extra_idxs, units, target_parts=None)
        print(f"C={c_val}: MILP min R on gap leaves = {r_min} parts ({len(kept_min)} units)")
        kept_487, r_487 = solve_r_on_bank(leaves, alive_m, aset, drule_idxs, extra_idxs, units, target_parts=487)
        print(f"C={c_val}: MILP R=487 exact -> {r_487} parts ({len(kept_487)} units)")
        p487 = [p for ui in kept_487 for p in units[ui]]
        write_rules(f"{OUT_DIR}/rules_c{c_val}_487.txt", scale, p487)

    # Also build high-R localized rule tables: R=850 (for C=1936), R=1000 (for C=2200), R=1150 (for C=2400)
    for c_val, r_tgt in [(1936, 850), (2200, 1000), (2400, 1150)]:
        sp = split_units_to_target(units, r_tgt)
        write_rules(f"{OUT_DIR}/rules_c{c_val}_{len(sp)}.txt", scale, sp)
        print(f"Built localized high-R table: C={c_val}, R={len(sp)} (target {r_tgt})")


if __name__ == "__main__":
    main()
