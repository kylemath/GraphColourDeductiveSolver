#!/usr/bin/env python3
"""Step 1 & Step 3: Exact Benders Rule-vs-Config Pareto Frontier & Negative Controls.

Traces and verifies the Pareto frontier between (588 configs, 604 rule parts) and
(633 configs, 71 RSST rule parts) using:
  1. Profile of RSST configs [0:633] and external configs [633:4095] on forced leaves
     (stage1_ext_profile.jsonl and gap_588_rsst71.jsonl).
  2. Joint Benders MILP + exact fast_compress (--mode sep) verification across:
     - k in [0, 5, 10, 15, 20, 25, 30, 35, 45] RSST configs added back to active_588
     - k in [5, 10, 20, 35] external-only pool configs [633:] added to active_588
     - Mixed RSST45 + pool[633:] comparison at k in [10, 20, 35]
     - Baselines: (588, 604), beat_633 (598, 534), and (633, 71)
  3. Independent weighted mirror closure verification (verify_compact_4ct).
  4. Negative controls (dropping 1 active config without adding rules; dropping 1 SP pair).
"""
import argparse
import collections
import json
import os
import re
import subprocess
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"
RULES_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
RULES_598 = f"{BEAT_DIR}/data/synth_rules.txt"
ACTIVE_598 = f"{BEAT_DIR}/data/synth_active.txt"
STAGE1_PROF = f"{BEAT_DIR}/data/stage1_ext_profile.jsonl"

BASE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto"
WORK_DIR = f"{BASE_DIR}/work"
PTS_DIR = f"{BASE_DIR}/pareto_points"
ACTIVE_588 = f"{WORK_DIR}/active_588.txt"
ACTIVE_633 = f"{WORK_DIR}/active_633.txt"
RULES_RSST71 = f"{WORK_DIR}/rules_rsst71.txt"
GAP_JSONL = f"{WORK_DIR}/gap_588_rsst71.jsonl"

sys.path.insert(0, FAM_CODE)
sys.path.insert(1, BEAT_DIR)
from parts import parse as parse_parts  # noqa: E402
from mir import mirror  # noqa: E402
import verify_compact_4ct as v4  # noqa: E402


def to_v4_subs(slots):
    return [((sp_lo, sp_hi), (h_lo, h_hi), tuple(fans)) for (sp_lo, sp_hi, h_lo, h_hi, fans) in slots]


def canon_mirror_key(p):
    k1 = (p["hub"], p["w"], p["slots"])
    k2 = (p["hub"], p["w"], mirror(p, t=2, hs=1, fan="with_spoke"))
    return min(k1, k2)


def verify_mirror_closure_file(rpath):
    _, ps = parse_parts(rpath)
    v4_ps = [(p["tag"], p["w"], to_v4_subs(p["slots"])) for p in ps]
    ok, bad = v4.check_weighted_mirror_closed(v4_ps)
    assert ok, f"Mirror closure failed on {rpath}: {bad}"
    extra = [p for p in ps if not p["tag"].startswith("drule")]
    d_cnt = sum(1 for p in ps if p["tag"].startswith("drule"))
    sp_cnt = sum(1 for p in extra if p["tag"].startswith("SP_"))
    stm_cnt = sum(1 for p in extra if p["tag"].startswith("STm_"))
    stp_cnt = sum(1 for p in extra if p["tag"].startswith("STp_"))
    unique_orbits = len({canon_mirror_key(p) for p in extra})
    return {
        "mirror_closed": True,
        "total_parts": len(ps),
        "drule_parts": d_cnt,
        "sp_parts": sp_cnt,
        "stm_parts": stm_cnt,
        "stp_parts": stp_cnt,
        "unique_extra_orbits": unique_orbits,
    }


def run_fast_compress_sep(rules_path, active_path, cuts_out, threads=4):
    t0 = time.time()
    cmd = [
        FAST_COMPRESS,
        "--pool", POOL_TXT,
        "--rules", rules_path,
        "--active", active_path,
        "--mode", "sep",
        "--out", cuts_out,
        "--threads", str(threads),
    ]
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = round(time.time() - t0, 2)
    karp_line, done_line = "", ""
    by_d = {}
    for line in p.stdout.splitlines():
        if line.startswith("[KARP]"):
            karp_line = line.strip()
        elif line.startswith("[DONE]"):
            done_line = line.strip()
        else:
            md = re.match(r"^\s*d=\s*(\d+)\s*\|\s*words=\s*(\d+)\s*\|\s*violated=\s*(\d+)\s*\|\s*thin=\s*(\d+)", line)
            if md:
                by_d[int(md.group(1))] = {
                    "words": int(md.group(2)),
                    "violated": int(md.group(3)),
                    "thin": int(md.group(4)),
                }
    mk = re.search(r"scale_M=(\d+)\s+parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)", karp_line)
    mdone = re.search(r"violated=(\d+)\s+thin=(\d+)", done_line)
    return {
        "rc": p.returncode,
        "elapsed_s": dt,
        "scale_M": int(mk.group(1)) if mk else None,
        "parts": int(mk.group(2)) if mk else None,
        "active_cfgs": int(mk.group(3)) if mk else None,
        "max_cp": int(mk.group(4)) if mk else None,
        "lambda_star": mk.group(5) if mk else None,
        "tail_d0": int(mk.group(6)) if mk else None,
        "violated": int(mdone.group(1)) if mdone else None,
        "thin": int(mdone.group(2)) if mdone else None,
        "by_d": by_d,
        "karp_line": karp_line,
        "done_line": done_line,
    }


def eval_leaves_on_units(leaf_list, unit_v4):
    """For each leaf, compute exact alive_minus, sure_minus, alive_plus per mirror unit."""
    by_wkey = collections.defaultdict(list)
    for li, r in enumerate(leaf_list):
        by_wkey[(r["d"], r["link"])].append(li)
    l_alive_minus = [collections.Counter() for _ in range(len(leaf_list))]
    l_sure_minus = [collections.Counter() for _ in range(len(leaf_list))]
    l_alive_plus = [collections.Counter() for _ in range(len(leaf_list))]
    for wkey, lis in by_wkey.items():
        W = v4.Window2Ball(wkey[0], [int(c) for c in wkey[1]])
        ut = []
        for ui, plist in enumerate(unit_v4):
            for _, hub, w, subs in plist:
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
            box = {v: set(rng) for v, rng in leaf_list[li]["vars"]}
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
                        l_alive_minus[li][ui] += w_abs
                        if sure:
                            l_sure_minus[li][ui] += w_abs
                    else:
                        l_alive_plus[li][ui] += w_abs
    return l_alive_minus, l_sure_minus, l_alive_plus


def benders_solve_point(
    label,
    k,
    cand_cfgs,
    a588,
    units,
    unit_v4,
    drule_lines,
    extra_lines_by_tag,
    base_leaves,
    base_am,
    threads=4,
    max_iters=8,
    ext_tiebreak=0.0,
):
    U_n = len(units)
    C_n = len(cand_cfgs)
    c_map = {cid: i for i, cid in enumerate(cand_cfgs)}

    # Initial cuts from gap_588_rsst71.jsonl (where only 71 drule + a588 were active)
    cuts = []
    for li, r in enumerate(base_leaves):
        d = {}
        ub_req = float(r["ub"])
        for ui, wval in base_am[li].items():
            d[ui] = float(wval)
        for cid in r["kU"]:
            if cid in c_map:
                d[U_n + c_map[cid]] = ub_req
        cuts.append((d, ub_req))

    rpath = f"{PTS_DIR}/{label}_rules.txt"
    apath = f"{PTS_DIR}/{label}_active.txt"
    cpath = f"{WORK_DIR}/{label}_cuts.jsonl"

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
        brow = len(cuts)
        for ci in range(C_n):
            rows.append(brow)
            cols.append(U_n + ci)
            vals.append(1.0)
        A = csc_matrix((vals, (rows, cols)), shape=(len(cuts) + 1, U_n + C_n))
        costs = np.zeros(U_n + C_n)
        for ui, u in enumerate(units):
            costs[ui] = float(len(u)) + 0.0001
        if ext_tiebreak != 0.0:
            for ci, cid in enumerate(cand_cfgs):
                if cid >= 633:
                    costs[U_n + ci] = ext_tiebreak
        res = milp(
            c=costs,
            integrality=np.ones(U_n + C_n, dtype=int),
            bounds=Bounds(0, 1),
            constraints=LinearConstraint(A, np.array(lbs + [-np.inf]), np.array([np.inf] * len(cuts) + [float(k)])),
            options={"mip_rel_gap": 0.0},
        )
        assert res.success, f"MILP failed on {label} it={it}: {res.message}"

        kept_u = [ui for ui in range(U_n) if res.x[ui] > 0.5]
        picked_c = sorted(cand_cfgs[ci] for ci in range(C_n) if res.x[U_n + ci] > 0.5)
        kept_set = set(kept_u)

        kept_lines = list(drule_lines) + [extra_lines_by_tag[p["tag"]] for ui in kept_u for p in units[ui]]
        with open(rpath, "w") as f:
            f.write(f"SCALE 60\nPARTS {len(kept_lines)}\n" + "\n".join(kept_lines) + "\n")
        act_all = sorted(set(a588) | set(picked_c))
        with open(apath, "w") as f:
            for cid in act_all:
                f.write(f"{cid}\n")

        sep = run_fast_compress_sep(rpath, apath, cpath, threads=threads)
        print(
            f"[{label}] it={it}: k_used={len(picked_c)} active={len(act_all)} parts={len(kept_lines)} "
            f"units={len(kept_u)} rc={sep['rc']} violated={sep['violated']} tail_d0={sep['tail_d0']} "
            f"lambda*={sep['lambda_star']} ({sep['elapsed_s']}s)",
            flush=True,
        )
        history.append({"it": it, "parts": len(kept_lines), "units": len(kept_u), "violated": sep["violated"], "elapsed_s": sep["elapsed_s"]})

        if sep["rc"] == 0 and sep["violated"] == 0 and (sep["tail_d0"] or 99) <= 30:
            mc = verify_mirror_closure_file(rpath)
            return {
                "label": label,
                "k_budget": k,
                "k_used": len(picked_c),
                "active_cfgs": len(act_all),
                "added_cfgs": picked_c,
                "added_ext_cfgs": [c for c in picked_c if c >= 633],
                "kept_units": len(kept_u),
                "dropped_units": U_n - len(kept_u),
                "dropped_parts": 604 - len(kept_lines),
                "rules_path": rpath,
                "active_path": apath,
                "iters": it,
                "history": history,
                "mirror_check": mc,
                "sep": sep,
            }

        new_leaves = [json.loads(l) for l in open(cpath) if l.strip()]
        assert new_leaves, f"fast_compress failed without cuts on {label}: {sep}"
        am, sm, ap = eval_leaves_on_units(new_leaves, unit_v4)
        for li, r in enumerate(new_leaves):
            ub_req = float(r["ub"])
            d = {}
            rhs = ub_req
            # Global sound cut relative to current R:
            # sum_{u notin R} am_u z_u + sum_{u in R} (sm_u - ap_u) z_u + M sum y_c >= ub_req + sum_{u in R}(sm_u - ap_u)
            for ui, wval in am[li].items():
                if ui not in kept_set:
                    d[ui] = d.get(ui, 0.0) + float(wval)
            for ui in kept_set:
                net_kept = float(sm[li][ui] - ap[li][ui])
                if net_kept != 0.0:
                    d[ui] = d.get(ui, 0.0) + net_kept
                    rhs += net_kept
            neg_sum = sum(v for v in d.values() if v < 0.0)
            M = max(ub_req, rhs - neg_sum)
            for cid in r["kU"]:
                if cid in c_map:
                    d[U_n + c_map[cid]] = M
            cuts.append((d, rhs))
    raise RuntimeError(f"Benders failed to converge within {max_iters} iters for {label}")


def profile_configs(pool, a588, rsst45, base_leaves, base_am, units):
    # Stage1 forced profile (under 71 RSST + 633 configs)
    s1_all = collections.Counter()
    s1_uniq = collections.Counter()
    for line in open(STAGE1_PROF):
        r = json.loads(line)
        for cid in r["kS"]:
            s1_all[cid] += 1
        if len(r["kS"]) == 1:
            s1_uniq[r["kS"][0]] += 1

    # Gap leaves profile (2477 leaves where 71 RSST + active_588 fails)
    gap_rsst45 = collections.Counter()
    gap_ext = collections.Counter()
    rsst45_set = set(rsst45)
    for r in base_leaves:
        for cid in r["kU"]:
            if cid in rsst45_set:
                gap_rsst45[cid] += 1
            elif cid >= 633:
                gap_ext[cid] += 1

    # Also measure how many SP_/ST_ mirror units interact with each RSST45 config's gap leaves
    rsst_profiles = []
    for cid in rsst45:
        hit_lis = [li for li, r in enumerate(base_leaves) if cid in r["kU"]]
        unit_set = set()
        for li in hit_lis:
            unit_set.update(base_am[li].keys())
        rsst_profiles.append({
            "id": cid,
            "name": pool[cid]["name"],
            "kind": pool[cid]["kind"],
            "ring": pool[cid]["ring"],
            "m": pool[cid]["m"],
            "gap_leaves_covered": len(hit_lis),
            "stage1_forced": s1_all[cid],
            "stage1_uniq_capped": s1_uniq[cid],
            "touching_sp_st_units": len(unit_set),
        })
    rsst_profiles.sort(key=lambda x: (-x["gap_leaves_covered"], x["id"]))

    ext_profiles = []
    for cid, cnt in gap_ext.most_common(30):
        ext_profiles.append({
            "id": cid,
            "name": pool[cid]["name"],
            "source": pool[cid]["source"],
            "kind": pool[cid]["kind"],
            "ring": pool[cid]["ring"],
            "m": pool[cid]["m"],
            "gap_leaves_covered": cnt,
        })

    return {
        "total_gap_leaves": len(base_leaves),
        "gap_leaves_hit_by_rsst45": sum(1 for r in base_leaves if any(c in rsst45_set for c in r["kU"])),
        "gap_leaves_hit_by_ext": sum(1 for r in base_leaves if any(c >= 633 for c in r["kU"])),
        "gap_leaves_hit_by_beat633_added10": None,
        "rsst45_profiles": rsst_profiles,
        "top_ext_profiles": ext_profiles,
        "top_a588_stage1": [
            {"id": cid, "name": pool[cid]["name"], "kind": pool[cid]["kind"], "stage1_forced": s1_all[cid]}
            for cid in sorted(a588, key=lambda x: (-s1_all[x], x))[:15]
        ],
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()

    os.makedirs(WORK_DIR, exist_ok=True)
    os.makedirs(PTS_DIR, exist_ok=True)
    t_all = time.time()

    pool = json.load(open(POOL_JSON))["configs"]
    a588 = sorted(set(int(x) for x in open(ACTIVE_588) if x.strip()))
    a598 = sorted(set(int(x) for x in open(ACTIVE_598) if x.strip()))
    rsst45 = sorted(set(range(633)) - set(a588))

    raw_lines588 = [l.strip() for l in open(RULES_588) if l.strip()]
    drule_lines = [l for l in raw_lines588[2:] if l.startswith("drule")]
    extra_lines_by_tag = {l.split()[0]: l for l in raw_lines588[2:] if not l.startswith("drule")}

    _, parts = parse_parts(RULES_588)
    extra = [p for p in parts if not p["tag"].startswith("drule")]
    by_tag = {p["tag"]: p for p in extra}
    units, seen = [], set()
    for p in extra:
        t = p["tag"]
        if t in seen:
            continue
        tm = t + "m"
        if not t.endswith("m") and tm in by_tag:
            units.append([p, by_tag[tm]])
            seen.add(t)
            seen.add(tm)
        else:
            units.append([p])
            seen.add(t)
    unit_v4 = [[(p["tag"], p["hub"], p["w"], to_v4_subs(p["slots"])) for p in u] for u in units]

    base_leaves = [json.loads(l) for l in open(GAP_JSONL) if l.strip()]
    base_am, _, _ = eval_leaves_on_units(base_leaves, unit_v4)

    prof = profile_configs(pool, a588, rsst45, base_leaves, base_am, units)
    added10 = set(a598) - set(a588)
    prof["gap_leaves_hit_by_beat633_added10"] = sum(1 for r in base_leaves if any(c in added10 for c in r["kU"]))
    print(
        f"Gap leaves: {prof['total_gap_leaves']}, RSST45 coverage={prof['gap_leaves_hit_by_rsst45']}, "
        f"Ext[633:] coverage={prof['gap_leaves_hit_by_ext']}, beat633_10 coverage={prof['gap_leaves_hit_by_beat633_added10']}",
        flush=True,
    )

    # Verify baselines
    baselines = []
    for lbl, rp, ap in [
        ("baseline_588_604", RULES_588, ACTIVE_588),
        ("baseline_598_534", RULES_598, ACTIVE_598),
        ("baseline_633_71", RULES_RSST71, ACTIVE_633),
    ]:
        sep = run_fast_compress_sep(rp, ap, f"{WORK_DIR}/{lbl}_sep.jsonl", threads=args.threads)
        mc = verify_mirror_closure_file(rp)
        assert sep["rc"] == 0 and sep["violated"] == 0
        print(f"[{lbl}] parts={mc['total_parts']} active={sep['active_cfgs']} violated={sep['violated']} tail_d0={sep['tail_d0']} ({sep['elapsed_s']}s)", flush=True)
        baselines.append({"label": lbl, "rules_path": rp, "active_path": ap, "mirror_check": mc, "sep": sep})

    # Primary RSST-45 Pareto Frontier
    rsst_frontier = []
    for k in [0, 5, 10, 15, 20, 25, 30, 35, 45]:
        res = benders_solve_point(
            f"rsst_k{k}", k, rsst45, a588, units, unit_v4, drule_lines, extra_lines_by_tag, base_leaves, base_am, threads=args.threads
        )
        rsst_frontier.append(res)

    # External-only [633:] Pareto Exploration (configs >= 633 that hit >= 1 gap leaf)
    ext_cands = sorted(set(cid for r in base_leaves for cid in r["kU"] if cid >= 633))
    ext_frontier = []
    for k in [5, 10, 20, 35]:
        res = benders_solve_point(
            f"ext_k{k}", k, ext_cands, a588, units, unit_v4, drule_lines, extra_lines_by_tag, base_leaves, base_am, threads=args.threads
        )
        ext_frontier.append(res)

    # Mixed RSST45 + External comparison (tiny tiebreak preferring external on ties to inspect overlap)
    mixed_cands = sorted(set(rsst45) | set(ext_cands))
    mixed_frontier = []
    for k in [10, 20, 35]:
        res = benders_solve_point(
            f"mixed_k{k}", k, mixed_cands, a588, units, unit_v4, drule_lines, extra_lines_by_tag, base_leaves, base_am, threads=args.threads, ext_tiebreak=-1e-6
        )
        mixed_frontier.append(res)

    # Negative Controls (Step 3)
    neg_controls = []
    # NC1: drop active config 0 (0.7322) from active_588 without adding rules (with 604 rules)
    nc1_a = f"{WORK_DIR}/neg_588_drop0.txt"
    with open(nc1_a, "w") as f:
        for cid in a588:
            if cid != 0:
                f.write(f"{cid}\n")
    sep_nc1 = run_fast_compress_sep(RULES_588, nc1_a, f"{WORK_DIR}/neg_588_drop0_sep.jsonl", threads=args.threads)
    print(f"[NC1 drop id=0 from 588_604] rc={sep_nc1['rc']} violated={sep_nc1['violated']} ({sep_nc1['elapsed_s']}s)", flush=True)
    neg_controls.append({"label": "nc1_drop_id0_from_588_604", "dropped_cfg": 0, "rules": RULES_588, "active_cfgs": 587, "sep": sep_nc1})

    # NC2: drop active config 317 (122.62420, top RSST45 killer) from active_633 with 71 RSST rules
    nc2_a = f"{WORK_DIR}/neg_633_drop317.txt"
    with open(nc2_a, "w") as f:
        for cid in range(633):
            if cid != 317:
                f.write(f"{cid}\n")
    sep_nc2 = run_fast_compress_sep(RULES_RSST71, nc2_a, f"{WORK_DIR}/neg_633_drop317_sep.jsonl", threads=args.threads)
    print(f"[NC2 drop id=317 from 633_71] rc={sep_nc2['rc']} violated={sep_nc2['violated']} ({sep_nc2['elapsed_s']}s)", flush=True)
    neg_controls.append({"label": "nc2_drop_id317_from_633_71", "dropped_cfg": 317, "rules": RULES_RSST71, "active_cfgs": 632, "sep": sep_nc2})

    # NC3: drop 1 SP_ mirror pair from rsst_k35 verified solution
    k35_pt = [r for r in rsst_frontier if r["k_budget"] == 35][0]
    k35_lines = [l.strip() for l in open(k35_pt["rules_path"]) if l.strip()][2:]
    sp_tags = [l.split()[0] for l in k35_lines if l.split()[0].startswith("SP_")]
    drop_t = sp_tags[0].rstrip("m")
    drop_pair = {drop_t, drop_t + "m"}
    nc3_lines = [l for l in k35_lines if l.split()[0] not in drop_pair]
    nc3_r = f"{WORK_DIR}/neg_k35_drop_sp.txt"
    with open(nc3_r, "w") as f:
        f.write(f"SCALE 60\nPARTS {len(nc3_lines)}\n" + "\n".join(nc3_lines) + "\n")
    sep_nc3 = run_fast_compress_sep(nc3_r, k35_pt["active_path"], f"{WORK_DIR}/neg_k35_drop_sp_sep.jsonl", threads=args.threads)
    print(f"[NC3 drop {sorted(drop_pair)} from rsst_k35] rc={sep_nc3['rc']} violated={sep_nc3['violated']} ({sep_nc3['elapsed_s']}s)", flush=True)
    neg_controls.append({"label": "nc3_drop_sp_pair_from_k35", "dropped_tags": sorted(drop_pair), "rules_parts": len(nc3_lines), "active_cfgs": k35_pt["active_cfgs"], "sep": sep_nc3})

    assert sep_nc1["rc"] != 0 and sep_nc1["violated"] > 0
    assert sep_nc2["rc"] != 0 and sep_nc2["violated"] > 0
    assert sep_nc3["rc"] != 0 and sep_nc3["violated"] > 0

    out = {
        "profile": prof,
        "baselines": baselines,
        "rsst_frontier": rsst_frontier,
        "ext_frontier": ext_frontier,
        "mixed_frontier": mixed_frontier,
        "negative_controls": neg_controls,
        "total_elapsed_s": round(time.time() - t_all, 2),
    }
    out_path = f"{BASE_DIR}/pareto_results.json"
    json.dump(out, open(out_path, "w"), indent=2)
    print(f"\nAll Pareto frontier + negative control runs completed in {out['total_elapsed_s']}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
