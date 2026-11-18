#!/usr/bin/env python3
"""Final sign-off check on @tangle-induction (#107)."""

import collections
import json
import py_compile
import sys

BEAT_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
)
FULLSTACK_DIR = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0"
)
FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
TANGLE_DIR = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction"

sys.path.insert(0, TANGLE_DIR)
sys.path.insert(1, BEAT_DIR)
sys.path.insert(2, FULLSTACK_DIR)
sys.path.insert(3, FAM_CODE)

import analyze_tangle_induction as ati
from canon import cfg_from_pool

POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"
ACTIVE_588_TXT = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"

py_compile.compile(f"{TANGLE_DIR}/analyze_tangle_induction.py", doraise=True)

cfgs = json.load(open(POOL_JSON))["configs"]
active_588_set = {int(x.strip()) for x in open(ACTIVE_588_TXT) if x.strip()}

ladders = collections.defaultdict(lambda: collections.defaultdict(set))
zero_caps = collections.defaultdict(set)
for i in range(4095):
    c = cfgs[i]
    for is_mir in (False, True):
        cm = ati.mirror_config(c) if is_mir else c
        rm = cfg_from_pool(cm)
        dcuts = ati.get_dir_cuts(cm, rm)
        if not dcuts:
            continue
        L_by_d = [ati.extract_cap_left(cm, d) for d in dcuts]
        R_by_d = [ati.extract_cap_right(cm, d) for d in dcuts]
        for idx_d in range(len(dcuts)):
            zero_caps[(L_by_d[idx_d], R_by_d[idx_d])].add(i)
        n_d = len(dcuts)
        adj_M = collections.defaultdict(list)
        for a in range(n_d):
            da = dcuts[a]
            for b in range(n_d):
                db = dcuts[b]
                if {da["u"], da["v"]} != {db["u"], db["v"]} and da["L_int"] < db["L_int"] and db["R_int"] < da["R_int"]:
                    mo = ati.extract_bimodule_exact(cm, da, db)
                    ladders[(L_by_d[a], mo, R_by_d[b])][1].add(i)
                    adj_M[(a, mo)].append(b)
        for (a, mo), b_list in list(adj_M.items()):
            cur_nodes = list(b_list)
            pwr = 1
            while cur_nodes:
                nxt_nodes = []
                for x in cur_nodes:
                    for y in adj_M.get((x, mo), ()):
                        ladders[(L_by_d[a], mo, R_by_d[y])][pwr + 1].add(i)
                        nxt_nodes.append(y)
                cur_nodes = nxt_nodes
                pwr += 1

for (L_o, mo, R_o), k_map in ladders.items():
    if (L_o, R_o) in zero_caps:
        k_map[0] |= zero_caps[(L_o, R_o)]

for label, pred, exp_0, exp_max2, exp_pos in [
    ("active_588", lambda idx: idx in active_588_set, 532, 228, 203),
    ("rsst_633", lambda idx: idx < 633, 571, 242, 217),
    ("all_4095", lambda idx: True, 3764, 1510, 1307),
]:
    c0, cm2, cp = set(), set(), set()
    for _, k_map in ladders.items():
        filt = {k: {idx for idx in s if pred(idx)} for k, s in k_map.items()}
        filt = {k: s for k, s in filt.items() if s}
        if len(filt) >= 2:
            for s in filt.values():
                c0 |= s
            if max(filt.keys()) >= 2:
                for s in filt.values():
                    cm2 |= s
        filt_pos = {k: s for k, s in filt.items() if k >= 1}
        if len(filt_pos) >= 2:
            for s in filt_pos.values():
                cp |= s
    print(f"{label}: k>=0={len(c0)}, maxK>=2={len(cm2)}, k>=1={len(cp)}")
    assert (len(c0), len(cm2), len(cp)) == (exp_0, exp_max2, exp_pos)

print("[OK] All #107 ladder breakdown numbers & py_compile verified 100%!")
