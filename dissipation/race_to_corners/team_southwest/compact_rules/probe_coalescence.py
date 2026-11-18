#!/usr/bin/env python3
"""Test exact box-join coalescence of (633, 64) against pool_4095 (and inspect any uncovered leaves!)."""
import json, os, re, subprocess, sys, tempfile, time
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge')
import rules_io

BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"
ACTIVE_633 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_633.txt"
RULES_64 = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/compact_rules"

scale_M, parts = rules_io.load_rules_txt(RULES_64)
pool_data = json.load(open(POOL_JSON))["configs"]
pured_set = {c["id"] for c in pool_data if c["kind"] == "D"}

def iv_inter(a, b):
    lo, hi = max(a[0], b[0]), min(a[1], b[1])
    return (lo, hi) if lo <= hi else None

def iv_join(a, b):
    return (min(a[0], b[0]), max(a[1], b[1]))

def slots_intersect(s1, s2):
    if len(s1) != len(s2): return False
    for (sp1, h1, f1), (sp2, h2, f2) in zip(s1, s2):
        if iv_inter(sp1, sp2) is None: return False
        if iv_inter(h1, h2) is None: return False
        if f1 and f2:
            if len(f1) != len(f2): return False
            for a, b in zip(f1, f2):
                if iv_inter(a, b) is None: return False
    return True

def slots_join(s1, s2):
    out = []
    for (sp1, h1, f1), (sp2, h2, f2) in zip(s1, s2):
        sp = iv_join(sp1, sp2)
        hat = iv_join(h1, h2)
        if sp[0] == sp[1] and 6 <= sp[0] <= 8 and f1 and f2 and len(f1) == len(f2):
            fans = tuple(iv_join(a, b) for a, b in zip(f1, f2))
        else:
            fans = ()
        out.append((sp, hat, fans))
    return rules_io.clean_slots(out)

def write_rules(plist, path):
    lines = [f"SCALE {scale_M}", f"PARTS {len(plist)}"]
    for i, (tag, h, w, subs) in enumerate(plist):
        cs = rules_io.clean_slots(subs)
        toks = [tag, str(h), str(w)]
        for sp, hat, fans in cs:
            toks.extend([str(sp[0]), str(sp[1]), str(hat[0]), str(hat[1]), str(len(fans))])
            for fr in fans:
                toks.extend([str(fr[0]), str(fr[1])])
        lines.append(" ".join(toks))
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")

def eval_rules_on_633(plist):
    with tempfile.TemporaryDirectory() as td:
        rp = os.path.join(td, "r.txt")
        op = os.path.join(td, "out.jsonl")
        write_rules(plist, rp)
        p = subprocess.run(
            [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", rp, "--active", ACTIVE_633,
             "--mode", "profile", "--k-thin", "0", "--cap", "0", "--out", op, "--threads", "10"],
            capture_output=True, text=True
        )
        if p.returncode == 3:
            return {"karp_fail": True}
        leaves = [json.loads(l) for l in open(op) if l.strip()]
        uncov_any = [lv for lv in leaves if len(lv["kU"]) == 0]
        uncov_D = [lv for lv in leaves if not any(k in pured_set for k in lv["kU"])]
        # Greedy hitting set in Pure-D pool if uncov_D == 0
        rem = [i for i, lv in enumerate(leaves) if any(k in pured_set for k in lv["kU"])]
        chosen_D = []
        if len(uncov_D) == 0 and leaves:
            alive = set(range(len(leaves)))
            from collections import defaultdict
            cfg_to_lvs = defaultdict(set)
            for idx_lv, lv in enumerate(leaves):
                for k in lv["kU"]:
                    if k in pured_set:
                        cfg_to_lvs[k].add(idx_lv)
            while alive:
                best_k = max(cfg_to_lvs, key=lambda k: len(cfg_to_lvs[k] & alive))
                hit = cfg_to_lvs[best_k] & alive
                if not hit: break
                chosen_D.append(best_k)
                alive -= hit
        return {
            "karp_fail": False,
            "n_leaves": len(leaves),
            "uncov_4095": len(uncov_any),
            "uncov_PureD": len(uncov_D),
            "greedy_add_PureD": len(chosen_D),
            "chosen_D": chosen_D,
        }

# Test 1: Which mirror pairs (Xa, Xb) can self-coalesce into 1 self-mirror rule with uncov_PureD == 0 in pool_4095?!
by_tag = {p[0]: (i, p) for i, p in enumerate(parts)}
seen = set()
print("=== Testing self-mirror pair coalescences (2 parts -> 1 self-symmetric part) ===")
good_self_merges = []
for idx, (tag, h, w, s) in enumerate(parts):
    if tag.endswith("a") and (tag[:-1] + "b") in by_tag:
        tb = tag[:-1] + "b"
        idx_b, (_, hb, wb, sb) = by_tag[tb]
        disj = not slots_intersect(s, sb)
        sj = slots_join(s, sb)
        cand = [p for k, p in enumerate(parts) if k not in (idx, idx_b)]
        cand.append((f"M_{tag[:-1]}", h, w, sj))
        res = eval_rules_on_633(cand)
        print(f"  {tag[:-1]:14s} (h={h}, disj={str(disj):5s}) -> leaves={res.get('n_leaves', -1):6d} uncov_4095={res.get('uncov_4095', -1):5d} uncov_D={res.get('uncov_PureD', -1):5d} +PureD={res.get('greedy_add_PureD', -1)}")
        if not res.get("karp_fail") and res["uncov_PureD"] == 0:
            good_self_merges.append((idx, idx_b, tag[:-1], h, w, sj, res["greedy_add_PureD"]))

print(f"\nFound {len(good_self_merges)} immediately Pure-D-coverable self-mirror merges in pool_4095 alone!")
