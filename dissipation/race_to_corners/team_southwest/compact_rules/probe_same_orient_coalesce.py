#!/usr/bin/env python3
"""Ultra-fast screening of disjoint same-hub box-join coalescences on (633, 64) using --degs 5,6,7,8!"""
import json, os, re, subprocess, sys, tempfile, time
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge')
import rules_io

BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"
ACTIVE_633 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_633.txt"
RULES_64 = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"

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

def box_vol_score(s):
    sc = 1
    for sp, hat, fans in s:
        sc *= (sp[1] - sp[0] + 1) * (hat[1] - hat[0] + 1)
    return sc

def write_rules(plist, path):
    lines = [f"SCALE {scale_M}", f"PARTS {len(plist)}"]
    for tag, h, w, subs in plist:
        cs = rules_io.clean_slots(subs)
        toks = [tag, str(h), str(w)]
        for sp, hat, fans in cs:
            toks.extend([str(sp[0]), str(sp[1]), str(hat[0]), str(hat[1]), str(len(fans))])
            for fr in fans:
                toks.extend([str(fr[0]), str(fr[1])])
        lines.append(" ".join(toks))
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")

def quick_sep_check(plist, degs="6,7,8"):
    with tempfile.TemporaryDirectory() as td:
        rp = os.path.join(td, "r.txt")
        op = os.path.join(td, "out.jsonl")
        write_rules(plist, rp)
        p = subprocess.run(
            [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", rp, "--active", ACTIVE_633,
             "--mode", "sep", "--degs", degs, "--out", op, "--threads", "10"],
            capture_output=True, text=True
        )
        if p.returncode == 3:
            return {"karp_fail": True}
        leaves = [json.loads(l) for l in open(op) if l.strip()] if os.path.exists(op) else []
        uncov_4095 = sum(1 for lv in leaves if len(lv["kU"]) == 0)
        uncov_D = sum(1 for lv in leaves if not any(k in pured_set for k in lv["kU"]))
        return {"karp_fail": False, "sep_leaves": len(leaves), "uncov_4095": uncov_4095, "uncov_D": uncov_D}

slot_to_idx = {(h, w, s): i for i, (tag, h, w, s) in enumerate(parts)}
orbits = []
used = set()
for i, (tag, h, w, s) in enumerate(parts):
    if i in used: continue
    ms = rules_io.mirror_slots(s)
    j = slot_to_idx.get((h, w, ms), None)
    if j is not None and j != i:
        used.add(i); used.add(j)
        orbits.append((h, w, [(i, tag, s), (j, parts[j][0], ms)]))
    else:
        used.add(i)
        orbits.append((h, w, [(i, tag, s)]))

print(f"64 parts -> {len(orbits)} orbits", flush=True)
t0 = time.time()
viable = []
near_miss = []
tested = 0
for a in range(len(orbits)):
    ha, wa, items_a = orbits[a]
    for b in range(a + 1, len(orbits)):
        hb, wb, items_b = orbits[b]
        if ha != hb or wa != wb: continue
        best_align = None
        for rev_b in ([False, True] if len(items_b) == 2 else [False]):
            ib0 = items_b[1] if rev_b else items_b[0]
            if slots_intersect(items_a[0][2], ib0[2]):
                continue
            sj0 = slots_join(items_a[0][2], ib0[2])
            if len(items_a) == 2 and len(items_b) == 2:
                ib1 = items_b[0] if rev_b else items_b[1]
                if slots_intersect(items_a[1][2], ib1[2]):
                    continue
                new_boxes = [(f"J_{a}_{b}a", ha, wa, sj0), (f"J_{a}_{b}b", ha, wa, rules_io.mirror_slots(sj0))]
                if sj0 == rules_io.mirror_slots(sj0):
                    new_boxes = [(f"J_{a}_{b}_sym", ha, wa, sj0)]
            elif len(items_a) == 1 and len(items_b) == 1:
                new_boxes = [(f"J_{a}_{b}_u", ha, wa, sj0)]
            else:
                ib_other = items_b[0] if rev_b else (items_b[1] if len(items_b)==2 else None)
                new_boxes = [(f"J_{a}_{b}_m", ha, wa, sj0)]
                if ib_other is not None:
                    new_boxes.append((ib_other[1], hb, wb, ib_other[2]))
                elif len(items_a) == 2:
                    new_boxes.append((items_a[1][1], ha, wa, items_a[1][2]))
            vol = box_vol_score(sj0)
            if best_align is None or vol < best_align[0]:
                best_align = (vol, new_boxes)
        if best_align is None:
            continue
        drop_ids = {x[0] for x in items_a} | {x[0] for x in items_b}
        saved = len(drop_ids) - len(best_align[1])
        if saved <= 0:
            continue
        cand_parts = [p for k, p in enumerate(parts) if k not in drop_ids] + best_align[1]
        degs = "6,7,8" if ha >= 6 else "5,6,7,8"
        res = quick_sep_check(cand_parts, degs=degs)
        tested += 1
        if not res["karp_fail"] and res["uncov_D"] == 0:
            viable.append((res["sep_leaves"], -saved, ha, items_a[0][1], items_b[0][1], saved, a, b))
            print(f"  [HIT!] hub={ha} save={saved} ({items_a[0][1]} + {items_b[0][1]}) -> sep_leaves={res['sep_leaves']} (uncov_D=0)", flush=True)
        elif not res["karp_fail"] and res["uncov_D"] <= 20:
            near_miss.append((res["uncov_D"], res["sep_leaves"], ha, items_a[0][1], items_b[0][1], saved, a, b))

print(f"\nDone {tested} tests in {time.time()-t0:.2f}s! Pure-D covered={len(viable)}, near-miss(<=20 uncov_D)={len(near_miss)}", flush=True)
for nm in sorted(near_miss)[:20]:
    print(f"  [NEAR] hub={nm[2]} save={nm[5]} ({nm[3]} + {nm[4]}) -> sep_leaves={nm[1]}, uncov_D_in_4095={nm[0]}", flush=True)
