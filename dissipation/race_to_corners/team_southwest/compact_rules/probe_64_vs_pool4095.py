#!/usr/bin/env python3
import json, os, re, subprocess, tempfile, time

BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
POOL_JSON = f"{BEAT_DIR}/data/pool_configs.json"
ACTIVE_633 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_633.txt"
RULES_64 = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/compact_rules"

lines = [l.strip() for l in open(RULES_64) if l.strip()]
scale_line = lines[0]
part_lines = lines[2:]
pool_data = json.load(open(POOL_JSON))["configs"]
pured_set = {c["id"] for c in pool_data if c["kind"] == "D"}

groups = {}
group_order = []
for idx, pl in enumerate(part_lines):
    tag = pl.split()[0]
    m = re.match(r"(FU_h\d+_\d+)", tag)
    gname = m.group(1) if m else tag
    if gname not in groups:
        groups[gname] = []
        group_order.append(gname)
    groups[gname].append((idx, tag, pl))

print(f"Testing {len(group_order)} rule groups ({len(part_lines)} parts) on active_633 + pool_4095...")
t0 = time.time()

# Use --mode profile --k-thin 0 --cap 0 --degs <hub> so EVERY violated leaf on active_633 is emitted with full kU!
for g in group_order:
    d_idx = {x[0] for x in groups[g]}
    hub = groups[g][0][2].split()[1]
    kept = [pl for i, pl in enumerate(part_lines) if i not in d_idx]
    with tempfile.TemporaryDirectory() as td:
        rp = os.path.join(td, "r.txt")
        op = os.path.join(td, "out.jsonl")
        with open(rp, "w") as f:
            f.write(f"{scale_line}\nPARTS {len(kept)}\n" + "\n".join(kept) + "\n")
        p = subprocess.run(
            [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", rp, "--active", ACTIVE_633,
             "--mode", "profile", "--k-thin", "0", "--cap", "0", "--degs", hub, "--out", op, "--threads", "10"],
            capture_output=True, text=True
        )
        leaves = [json.loads(l) for l in open(op) if l.strip()]
        n_leaves = len(leaves)
        n_cov_any = sum(1 for lv in leaves if len(lv["kU"]) > 0)
        n_cov_D = sum(1 for lv in leaves if any(k in pured_set for k in lv["kU"]))
        n_uncov = n_leaves - n_cov_any
        n_uncov_D = n_leaves - n_cov_D
        # Greedy hitting set size if covered!
        print(f"  {g:14s} hub={hub} parts={len(d_idx)} | raw_leaves={n_leaves:6d} | uncov_4095={n_uncov:6d} | uncov_PureD={n_uncov_D:6d}")

print(f"Done in {time.time()-t0:.2f}s")
