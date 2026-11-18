#!/usr/bin/env python3
import json
import sys
from fractions import Fraction

pool_raw = json.load(open("/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"))
pool = pool_raw["configs"] if isinstance(pool_raw, dict) else pool_raw
print("pool type:", type(pool_raw), "keys:" if isinstance(pool_raw, dict) else len(pool_raw), list(pool_raw.keys()) if isinstance(pool_raw, dict) else "")
max_deg_633 = max(d for c in pool[:633] for d in c["deg"])
print("Max interior degree across RSST 633:", max_deg_633)

# Now let's check what max single-edge flow f(u -> w) is possible in synth_rules_588.txt!
# In synth_rules_588.txt, each rule part has hub degree d in {5,6,7,8}, weight w in [-6..+6] (SCALE 60),
# and fires on spoke index 2 (target spoke)!
# Wait: for a fixed directed edge (u -> w) with deg(u) = du, deg(w) = dw:
# Let's upper-bound the sum of positive weights firing on (u -> w) PLUS sum of negative weights firing on (w -> u)!
with open("/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt") as f:
    lines = [ln.strip() for ln in f if ln.strip()][2:]

# Parse each part: tag, n, w, and target spoke subs[2]'s degree interval (lo, hi)
out_pos_by_pair = {}  # (du, dw_cap9) -> sum of max possible compatible weights? Let's check sum of all matching (du, dw) first
for ln in lines:
    toks = ln.split()
    tag, n, w = toks[0], int(toks[1]), int(toks[2])
    # parse n subs
    idx = 3
    subs = []
    for j in range(n):
        lo, hi, hlo, hhi, nf = int(toks[idx]), int(toks[idx+1]), int(toks[idx+2]), int(toks[idx+3]), int(toks[idx+4])
        idx += 5 + 2 * nf
        subs.append((lo, hi, hlo, hhi, nf))
    t_lo, t_hi = subs[2][0], subs[2][1]
    for dw in range(t_lo, t_hi + 1):
        out_pos_by_pair.setdefault((n, dw), []).append((w, subs))

for (du, dw), lst in sorted(out_pos_by_pair.items()):
    s_pos = sum(w for w, _ in lst if w > 0)
    s_neg = sum(w for w, _ in lst if w < 0)
    print(f"u={du} -> w={dw}: {len(lst)} parts, naive sum_pos={s_pos}/60, sum_neg={s_neg}/60")
