# basecamp (A1): Closed-Kite + Enantiopure 6+0 + fan-stripped ST_ + hull-bridged FABLE at C = 587

All numbers below come from `verify_basecamp_all.py` (fresh temp output dirs, no cache) → `basecamp_results.json`, log `verify.log`.
Active bank: `swarm_3ball/frontier/active_587_drop619.txt` (C = 587). Engines: `fast_compress --mode sep` (d=5..17) and `fast_compress_3b --mode sep` (d=5..17).

## Headline (C = 587, SCALE 60)

| Tier | Parts | Literals | R viol | mirror(R) viol | 3b (`--allow-chiral`) viol | Rules |
|---|---|---|---|---|---|---|
| **MC** strictly mirror-closed (`check_weighted_mirror_closed=True`) | **259** | 2891 | 0 | 0 | 0 | `rules/tier_mc_hull_c587_259.txt` |
| **S2** full-S² cyclic-sound (R and mirror(R)) | **254** | 2834 | 0 | 0 | 0 | `rules/tier_s2_hull_c587_254.txt` |
| **+S2** oriented chiral limit | **191** | 2073 | 0 | **1653** | 1653 | `rules/tier_plus_s2_hull_c587_191.txt` |

Baselines: published enantiopure (588, 366); first fusion pass here (587): MC 311, S2 306, +S2 210 (`rules/tier_*_311/306/210.txt`).
Mission target "< 310 full-S² parts" is met by S2 = 254 (and by the intermediate 306).

**Tier +S2 is NOT full-S² sound**: it is correct only for the oriented rule bank; `mirror(R)` has 1653 violations. It is reported as a limit, not as a full-S² result.

Closed-kite support audited on every set: 0 parts with outer hats, 0 with outer fans, 0 open anti-aligned instances.
Sphere checks (`verify_sphere_discharging_and_windows`: total = +720 at SCALE 60, `cf_u ≤ win_hi ≤ ub0`) pass for all three tiers on `T_ico`, `T_mix`, and two chiral spheres plus their reversals (chirality asserted by oriented-signature inequality, not assumed). Caveat: sphere conservation is a necessary check, and it also passes for +S² — it does not detect the +S² mirror failure; `fast_compress` does.

## Pipeline (scripts in `work/`)
1. `explore_fusion.py`, `stage1_closed_spoke_opt.py`: project `spoke_aligned` rules onto the 22-slot closed kite, strip all 128 `ST_` fans, FABLE merge → 328 parts pre-Benders. (Fixed an early weight-summing bug: identical unprojected parts must be summed before dedup.)
2. `stage2_benders_and_hull.py`: **L001+L016 joint collapse** — they are halves of one 22-slot hub; replacing both by one `MC6_L1_16_s1` pair (w=6) passes d=5..17 and removes 6 w=3 parts. Then FABLE → Benders MILP (cuts from both R and mirror(R) for S2) → FABLE: MC 311, S2 306, +S2 210. `stage2b` re-optimising spoke choices in closed space gave no further gain (324 → 324).
3. `stage2c/2d/2e`: disjoint-adjacent hull-bridge merging (24 mirror-paired bridges on MC, diff ≤ 2, each accepted only if d=5..17 pass) 311 → 263, post-hull Benders → MC 259; RAC33→SYM6 swap on L026/L118/L164 + `merge.reduce` → S2 254; +S2: 18 bridges + Benders → 191.
   Note: a first post-hull Benders failed infeasible because stale gap leaves were used after bridges merged drule boxes; fixed by regenerating leaves from the actual fixed set.

## Pareto sweep (Closed-Kite + Enantiopure S2, `pareto_587_632_results.json`)

| k budget | C | S2 parts (R and mirror(R) viol = 0) | MC parts |
|---|---|---|---|
| 0 | 587 | 254 | 259 |
| 5 | 592 | 201 | 205 |
| 10 | 597 | 170 | 174 |
| 15 | 602 | 147 | 150 |
| 20 | 607 | 130 | 132 |
| 30 | 617 | 110 | 112 |
| 45 | 627 | 94 | 96 |

The k=45 budget only needed 40 extra configs (C = 627); the optimum over all 46 missing RSST configs is the same point (94 parts). **This does not beat RSST's (633, 71) or (633, 64) in R** — it trades lower C for higher R: (627, 94) vs (633, 64/71). Only 94 vs 71/64 parts at 6 fewer configs; no claim of dominance. Reaching R ≈ 64–71 would need the C = 632/633 end with a rebuilt drule base, which was not done here. An attempted "zero-forced-leaf per RSST config" profile was discarded (parse of `--mode profile` output was all zeros ⇒ invalid; no claim made).

## Negative controls (all behaviourally fail as required)
| NC | Perturbation | Result |
|---|---|---|
| NC1 | drop essential config 315 (C=586), Tier S2, d=7 | violated = 4 |
| NC2 | remove the L026 SYM6 w=6 box from Tier S2, d=7 | violated = 12720 |
| NC3 | collapsed pair `MC6_L1_16_s1` plus L016's original w=3 parts re-added (+9 receiver overload), d=7 | violated = 66; the collapsed pair alone passes (violated = 0) |
| NC4 | also strip closed diamond hats on `ST_` (not just fans) | violated = 7398 |
| NC5 | mirror(R) of Tier +S2 on d=5..17 | violated = 1653 |
| NC6 | Tier S2 on chiral sphere with wrong receiver anchor shift | window/conservation check fails (total −480 ≠ +720) |

NC3 history: my first construction started from a file in which L016 was already collapsed, so it did not fail (violated = 0); it was rebuilt as above and now fails.
NC1/NC2/NC3 are run at d=7 only (where those failures occur).

## Limitations
- Hull bridges and Benders pruning are greedy/MILP heuristics over a fixed pool: counts are upper bounds, not optima.
- Verification is by the project's `fast_compress`/`fast_compress_3b`; no independent exact prover was added. Subagent break-attempt per integrity rule 5 is delegated to `@verifier-race`.

## Reproduce
```
python3 work/stage2_benders_and_hull.py; python3 work/stage2c_closed_hull_merge.py   # (superseded by 2d/2e)
python3 work/stage2d_finish_s2_and_plus.py;  python3 work/stage2e_save_s2_and_plus.py
python3 work/stage3_pareto_587_632.py
python3 verify_basecamp_all.py     # ~2 h, writes basecamp_results.json
```
