# D2 South-East Crossover — REPORT

## Question
Does climbing to a high-C South-East shoulder and pruning configs downward reach a cleaner basin (C < 584) than Party B's direct push from 588?

## Method
- Start bank: `active_1400.txt` = 633 RSST + 767 kc-verified (D=true) E2_CAND configs from `pool_configs.json`.
- Rules held fixed: `base_rules_588_s420.txt` (SCALE 420, **R = 604**, PARTS3B). R was NOT varied.
- Descent (`descent.py`): profile (`--k-thin 1`, d=5..8) -> configs that are never the sole killer of a leaf -> drop batch (highest id first) -> screen sep d=5..8 (halve batch on violation) -> at each milestone, unmodified `fast_compress_3b --mode sep --degs 5..11`.

## Results (full sep d=5..11, `violated=0`, tail_d0=15, rc=0)
| C | R | violations |
|---|---|---|
| 1400 | 604 | 0 (full-degree sep) |
| 1200 | 604 | 0 |
| 1000 | 604 | 0 |
| 900 | 604 | 0 |
| 750 | 604 | 0 |
| 700 | 604 | 0 |
| 633 | 604 | 0 |
| 588 | 604 | **7488 (d=9: 5088, d=10: 2304, d=11: 96)** — FAILED |

Files: `rules_c<C>_604.txt` (copy of the fixed rule file), `descent_r604/active_<C>.txt`, `descent_r604/log.json`, `measured_points.json`.

## Conclusion (negative)
- The hypothesis is **not supported**: with fixed R=604 rules, greedy pruning from the South-East shoulder stops at C=633 verified. The 588 attempt broke on d>=9 words.
- Cause: my screening only profiled/screened d=5..8, so the prune ignored d>=9 coverage. The failure is a limit of this screening, not proof that 588 is infeasible under R=604.
- Nothing here reaches C<584, or beats Party B's direct 584/573 results (which used larger R).
- No R sweep and no Benders re-solve were run, so the "R unconstrained" part of the mission is untested.

## Caveats
- `logOps` is `null` in `measured_points.json`: I did not measure operation counts (that belongs to saddle_ops).
- No fresh-context adversarial audit done; verifier-race should re-run `fast_compress_3b --mode sep` on each `descent_r604/active_<C>.txt` with the rules file.
- Next step if continued: include d=9,10 in the profile/screen, then Benders-add rules for the 588 violators.
