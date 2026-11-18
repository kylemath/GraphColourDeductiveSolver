# Evolutionary Branch D3 (`evo_d3_576_3b`) — Status Report

Stopped immediately per coordinator recall (`#169`).

## Seed Verification
- `team_valley/sub586/rules_584_s420.txt` (`C=584, R=670`, `SCALE 420`): verified with `fast_compress_3b --mode sep` across `d=5..17` -> `violated=0`, `thin=0`, `max_cp=6`, `lambda*=6/1`, `tail_d0=15` (`77.00s`).

## In-Flight Test (Stopped at `#169`)
- Target: `team_valley/evo_d3_576_3b/active_576.txt` (`C=576`, dropping `{629, 631, 632}` from `team_valley/evo_579_3b/active_579.txt`), seeded from `rules_584_s420.txt` via `benders_valley_420.py`.
- Iter 1 (`INIT(5..11)`): `C=576, R=670`, `viol=2234` (`d=5: 17, d=6: 494, d=7: 98, d=9: 1368, d=10: 188, d=11: 69`), LP solved `active_pairs=177, R=1019`.
- Iter 2 (`HOT(176w)`): `C=576, R=1019`, `viol=1630` (`d=5: 168, d=6: 145, d=7: 72, d=9: 1106, d=10: 90, d=11: 49`), killed during Iter 2 matrix/LP step per `#169`.
