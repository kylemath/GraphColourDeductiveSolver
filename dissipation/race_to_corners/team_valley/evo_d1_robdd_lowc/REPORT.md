# Evolutionary Branch D1 (`evo-d1-robdd-lowc`) Report

Seeded from B4's EV-ROBDD + incremental queue (`team_valley/dag_bdd/dag_bdd_engine`, `tier_s2_c587_306.txt` at `R=306`) and tested Westward across `C = 587, 584, 582, 578` on `n = 1,000, 10,000, 100,000` (`seed = 900000 + n`, `tri_mode = 0`, `discharge_engine = 2` D2D_AUTOMATON_BYTECODE).

## Results (`color_test_out.json`)

| C | R | Active File | `n=1k` Z | `n=10k` Z | `n=100k` Z | `alpha_inc` | `valid_4coloring` | `mono_edges` |
|---:|---:|---|---:|---:|---:|---:|---:|---:|
| 587 | 306 | `active_587_drop619.txt` | 5.6539 | 6.6790 | 7.6741 | 1.0101 | True | 0 |
| 584 | 306 | `active_584_sk2457.txt` | 5.6539 | 6.6788 | 7.6740 | 1.0100 | True | 0 |
| 582 | 306 | `active_582.txt` | 5.6535 | 6.6801 | 7.6744 | 1.0104 | True | 0 |
| 578 | 306 | `active_578.txt` | 5.6576 | 6.6791 | 7.6737 | 1.0080 | True | 0 |

## DAG Equivalence (`dag_bench_d1.json`)
- All 4 banks (`C = 587, 584, 582, 578` with `tier_s2_c587_306.txt`, `R = 306`): `EV-ROBDD = 2698` nodes (`43,184 B`), `MTBDD_noEV = 3001`, `FlatBC = 987` (`31,616 B`), `eq_err = 0` across all 9 planar triangulations up to `n = 100,000`.

## Conclusion (Negative Result for `Z ~ 7.50`)
- All `12/12` `color-bench` runs pass `valid_4coloring=True, monochromatic_edges=0` with `alpha_inc ~ 1.008 - 1.010`.
- However, reducing `C` from `587` to `578` does **not** move `Z(100k)` toward `7.50`: `Z(100k)` remains flat at `7.674` (`7.6741 -> 7.6737`, `-0.0004`) because `discharge_ops` (`~30.0M`) and `rotocc_ops` (`~9.4M`) dominate `dag_bdd_engine` independently of `C` in `[578, 587]`.
