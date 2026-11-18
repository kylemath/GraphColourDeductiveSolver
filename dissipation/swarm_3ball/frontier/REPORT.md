# Window3Ball Pareto Frontier Report (`(C, R)`)

## 1. Executive Summary

- **Verified Pareto Point `(C=587, R=604)`**: Dropping redundant configuration `619` (`504123.136`, `deg=[9, 5, 7, 5, 5, 7, 5, 5, 5]`, `0` forced leaves under `synth_rules_588.txt`) from `active_588.txt` yields [`active_587_drop619.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_587_drop619.txt) (`C=587`), which passes full-degree `fast_compress_3b --mode sep` verification (`d=5..17`, mirror-closed, `R=604` rules in `synth_rules_588.txt`) with `rc=0, violated=0, thin=0, max_cp=36, lambda*=36/1, tail_d0=15, chiral=0` in `72.23s` ([`frontier_results.json`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/frontier_results.json)).
- **Negative Result Below `C=587` (`C <= 586` Barrier)**: Pushing below `587` (`586`, `585`, `573`, `550`) with `Window3Ball` (`PARTS3B`) Benders LP/MILP synthesis (`benders_lp_3b.py`) did **not** close on `d=5..17`. The barrier is driven by three measured obstructions:
  1. **Uncapped `d=9,10` leaf overflow on `2-for-1+` super-killer swaps**: `20` external `k-for-1` swaps from `pool_configs[633:]` individually pass `d=5..8`; combining `12` disjoint swaps (`+12 - 26`, `587 - 26 + 12 = 573`) into [`active_pass_swaps.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_pass_swaps.txt) passes `d=5..8` (`violated=0` in `17.61s`), but fails at `d=9,10` (`violated=4544`: `4032` at `d=9`, `512` at `d=10`, `95.54s`) because `cap100` forced-leaf profiling missed uncovered `d >= 9` leaves.
  2. **Raw leaf explosion**: Uncapped `fast_compress_3b --mode profile --k-thin 0 --degs 8` on `active_586_sk2359.txt` (`+2359 -[406,490]`) expanded `4` violated `d=8` words into `58,102,272` raw violated leaves (vs `213` under legacy 2-ball `fast_compress --mode profile --k-thin 0 --cap-per-cfg 0 --degs 8`).
  3. **Receiver-overflow Benders oscillation & 3rd-ring DFS blowup**: Adding `0 -> w_i` `PARTS3B` rules shifts charge onto receiver `w_i` (`d=5..8`), creating new receiver violations on previously unseen `B_2(w_i)` completions (`benders_lp_3b.py --generalize` on `active_586_sk2359.txt` oscillated `128 -> 3 -> 9 -> 538 -> 1775` violated words over 19 iterations, `656` total parts), while large batches (`2,410` parts on `active_585_sk2704.txt`) triggered >1.5h 3rd-ring DFS blowups.

---

## 2. Profile of the 588 Active Configurations

Script: [`profile_588.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/profile_588.py) | Summary: [`PROFILE_588.md`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/PROFILE_588.md), [`profile_588_summary.json`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/profile_588_summary.json)

Profiling `active_588.txt` against `synth_rules_588.txt` with `fast_compress --mode profile --k-thin 1 --cap-per-cfg 100` (`d=5..17`, `65.96s`) and `--cap-per-cfg 0 --degs 5,6` (`152,788` leaves, `0.85s`) established:
- **Redundant config (`0` forced leaves)**: `1` config — `619` (`504123.136`, `deg=[9, 5, 7, 5, 5, 7, 5, 5, 5]`).
- **Low-burden configs**: `1` config `< 10` forced leaves; `13` configs `< 50` forced leaves (`593` and `315` have `10` each); `568` configs hit the `--cap-per-cfg 100` cap.
- **Single-7-neighbor bottleneck**: `84` configs have a single internal vertex of degree `>= 7` (`n_ge7 == 1, max_deg == 7`); `46` configs have `>= 1` forced leaf with `<= 1` `>= 7` vertex in the 2-ball window.
- **External `[633:]` `k-for-1` super-killers**: `495` active configs have 100% of their `cap100` forced leaves covered by at least one external config in `pool_configs[633:]`, and `69` external configs cover 100% of `cap100` leaves of `>= 2` active configs (top: `1867` covering `9` configs `[335, 338, 341, 347, 359, 360, 394, 395, 412]`, `3672` covering `4`, `2704` covering `3` `[60, 96, 104]`).
- **Reducibility (`kc`) check**: All `69/69` external super-killers in [`super_killers_69_kc.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/super_killers_69_kc.txt) verified `D=true` (`69/69` D-reducible) via `kc`.

---

## 3. Super-Killer Swap Screening (`d=5..8` vs `d=9..11`)

Screening all `69` `k-for-1` swaps individually against `active_587_drop619.txt` + `synth_rules_588.txt` at `d=5,6,7,8` found:
- **`20` swaps pass `d=5..8` (`violated=0`)**: `2457` (`-3` net), `2506` (`-2`), `2500` (`-2`), `2459` (`-2`), `4037`, `3955`, `3942`, `3830`, `3782`, `2543`, `2542`, `2539`, `2515`, `2509`, `2508`, `2507`, `2504`, `2491`, `2487`, `1114` (all replacing `9+`-heavy active configs).
- **`49` swaps fail `d=5..8` (`4..110` violated words under `--mode degs`)**, e.g. `+2359 -[406,490]` (`violated=4` unique words at `d=8` under `--mode degs` on both `fast_compress` and `fast_compress_3b`, expanding to `violated=103` leaf boxes under `fast_compress --mode sep --degs 8` and `violated=128` leaf boxes under `fast_compress_3b --mode sep --degs 8`).
- **Combined `d=5..8` vs `d=9,10` failure**: Combining `12` `d=5..8`-passing swaps into [`active_pass_swaps.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_pass_swaps.txt) (`C=573`, `R=604`) passes `d=5..8` (`violated=0`, `17.61s`) but fails at `d=9,10` (`violated=4544`). Individual `d=9..11` checks on `13` `d=5..8`-passing swaps showed all `13` fail at `d=9..11` (`4..28` violated words).

---

## 4. `Window3Ball` Benders Synthesis & `C <= 586` Obstruction

We implemented [`synth_3b.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/synth_3b.py) and [`benders_lp_3b.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/benders_lp_3b.py) generating mirror-closed `PARTS3B` rules (`1 <= n_u <= 8`, `n_v in {0, 5..8}`, `s_i.fans[-1] -> t_var_vertex(m)` sync matching `fast_compress_3b`) solved via `scipy.optimize.linprog` (L1-LP + MILP support minimization).

Observed failure modes below `C=587`:
1. **`active_586_drop315.txt` (`C=586`, no replacement)**: Benders LP oscillated `violated=10 -> 192 -> ... -> 5 -> 108` over `12` iterations (`108` in `cuts_586_lp2.jsonl` before the final `it=12` LP update; saved `rules_586_lp2.txt` gives `violated=79` on `d=5..8`, and `rules_586_3b.txt` gives `violated=32`).
2. **`active_586_sk2359.txt` (`C=586`, `+2359 -[406,490]`)**: With `--generalize` (`benders_lp_3b.py`), violations dropped to `3` at `it=6` and `9` at `it=8`, then rebounded to `538` (`it=10`) and `1775` (`it=19`, `656` parts) as `0 -> w_i` `PARTS3B` rules overloaded receiver `w_i` (`d=5..8`) on previously unseen `B_2(w_i)` neighborhoods.
3. **`active_585_sk2704.txt` (`C=585`, `+2704 -[60,96,104]`)**: Batch addition of `903` active pairs (`2,410` total parts) caused 3rd-ring DFS in `fast_compress_3b` to exceed `1.5h` without finishing.

---

## 5. Reproducible Verification & Negative Controls (`fast_compress_3b --mode sep`)

All checks below were executed via [`verify_frontier_controls.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/verify_frontier_controls.py) and recorded in [`frontier_results.json`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/frontier_results.json) (`--threads 10`, `max_cp=36`, `lambda*=36/1`, `tail_d0=15`, `chiral=0` across all runs):

| Check | Config Set (`C`) | Rules (`R`) | Degrees | `rc` | `violated` | `thin` | Time | Interpretation |
|---|---|---|---|---:|---:|---:|---:|---|
| **Positive (`(587, 604)`)** | `active_587_drop619.txt` (`587`) | `synth_rules_588.txt` (`604`) | `5..17` | `0` | `0` | `0` | `72.23s` | **PASS**: Verified `Window3Ball` Pareto point `(587, 604)` |
| **NC1 (Drop essential cfg)** | `active_586_drop315.txt` (`586`) | `synth_rules_588.txt` (`604`) | `7` | `1` | `10` | `0` | `2.68s` | **FAIL as expected**: Dropping `315` breaks `d=7` |
| **NC2 (Drop `SP_` mirror pair)** | `active_587_drop619.txt` (`587`) | `rules_588_drop_sp11508.txt` (`602`) | `7` | `1` | `32` | `0` | `3.14s` | **FAIL as expected**: Dropping `SP_11508`/`SP_11508m` breaks `d=7` |
| **NC3a (`d=5..8` only)** | `active_pass_swaps.txt` (`573`) | `synth_rules_588.txt` (`604`) | `5..8` | `0` | `0` | `0` | `17.61s` | **PASS on `d=5..8`**: All 12 swaps clean on low degrees |
| **NC3b (`d=9,10` check)** | `active_pass_swaps.txt` (`573`) | `synth_rules_588.txt` (`604`) | `9,10` | `1` | `4544` | `0` | `95.54s` | **FAIL on `d=9,10`**: `4032` (`d=9`) + `512` (`d=10`) uncovered |
| **NC4 (`2359` swap)** | `active_586_sk2359.txt` (`586`) | `synth_rules_588.txt` (`604`) | `8` | `1` | `128` | `0` | `13.07s` | **FAIL as expected**: `+2359 -[406,490]` leaves `128` `d=8` words |
