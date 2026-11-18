# Track 4 Report: Rule-vs-Configuration Pareto Frontier and Family C-Contraction Test

## Executive Summary

1. **Sharp Rule-vs-Config Pareto Frontier (`588 -> 633` configs, `604 -> 71` parts):** Using joint Benders MILP + exact [`fast_compress`](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress) (`--mode sep`, `d=5..17`, Karp tail), every tested point across `k in {0, 5, 10, 15, 20, 25, 30, 35, 45}` added RSST configs achieves `rc=0`, `violated=0`, `thin=0`, `max_cp=36`, `lambda*=36/1`, `tail_d0=15`, and weighted mirror closure (`check_weighted_mirror_closed == True`).
2. **Massive Rule Compression at Low Config Overhead:**
   - At `k=0` (`588` configs), `10` redundant `SP_` parts (`5` pairs, including `2` exact-content duplicate pairs `SP_20570`/`SP_20570m` and `SP_65613`/`SP_65613m`) drop cleanly (`604 -> 594` parts).
   - Adding just **`5` RSST configs (`593` total)** eliminates **`194` rule parts (`92` mirror units: `604 -> 410` parts)**.
   - Adding **`10` RSST configs (`598` total)** achieves **`303` parts (`117` extra mirror units; `154` unique mirror classes)** — **`231` fewer parts** at the same `598`-config count as `beat_633` (`(598, 534)`), because `beat_633` targeted only `ST_`-free reduction (`0 ST_`, `463 SP_`), whereas the Benders MILP picks high-leverage `SP_`-unblocking RSST configs (`77, 161, 214, 516, 534`, touching `12..25` `SP_/ST_` mirror units each).
   - At `k=35` (`623` configs), only **`101` parts (`71 drule + 22 SP_ + 4 STm_ + 4 STp_`, `15` extra units)** remain; `k=45` recovers the exact `(633, 71)` RSST baseline.
3. **External Pool `[633:]` Bottleneck & Complementarity:** Of `2,477` forced leaves where `(71 RSST, active_588)` fails (`d=7..10`), `563` leaves are hit by **zero** external `[633:]` configurations in [`pool_configs.json`](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json) (`1,914/2,477` hit). Pure `[633:]` additions saturate far above the RSST frontier (`253` parts at `k=35` vs `101`), whereas mixed `RSST45 + [633:]` selections match the exact RSST rule count at `k=10` (`303`, `5` ext), `k=20` (`192`, `8` ext), and `k=35` (`101`, `17` ext).
4. **Degree-Edit Family C-Contraction Fails ("Cheapest next test", [`families/REPORT.md`](file:///Users/fulkanjou/GraphColour/dissipation/families/REPORT.md#L112)):** Across the two largest oriented degree-edit families in RSST `633` (`31`-member `m=8` family and `25`-member `m=7` family), testing their modal aligned `I-I` contraction `X*` (`I0-I3` under BFS alignment) on `studio15/cfast`, `discharge/dfast`, and locally compiled `work/kc` yields `9/21` non-D failures in `m=8` (`10 D, 12 C-REDUCIBLE, 9 fails`) and `12/17` non-D failures in `m=7` (`8 D, 5 C-REDUCIBLE, 12 fails`). Exhaustive `|X| <= 4` search proves **`0` common `I-I` contractions** reduce all non-D members in either family (best single `I-I` covers `14/21` in `m=8` and `7/17` in `m=7`; `4/21` and `6/17` members admit `0` pure `I-I` working contractions). Degree-edit families are bookkeeping only.
5. **Negative Controls Pass (Fail as Required):** Dropping `id=0` from `(588, 604)` yields `rc=1, violated=56,231`; dropping `id=317` from `(633, 71)` yields `rc=1, violated=107`; dropping a single `SP_` mirror pair (`SP_14`, `SP_14m`) from `rsst_k35` (`101 -> 99` parts) yields `rc=1, violated=3`.

---

## 1. Environment, Local Binaries, and Verification Methodology

### Local Reducibility & Discharging Engines Checked
| Binary / Tool | Status | Path |
|---|---|---|
| `fast_compress` | EXISTS | [`fast_compress`](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress) |
| `studio15/cfast` | EXISTS | [`cfast`](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/studio15/cfast) |
| `discharge/dfast` | EXISTS | [`dfast`](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/dfast) |
| `track4_pareto/work/kc` (compiled from `kc.cpp`) | EXISTS | [`kc`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc) (from [`kc.cpp`](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/wheeldis/loop/kc/kc.cpp)) |
| `wheeldis/loop/kc/kc` (prebuilt) | MISSING | `/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/loop/kc/kc` |
| `wheeldis/out/job52/cfast` (prebuilt) | MISSING | `/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job52/cfast` |
| `wheeldis/out/job52/dfast18` (prebuilt) | MISSING | `/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job52/dfast18` |

### Exact Discharging & Benders MILP Pipeline ([`pareto_frontier.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_frontier.py))
- **Discharging Verification:** Every baseline, Pareto point, and negative control was evaluated end-to-end with:
  ```
  fast_compress --pool .../beat_633/data/pool_input.txt --rules <RULES> --active <ACTIVE> --mode sep --out <CUTS_JSONL> --threads 4
  ```
  which checks exact separation across hub degrees `d = 5..17` plus the Karp mean-cycle tail bound (`tail_d0 <= 30`, `scale_M = 60` for `synth_rules_588.txt` and all Pareto derivatives, `scale_M = 20` for `beat_633`'s `synth_rules.txt`). Passing requires `rc == 0`, `violated == 0`, `thin == 0`, and `tail_d0 <= 30`.
- **Mirror Units vs. Unique Dihedral Orbits:** `synth_rules_588.txt` (`604` parts) consists of `71` fixed `drule` parts (`37` unique dihedral orbits: `34` pairs + `3` self-mirror) plus `533` extra parts (`493 SP_`, `20 STm_`, `20 STp_`). Pairing each tag `t` with `tm` partitions the `533` extra parts into `268` tagged units (`265` size-2 mirror pairs + `3` self-mirrors: `SP_102049`, `SP_10272`, `SP_10276`), containing `2` exact-content duplicate pairs (`SP_20570 == SP_20571m`, `SP_65613 == SP_65614m`), i.e., `266` unique extra dihedral orbits (`303` unique total mirror classes). Every generated rule file is checked via [`verify_compact_4ct.check_weighted_mirror_closed`](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/verify_compact_4ct.py).
- **Sound Iterative Benders Cuts:** Starting from the `2,477` forced leaves where `(71 RSST rules, active_588)` fails ([`gap_588_rsst71.jsonl`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/gap_588_rsst71.jsonl)), `scipy.optimize.milp` minimizes kept extra rule parts subject to `sum_{c} y_c <= k` over candidate configurations (`RSST45 = [0..632] \ active_588`, external `[633:]`, or mixed). When `fast_compress --mode sep` returns residual violated leaves `L`, each leaf gets a sound cut computed from exact `Window2Ball`/`fit_part` evaluations:
  `sum_{u not in R} am_u z_u + sum_{u in R} (sm_u - ap_u) z_u + M sum_{c in kU(L)} y_c >= ub + sum_{u in R} (sm_u - ap_u)`
  until `fast_compress` returns `violated == 0` in 1–3 iterations.

---

## 2. Forced-Leaf Gap Profile (`(71 RSST, active_588)`)

Evaluating `71` RSST rules ([`rules_rsst71.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/rules_rsst71.txt)) with `active_588` ([`active_588.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt)) produces **`2,477` violated forced leaves** across **`120` distinct `(d, link)` words** (`d=7`: `1,828`, `d=8`: `634`, `d=9`: `10`, `d=10`: `5`).

- **Pool `[0:4095]` breakdown** (`347 SUPER_PATS44`, `108 SUPER_WIN`, `3,007 SUPER_NL51`, plus `633` RSST):
  - **`RSST45` (`[0..632] \ active_588`):** covers **`2,477 / 2,477` (`100%`)** of gap leaves (`1..2` `RSST45` hits per leaf; all `45` configs hit `2..281` leaves).
  - **External `[633:]`:** `119` distinct external configs hit **`1,914 / 2,477` (`77.3%`)** of gap leaves, leaving **`563` leaves unhit by any `[633:]` config**.
  - **`beat_633` added `10` RSST configs (`598 - 588`):** hit only **`316 / 2,477`** gap leaves, specifically chosen to eliminate `100%` of `ST_` need (`40 ST_` parts dropped) rather than maximize `SP_` rule reduction.

### Top RSST45 and External `[633:]` Configs on the 2,477 Gap Leaves
Notice why `gap_leaves_covered` alone differs from optimal `SP_/ST_` rule savings:

| Rank | Source | ID / Name | Kind (`r, m`) | Gap Leaves Hit | Touching `SP_/ST_` Units | `stage1_ext_profile` Hits (400-cap) |
|---|---|---|---|---:|---:|---:|
| Top leaves #1 | RSST45 | `317` (`122.62420`) | `C` (`r=14, m=9`) | `281` | `11` | `281` |
| Top leaves #2 | RSST45 | `225` (`126.1325768`) | `C` (`r=14, m=9`) | `234` | `4` | `234` |
| Top leaves #3 | RSST45 | `166` (`149.442806`) | `C` (`r=13, m=9`) | `192` | `3` | `192` |
| Top leaves #4 | RSST45 | `210` (`486.12422`) | `D` (`r=13, m=9`) | `176` | `1` | `176` |
| Top leaves #5 | RSST45 | `436` (`7322.3700920`) | `C` (`r=13, m=9`) | `115` | `4` | `115` |
| Top units #1 | RSST45 | `161` (`128.460817`) | `C` (`r=13, m=9`) | `67` | **`25`** | `67` |
| Top units #2 | RSST45 | `77` (`2.448026`) | `D` (`r=11, m=8`) | `42` | **`24`** | `42` |
| Top units #3 | RSST45 | `534` (`7322.62406`) | `C` (`r=14, m=9`) | `44` | **`15`** | `44` |
| Top units #4 | RSST45 | `214` (`186.1326120`) | `D` (`r=14, m=10`) | `54` | **`14`** | `54` |
| Top leaves (Ext) | `SUPER_PATS44` | `955` (`f7_.566766_...5.5.`) | `C` (`r=14, m=9`) | `234` | — | `n/a` (not in active `kS`) |
| Top leaves (Ext) | `SUPER_NL51` | `1520` (`nl0444_r12`) | `D` (`r=12, m=9`) | `204` | — | `n/a` (not in active `kS`) |
| Top leaves (Ext) | `SUPER_NL51` | `2794` (`nl3173_r13`) | `D` (`r=13, m=10`) | `192` | — | `n/a` (not in active `kS`) |

The Benders `rsst_k5` optimum picks `[77, 161, 214, 516, 534]` (all top-6 by `touching_sp_st_units`, each unblocking `12..25` extra mirror units) rather than `[317, 225, 166, 210, 436]`.

---

## 3. Exact Rule-vs-Configuration Pareto Frontier

Every row below passed [`fast_compress`](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress) `--mode sep` (`d=5..17`, `rc=0`, `violated=0`, `thin=0`, `tail_d0=15`) and weighted mirror-closure verification (`mirror_closed=True`). All generated solutions save `lambda*=36/1` (`max_cp=36`, `scale_M=60`); `beat_633` baseline `(598, 534)` uses `scale_M=20` (`max_cp=12`, `lambda*=12/1`).

### A. Baselines & Primary RSST-45 Pareto Frontier (`588 -> 633` configs)
| Point / Budget | Active Cfgs | Total Parts | Breakdown (`drule / SP_ / STm_ / STp_`) | Extra Units (`kept`) | Unique Mirror Classes (`37 + extra`) | Parts Dropped | Benders Iters | `violated` | `tail_d0` | `fast_compress` (final iter) | Rule File |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| `baseline_588_604` | `588` | `604` | `71 / 493 / 20 / 20` | `268` (`3` self) | `303` (`266` uniq extra) | `0` | — | `0` | `15` | `157.12s` | [`synth_rules_588.txt`](file:///Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt) |
| `rsst_k0` (`k=0`) | `588` | **`594`** | `71 / 483 / 20 / 20` | `263` | `300` | `10` | `3` | `0` | `15` | `131.94s` | [`rsst_k0_rules.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_points/rsst_k0_rules.txt) |
| `rsst_k5` (`k=5`) | `593` | **`410`** | `71 / 303 / 18 / 18` | `171` | `208` | `194` | `2` | `0` | `15` | `106.43s` | [`rsst_k5_rules.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_points/rsst_k5_rules.txt) |
| `baseline_598_534` (`beat_633`) | `598` | `534` | `71 / 463 / 0 / 0` | `232` (`1` self) | `267` (`230` uniq extra) | `70` | — | `0` | `15` | `94.33s` | [`synth_rules.txt`](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/synth_rules.txt) |
| `rsst_k10` (`k=10`) | `598` | **`303`** | `71 / 196 / 18 / 18` | `117` | `154` | `301` | `2` | `0` | `15` | `70.71s` | [`rsst_k10_rules.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_points/rsst_k10_rules.txt) |
| `rsst_k15` (`k=15`) | `603` | **`239`** | `71 / 140 / 14 / 14` | `85` | `122` | `365` | `2` | `0` | `15` | `26.28s` | [`rsst_k15_rules.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_points/rsst_k15_rules.txt) |
| `rsst_k20` (`k=20`) | `608` | **`192`** | `71 / 97 / 12 / 12` | `61` | `98` | `412` | `2` | `0` | `15` | `26.84s` | [`rsst_k20_rules.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_points/rsst_k20_rules.txt) |
| `rsst_k25` (`k=25`) | `613` | **`152`** | `71 / 61 / 10 / 10` | `41` | `78` | `452` | `3` | `0` | `15` | `28.00s` | [`rsst_k25_rules.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_points/rsst_k25_rules.txt) |
| `rsst_k30` (`k=30`) | `618` | **`121`** | `71 / 30 / 10 / 10` | `25` | `62` | `483` | `2` | `0` | `15` | `25.32s` | [`rsst_k30_rules.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_points/rsst_k30_rules.txt) |
| `rsst_k35` (`k=35`) | `623` | **`101`** | `71 / 22 / 4 / 4` | `15` | `52` | `503` | `2` | `0` | `15` | `19.68s` | [`rsst_k35_rules.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_points/rsst_k35_rules.txt) |
| `rsst_k45` / `baseline_633_71` | `633` | **`71`** | `71 / 0 / 0 / 0` | `0` | `37` | `533` | `1` | `0` | `15` | `30.49s` (`19.97s`) | [`rsst_k45_rules.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_points/rsst_k45_rules.txt) |

- At `k=0` (`588` configs), the `10` dropped `SP_` parts are `SP_11378`/`m`, `SP_12300`/`m`, `SP_12301`/`m`, plus exact duplicate pairs `SP_20570`/`m` (`== SP_20571m`/`SP_20571`) and `SP_65613`/`m` (`== SP_65614m`/`SP_65614`).
- Added RSST configs per frontier step:
  - `rsst_k5`: `[77, 161, 214, 516, 534]`
  - `rsst_k10`: `[77, 93, 161, 214, 266, 317, 374, 440, 516, 534]`
  - `rsst_k15`: `k10 + [114, 350, 378, 471, 487]`
  - `rsst_k20`: `k15 + [19, 226, 265, 302, 547]`
  - `rsst_k25`: `k20 + [107, 197, 225, 436, 515]`
  - `rsst_k30`: `k25 + [166, 182, 278, 513, 530]`
  - `rsst_k35`: `k30 + [305, 545, 608, 620, 630]` (eliminates `8` `SP_` parts + `12` `ST_` parts = `20` parts, leaving `10` configs `[208, 210, 238, 281, 298, 316, 366, 485, 505, 552]` to eliminate the remaining `30` extra parts / `15` units at `k=45`).
  - Across every step `k = 0 -> 5 -> 10 -> 15 -> 20 -> 25 -> 30 -> 35 -> 45`, the chosen RSST config subsets are strictly nested (`diff_removed = []`).

### B. External-Only `[633:]` vs. Mixed `(RSST45 U [633:])` Frontier (`active_588` Anchor)
| Point / Budget | Pool | Active Cfgs | Total Parts | Breakdown (`drule / SP_ / STm_ / STp_`) | Extra Units | Unique Classes | Ext Configs Used | `violated` | `tail_d0` | `elapsed_s` |
|---|---|---:|---:|---|---:|---:|---:|---:|---:|---:|
| `ext_k5` | `[633:]` | `593` | `442` | `71 / 335 / 18 / 18` | `187` | `224` | `5` | `0` | `15` | `76.50s` |
| `ext_k10` | `[633:]` | `598` | `374` | `71 / 267 / 18 / 18` | `153` | `190` | `10` | `0` | `15` | `34.23s` |
| `ext_k20` | `[633:]` | `608` | `300` | `71 / 201 / 14 / 14` | `116` | `153` | `20` | `0` | `15` | `28.29s` |
| `ext_k35` | `[633:]` | `623` | `253` | `71 / 170 / 6 / 6` | `92` | `129` | `35` | `0` | `15` | `28.42s` |
| `mixed_k10` | `RSST45 U [633:]` | `598` | `303` | `71 / 196 / 18 / 18` | `117` | `154` | `5` (`1237, 1280, 1350, 1960, 2123`) | `0` | `15` | `48.20s` |
| `mixed_k20` | `RSST45 U [633:]` | `608` | `192` | `71 / 97 / 12 / 12` | `61` | `98` | `8` (`+ 1896, 2117, 3431`) | `0` | `15` | `28.82s` |
| `mixed_k35` | `RSST45 U [633:]` | `623` | `101` | `71 / 26 / 2 / 2` | `15` | `52` | `17` | `0` | `15` | `18.17s` |

- All `ext_*` and `mixed_*` points also passed `fast_compress --mode sep` (`rc=0, max_cp=36, lambda*=36/1, tail_d0=15`) and weighted mirror-closure verification (`mirror_closed=True`).
- Pure `[633:]` configs cannot reach `71` parts from `active_588` because `563` gap leaves lack any `[633:]` coverage (`ext_k35` plateaus at `253` parts vs `rsst_k35`'s `101`).
- However, under mixed selection (`-1e-6` tiebreak toward `[633:]`), external `SUPER_NL51` / `SUPER_PATS44` configs seamlessly substitute for `5/10` (`k=10`), `8/20` (`k=20`), and `17/35` (`k=35`) RSST configs at identical total part counts (`303`, `192`, `101`).

---

## 4. Step 2: Family-Level C-Contraction Test ([`family_contraction_test.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/family_contraction_test.py))

Reconstructing oriented degree-edit components across `pool_configs.json[0:633]` using [`dissipation/families/code/editgraph.py`](file:///Users/fulkanjou/GraphColour/dissipation/families/code/editgraph.py) reproduces the exact top components (`#1`: size `31`, `m=8`, `10 D / 20 C / 1 C_merge`; `#2`: size `25`, `m=7`, `8 D / 16 C / 1 C_merge`). Every member in both families has `1` unique canonical BFS vertex order (`aut == 1`), making aligned BFS coordinates unambiguous.

### Cross-Engine Verification Summary
`discharge/dfast`, `studio15/cfast --fixed`, and compiled `work/kc -x` agree on **100% of members and candidates**: exact match on `D`-reducibility (`classes`, `ext`, `reached`, `D=true/false`), exact match on `X`-admissibility, and exact match on `leftover` counts for every admissible candidate.

| Metric | Family #1 (`m=8`, size `31`) | Family #2 (`m=7`, size `25`) |
|---|---|---|
| Ring sizes `r` | `[11, 12, 13]` | `[10, 11, 12]` |
| Reducibility kinds | `10 D, 20 C, 1 C_merge` | `8 D, 16 C, 1 C_merge` |
| Modal aligned canonical `I-I` `X*` | `((4, 5),)` (`RSST X` in `10` members) | `((3, 4),)` (`RSST X` in `4` members) |
| Mapped original contraction `X*` | `I0-I3` (`31/31` members) | `I0-I3` (`25/25` members) |
| Results on `X*`: `D / C-REDUCIBLE / fails` | **`10 / 12 / 9`** (`8 C + 1 C_merge` fail) | **`8 / 5 / 12`** (`11 C + 1 C_merge` fail) |
| Lean checks on `X*` (`adm_CGlue, adm_CGlueM, foldSafeX, NoClassChord`) | `21/21` non-D pass all 4 (`adm=yes`) | `17/17` non-D pass all 4 (`adm=yes`) |
| Distinct canonical `I-I` working `X` (`\|X\|<=4` search) | `163` | `69` |
| **Common `I-I` `X` reducing ALL non-D members** | **`0`** (`cfast` & `kc -x`) | **`0`** (`cfast` & `kc -x`) |
| Best single canonical `I-I` `X` (`cfast` = `kc -x`) | `14/21` non-D (`X = ((3, 5),)` = `I3-I4`) | `7/17` non-D (`X = ((2, 4),)` = `I3-I4`) |
| Non-D members with `search_II = 0` (require `R-I` edges) | `4/21` (`186, 253, 459, 519`) | `6/17` (`74, 144, 341, 356, 357, 409`) |

(Note: Every non-D contraction in RSST `633` has `1..4` edges: `{1: 264, 2: 15, 3: 38, 4: 67}`, validating `--kmax 4`.)

### Family #1 (`m=8`, 21 non-D Members) Under Modal `X* = ((4, 5),)` -> `I0-I3`
(`D=true` on the `10 D` members: `21, 78, 80, 146, 243, 360, 404, 413, 415, 420`.)

| ID | Name | `r` | Kind | RSST `X` | Status on `I0-I3` | `adm` (`kc`) | Leftover / Bad | `search_II` | `search_all` |
|---:|---|---:|---|---|---|---|---:|---:|---:|
| `79` | `2.1609562` | `12` | `C` | `I0-I5` | `fails` | `yes` | `204 / 6655` | `1` | `422` |
| `94` | `2.1609566` | `13` | `C` | `I0-I5` | `fails` | `yes` | `510 / 23417` | `1` | `465` |
| `95` | `2.3711966` | `13` | `C` | `I0-I1` | `C-REDUCIBLE` | `yes` | `0 / 7371` | `95` | `5733` |
| `101` | `126.25866` | `13` | `C` | `I0-I3` | `C-REDUCIBLE` | `yes` | `0 / 8289` | `21` | `1773` |
| `147` | `126.12422` | `12` | `C` | `I0-I3` | `C-REDUCIBLE` | `yes` | `0 / 4158` | `21` | `1291` |
| `148` | `126.61682` | `12` | `C` | `I0-I3` | `C-REDUCIBLE` | `yes` | `0 / 3969` | `21` | `1294` |
| `185` | `126.12426` | `13` | `C` | `I0-I3` | `C-REDUCIBLE` | `yes` | `0 / 8316` | `21` | `1770` |
| `186` | `126.26822` | `13` | `C` | `I0-I3,I4-I5,R0-I5` | `fails` | `yes` | `499 / 29831` | **`0`** | `21` |
| `187` | `126.61686` | `13` | `C` | `I0-I3` | `C-REDUCIBLE` | `yes` | `0 / 7938` | `21` | `1773` |
| `253` | `122.62822` | `13` | `C` | `I0-I3,I4-I5,R0-I0,R7-I4` | `fails` | `yes` | `348 / 25665` | **`0`** | `29` |
| `377` | `7326.431` | `13` | `C` | `I3-I4` | `fails` | `yes` | `1198 / 24139` | `1` | `490` |
| `378` | `7562.431` | `13` | `C` | `I0-I3` | `C-REDUCIBLE` | `yes` | `0 / 30298` | `4` | `232` |
| `414` | `7322.1024` | `12` | `C` | `I0-I1` | `C-REDUCIBLE` | `yes` | `0 / 2471` | `95` | `5293` |
| `429` | `7562.1023` | `12` | `C` | `I0-I3` | `C-REDUCIBLE` | `yes` | `0 / 2471` | `96` | `4328` |
| `444` | `7322.1031` | `13` | `C` | `I4-I6` | `fails` | `yes` | `374 / 23509` | `1` | `488` |
| `447` | `7326.1024` | `13` | `C` | `I0-I4` | `fails` | `yes` | `1092 / 29271` | `7` | `143` |
| `454` | `7562.207` | `13` | `C` | `I0-I3` | `C-REDUCIBLE` | `yes` | `0 / 30085` | `4` | `230` |
| `455` | `7562.1024` | `13` | `C` | `I0-I3` | `C-REDUCIBLE` | `yes` | `0 / 29023` | `18` | `226` |
| `456` | `7562.1028` | `13` | `C` | `I0-I3` | `C-REDUCIBLE` | `yes` | `0 / 29289` | `4` | `231` |
| `459` | `7566.1023` | `13` | `C` | `I0-I2,I4-I5,R6-I2,R8-I4` | `fails` | `yes` | `990 / 26854` | **`0`** | `34` |
| `519` | `7322.1040` | `13` | `C_merge` | `I0-I4,R0-I0,R2-I0` | `fails` | `yes` | `572 / 30899` | **`0`** | `10` |

### Family #2 (`m=7`, 17 non-D Members) Under Modal `X* = ((3, 4),)` -> `I0-I3`
(`D=true` on the `8 D` members: `17, 50, 56, 120, 328, 334, 336, 401`.)

| ID | Name | `r` | Kind | RSST `X` | Status on `I0-I3` | `adm` (`kc`) | Leftover / Bad | `search_II` | `search_all` |
|---:|---|---:|---|---|---|---|---:|---:|---:|
| `51` | `2.1368362` | `11` | `C` | `I0-I5` | `fails` | `yes` | `84 / 2224` | `1` | `277` |
| `53` | `122.22086` | `11` | `C` | `I0-I4` | `fails` | `yes` | `96 / 1053` | `9` | `537` |
| `57` | `126.22082` | `11` | `C` | `I0-I3` | `C-REDUCIBLE` | `yes` | `0 / 1377` | `11` | `621` |
| `72` | `2.1368366` | `12` | `C` | `I0-I5` | `fails` | `yes` | `210 / 7726` | `1` | `312` |
| `74` | `126.22086` | `12` | `C` | `I0-I4,R5-I3` | `fails` | `yes` | `240 / 6232` | **`0`** | `39` |
| `121` | `122.22802` | `11` | `C` | `I0-I1` | `C-REDUCIBLE` | `yes` | `0 / 810` | `40` | `2394` |
| `125` | `126.8402` | `11` | `C` | `I0-I3` | `C-REDUCIBLE` | `yes` | `0 / 1377` | `11` | `620` |
| `138` | `122.22806` | `12` | `C` | `I0-I5` | `fails` | `yes` | `432 / 10342` | `1` | `9` |
| `143` | `126.8406` | `12` | `C` | `I3-I4` | `fails` | `yes` | `228 / 6423` | `2` | `26` |
| `144` | `126.22802` | `12` | `C` | `I0-I3,I4-I5,R6-I3,R0-I5` | `fails` | `yes` | `204 / 10996` | **`0`** | `1` |
| `335` | `7326.128` | `11` | `C` | `I3-I4` | `fails` | `yes` | `140 / 2139` | `1` | `295` |
| `339` | `7562.363` | `11` | `C` | `I0-I3` | `C-REDUCIBLE` | `yes` | `0 / 810` | `40` | `2056` |
| `341` | `7566.123` | `11` | `C` | `I0-I2,I4-I5,R6-I2,R8-I4` | `fails` | `yes` | `208 / 2664` | **`0`** | `31` |
| `356` | `7566.128` | `12` | `C_merge` | `I0-I3,R6-I3,R8-I3` | `fails` | `yes` | `779 / 13033` | **`0`** | `18` |
| `357` | `7566.363` | `12` | `C` | `I0-I2,I4-I5,R6-I2,R8-I4` | `fails` | `yes` | `526 / 9130` | **`0`** | `30` |
| `409` | `7322.380` | `12` | `C` | `I0-I3,I4-I5,R2-I0,R0-I5` | `fails` | `yes` | `182 / 8937` | **`0`** | `20` |
| `410` | `7562.140` | `12` | `C` | `I0-I3` | `C-REDUCIBLE` | `yes` | `0 / 10778` | `4` | `47` |

---

## 5. Step 3: Negative Controls (`fast_compress --mode sep`, `d=5..17`)

| Control | Modification | Rules / Active Cfgs | `rc` | `violated` | Failure Breakdown & Sample Leaf | `elapsed_s` | Output JSONL |
|---|---|---:|---:|---:|---|---:|---|
| `NC1` | Drop `id=0` (`0.7322`) from `(588, 604)` without adding rules | `604` / `587` | **`1`** | **`56,231`** | `d=5:13, d=7:12949, d=8:21332, d=9:12910, d=10:5792, d=11:2438, d=12:654, d=13:114, d=14:29` (e.g. `d=5 "55555" ub=60`) | `165.12s` | [`neg_588_drop0_sep.jsonl`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/neg_588_drop0_sep.jsonl) |
| `NC2` | Drop `id=317` (`122.62420`) from `(633, 71)` without adding rules | `71` / `632` | **`1`** | **`107`** | All at `d=7` (e.g. `d=7 "5577759" ub=6`, `d=7 "5665777" ub=6`) | `20.77s` | [`neg_633_drop317_sep.jsonl`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/neg_633_drop317_sep.jsonl) |
| `NC3` | Drop `1` `SP_` mirror pair (`SP_14`, `SP_14m`) from `rsst_k35` | `99` / `623` | **`1`** | **`3`** | All at `d=8` (`d=8 "55659566" ub=6`), confirming `rsst_k35` is tight | `20.19s` | [`neg_k35_drop_sp_sep.jsonl`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/neg_k35_drop_sp_sep.jsonl) |

---

## 6. Artifact & Script Inventory (`/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/`)

- Report: [`REPORT.md`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/REPORT.md)
- Pareto & Negative Control Script / Output: [`pareto_frontier.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_frontier.py), [`pareto_results.json`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_results.json), [`work/pareto_frontier.out`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/pareto_frontier.out)
- Verified Frontier Rule & Active Files: [`pareto_points/`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/pareto_points/) (`rsst_k{0,5,10,15,20,25,30,35,45}_{rules,active}.txt`, `ext_k{5,10,20,35}_{rules,active}.txt`, `mixed_k{10,20,35}_{rules,active}.txt`)
- Family C-Contraction Script / Output: [`family_contraction_test.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/family_contraction_test.py), [`work/family_test.json`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/family_test.json), [`work/family_test.out`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/family_test.out)
- Supporting Work Files: [`work/active_588.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt), [`work/active_633.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_633.txt), [`work/rules_rsst71.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/rules_rsst71.txt), [`work/gap_588_rsst71.jsonl`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/gap_588_rsst71.jsonl), [`work/kc`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc), and negative controls [`work/neg_*`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/).
