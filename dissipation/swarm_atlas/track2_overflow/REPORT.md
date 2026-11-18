# Track 2 Report: Overflow Law, Receiver-Choice Invariance, and Constructive Round-2 FORWARD Rules (588-Config Proof)

## Executive Summary

We tested both parts of the Track 2 assignment on the 588-config proof ([active_588.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/active_588.txt), IDs `0..632`) using [synth_rules_588.txt](file:///Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt) (`SCALE 60`, `604` parts = `71 drule + 40 ST + 493 SP_`) and the verifier binary [fast_compress](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress):

1. **Receiver-Choice Invariance Fails Both Globally and on Every Tested Multi-Eligible Ledger (`0/6` Slice, `0/9` Global Policies)**:
   - The `493 SP_` parts collapse into **174 canonical dihedral hub ledgers** (`128` degree-7, `46` degree-8; `171` of weight `6`, `2` of weight `12`, `1` of weight `3`; `6` reflection-symmetric; `99` single-spoke, `75` 2-spoke split; `41/174` allocate at least partial weight to a `>=9` spoke).
   - **Global policy tests (all 174 LP ledgers)**: Every deterministic one-size-fits-all 41-slot template rule fails `fast_compress` on the 588-config proof. The best heuristic (`fewest adjacent 5s`) still leaves **`68` violated `d=7` words**, uniform splits leave **`262` violated `d=7` words**, and unrestricted `9+`-heavy policies (`canon_max`, `b2_most_slack`) break the **Karp condition** (`lambda*=60/1`, `tail_d0=999999`).
   - **Single-ledger perturbation slice ([sweep_30_ref.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/sweep_30_ref.jsonl) / [sweep_30_mono.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/sweep_30_mono.jsonl))**: On the first 30 single-ledger cases (`L000..L006` completely plus `L007_drop`, cross-validated with `0/30` mismatches between non-`--mono` and `--mono`), **`8/8` dropped ledgers fail** (`L000..L007` are all essential) and **`0/6` multi-eligible ledgers (`L001..L006`) allow any alternative single spoke or uniform split**. In particular, `L001` is forced to keep its `3+3` split (`{1:3, 3:3}`), and `L003` is forced onto its degree-`9` spoke `s2` (`s6` of degree `8` fails at `8:55756767`). *(Note: the remaining cases `L007..L173` in [sweep_cases_821.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/sweep_cases_821.txt) were halted per coordinator `#16`.)*

2. **"Cheapest Decisive Test" (`Round 1 = RSST71 + ST40`, `Round 2 = Constructive FORWARD`, Zero LP)**:
   - Round 1 (`111` parts) leaves **`4,258` violated leaves across `114` canonical words** (`d=7`: `3,180` leaves / `78` words; `d=8`: `1,078` leaves / `36` words; `d>=9`: `0`), **100% (`4,258/4,258`) at `ub = +6`** and `4,258/4,258` with non-empty unsure `active_588` embeddings (`kU != []`, `kS = []`). Every Round-1 leaf intersects at least one of the 174 SP ledgers (`172/174` ledgers hit).
   - Purely constructive Round-2 FORWARD rules from those `4,258` leaves fail to reach `violated=0`:
     - Exact canonical box decomposition (`5,132` raw -> `536` intra-word merged -> **`498` canonical boxes**): best rule ([rules_fwd_498_b1_78.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_fwd_498_b1_78.txt), `1,107` parts) fails with **`258` violated `d=7` words (`81,868` leaves)** and `ub` up to **`+48`** due to `open`-slot multiple-counting of disjoint outer refinements on the same visible spoke interface (e.g., `18` `F498B1` parts match spoke 5 of `'5556677'`).
     - Tight bounding hulls (`114` canonical hulls, 1 per Round-1 word): best rule ([rules_fwd_114_tight_b1_78.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_fwd_114_tight_b1_78.txt), `335` parts) eliminates intra-word `+18..+48` blowups and cuts violations 3.1x to **`186` violated `d=7` words (`26,318` leaves)**, where `58.4%` (`15,373/26,318`) fail by only `ub = +3` and `154/186` violated words are **new receiver words** not present in Round 1.

3. **Negative Controls Confirmed**:
   - Mis-targeting to `<=6` spokes ([rules_nc_bad56.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_nc_bad56.txt)): fails immediately at **`d=5`** (`violated=57` in `0.19s`; [val_out.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/val_out.jsonl): `80` words, `20,233` leaves, `first_fail=5:55667`).
   - Dropping a single ledger (`L000` only, [rules_nc_drop_ledger0.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_nc_drop_ledger0.txt)): passes `d=5..7` and fails at **`d=8`** (`violated=1` in `31.33s`).
   - Round-1 subsets alone ([rules_rsst71.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_rsst71.txt), [rules_rsst71_st40.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_rsst71_st40.txt)): fail at `d=7` (`violated=79` and `78`).

---

## 1. Baseline & Structure of the 174 SP Hub Ledgers

All experiments evaluate rules against the 588 active configs in [active_588.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/active_588.txt) and pool [pool_input.txt](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt) using cache [word_embs_cache_v1.bin](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/word_embs_cache_v1.bin).

- **Baseline ([synth_rules_588.txt](file:///Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt))**: `SCALE 60`, `604` parts (`71 drule` of weight `6`, `40 ST` = `20` weight `-6` + `20` weight `+6`, `493 SP_` = `193` weight `6` + `300` weight `3`). Verified in [val_out.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/val_out.jsonl) (`baseline`): `PASS`, `max_cp=36`, `lambda*=36/1`, `tail_d0=15`, `checked_words=39669`, `viol_words=0`, `viol_leaves=0`.
- **Ledger collapse ([ledger_meta.json](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/ledger_meta.json), generated by [prepare_ledgers.py](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/prepare_ledgers.py))**:
  - Total ledgers: **174** (cleanly rebuilt in [rules_orig_240.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_orig_240.txt) as `600` parts = `71 drule + 40 ST + 489 SPORIG_` after merging symmetric mirror duplicates).
  - Hub degree: `128` degree-7, `46` degree-8.
  - Outgoing charge `W_total` (at `SCALE 60`): `6` (`171` ledgers), `12` (`2` ledgers), `3` (`1` ledger).
  - Dihedral symmetry: `6` reflection-symmetric (`id = 26, 118, 154, 163, 164, 165`), `168` asymmetric, `0` non-trivial rotational symmetry.
  - Eligible `>=7` spokes per ledger: `|elig| = 1` (`5` ledgers), `2` (`58`), `3` (`87`), `4` (`24`). Only `5` ledgers have exclusively `9+` eligible spokes (`id = 0, 5, 70, 86, 141`), while `60/174` have at least one `9+` eligible spoke.
  - Solver target pattern in `synth_rules_588.txt`: `99` single-spoke, `75` 2-spoke splits; `41/174` ledgers send at least partial weight to a `deg >= 9` spoke (`slots[2]` receiver degree distribution across the `489 SPORIG_` parts: `deg 7: 341`, `deg 8: 56`, `deg 9: 92`).

---

## 2. Receiver-Choice Invariance Tests

### 2A. Global Deterministic 41-Slot Policies Across the 174 LP Ledgers

Each policy preserves the exact `71 drule + 40 ST` rules and exact 174 ledger hub patterns (`W_total` and reflection closure), replacing only the target spoke(s). Verified with `fast_compress --mode degs --degs 5,6,7,8,9,10,11,12,13,14,15,16,17 --active active_588.txt --threads 4`:

| Rule file | Parts | Scale `M` | Target `deg>=9` parts | Karp (`max_cp`, `lambda*`, `tail_d0`) | `d=5,6` viol | `d=7` viol | Exit / Time |
|---|---:|---:|---:|---|---|---:|---:|---|
| [rules_policy_b1_fewest5s.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_policy_b1_fewest5s.txt) | 456 | 60 | 44 | `36`, `36/1`, `15` (OK) | 0, 0 | **68** | rc=1, 5.34s |
| [rules_policy_b1_deg7_pref.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_policy_b1_deg7_pref.txt) | 456 | 60 | 32 | `36`, `36/1`, `15` (OK) | 0, 0 | **72** | rc=1, 5.86s |
| [rules_policy_b1_78.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_policy_b1_78.txt) | 456 | 60 | 10 | `36`, `36/1`, `15` (OK) | 0, 0 | **74** | rc=1, 5.60s |
| [rules_policy_b2_slack_78.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_policy_b2_slack_78.txt) | 456 | 60 | 10 | `36`, `36/1`, `15` (OK) | 0, 0 | **179** | rc=1, 8.74s |
| [rules_policy_a_canon_min.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_policy_a_canon_min.txt) | 456 | 60 | 48 | `36`, `36/1`, `15` (OK) | 0, 0 | **183** | rc=1, 4.54s |
| [rules_policy_bal.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_policy_bal.txt) | 455 | 60 | 10 | `36`, `36/1`, `15` (OK) | 0, 0 | **198** | rc=1, 6.45s |
| [rules_policy_c_uniform_240.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_policy_c_uniform_240.txt) | 1053 | 240 | — | `208`, `144/1`, `15` (OK) | 0, 0 | **262** | rc=1, 9.40s |
| [rules_policy_canon_max.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_policy_canon_max.txt) | 458 | 60 | 74 | `132`, `60/1`, `999999` (**FAIL**) | — | — | rc=3 (<1s) |
| [rules_policy_b2_most_slack.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_policy_b2_most_slack.txt) | 456 | 60 | 120 | `132`, `60/1`, `999999` (**FAIL**) | — | — | rc=3 (<1s) |

*(In full non-early-stop evaluation of `rules_policy_a_canon_min.txt` in [val_out.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/val_out.jsonl), `21,738` words were checked with `227` violated words and `111,741` violated leaves, `first_fail=7:5556667`.)*

**Mechanism note on `9+` Karp failure vs solver `9+` targets**: In [fast_compress.cpp](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/fast_compress.cpp), `tail_d0` and `lambda*` depend strongly on weight directed to `>=9` vertices. The solver's `rules_orig_240.txt` already sends `92/489` `SPORIG_` parts (`41/174` ledgers) to `deg >= 9` while keeping `lambda*=36/1, tail_d0=15`, and restricting heuristics to `{7,8}` when available (`b1_78`, `b2_slack_78`, `bal`) reduces `deg>=9` target parts to `10` (the 5 `9+`-only ledgers) and restores `lambda*=36/1, tail_d0=15`, yet still fails at `d=7` (`74`, `179`, `198` violated words).

### 2B. Single-Ledger Perturbation Slice (`L000..L007`, 30 Cases)

[fast_ledger_sweep.cpp](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/fast_ledger_sweep.cpp) was compiled and cross-validated on the 30-case benchmark slice [sweep_30.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/sweep_30.txt): non-`--mono` ([sweep_30_ref.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/sweep_30_ref.jsonl), `200.78s`) and `--mono --stop-on-case` ([sweep_30_mono.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/sweep_30_mono.jsonl), `80.67s`) produced **`0/30` mismatches** (`status`, `lambda`, `tail_d0`, `viol_words`, `first_fail` all identical).

| Ledger | Hub | `orig_weights` | Eligible spokes `(spoke:deg, n5_first, exp_rsst)` | Drop test (`_drop`) | Single-spoke & uniform (`M=240`) results |
|---|---:|---|---|---|---|
| `L000` | 8 | `{7: 6}` | `7:9 (n5=2, -180.0)` | **FAIL** `8:55659566` | `s7`: **PASS** |
| `L001` | 7 | `{1: 3, 3: 3}` | `1:7 (1, -6.75), 3:7 (0, -29.05), 4:7 (1, -13.88), 6:8 (2, -29.17)` | **FAIL** `7:5767758` | **ALL FAIL**: `s1` (`7:5567557`), `s3` (`7:5557768`), `s4` (`7:5575577`), `s6` (`8:55756577`), `uniform` (`7:5575577`) |
| `L002` | 7 | `{2: 6}` | `2:8 (1, -55.19), 6:8 (1, -59.91)` | **FAIL** `7:5668568` | `s2`: **PASS**; `s6`, `uniform` **FAIL** (`8:55756767`) |
| `L003` | 7 | `{2: 6}` | `2:9 (1, -180.0), 6:8 (1, -59.91)` | **FAIL** `7:5668569` | `s2` (`deg=9`): **PASS**; `s6` (`deg=8`), `uniform` **FAIL** (`8:55756767`) |
| `L004` | 7 | `{2: 6}` | `2:8 (1, -55.19), 6:9 (1, -180.0)` | **FAIL** `7:5669568` | `s2`: **PASS**; `s6`, `uniform` **FAIL** (`9:555567557`) |
| `L005` | 7 | `{2: 6}` | `2:9 (1, -180.0), 6:9 (1, -180.0)` | **FAIL** `7:5669569` | `s2`: **PASS**; `s6`, `uniform` **FAIL** (`9:555567557`) |
| `L006` | 7 | `{4: 6}` | `2:7 (0, -6.29), 4:7 (1, -15.51), 6:8 (2, +9.24)` | **FAIL** `7:5676758` | `s4`: **PASS**; `s2`, `uniform` **FAIL** (`7:5556767`), `s6` **FAIL** (`8:55557557`) |
| `L007` | 7 | `{2: 6}` | `1:7 (1, -10.14), 2:7 (0, -26.16), 3:7 (0, -6.21), 6:8 (2, -3.06)` | **FAIL** `7:5677758` | *(halted after case 30 per `#16`)* |

**Takeaway**: Even holding 173 of 174 ledgers fixed at the solver's exact solution, **0 of 6 multi-eligible ledgers** (`L001..L006`) tolerate switching a single spoke or taking a uniform split (`M=240`). Receiver choice is tightly coupled to global receiver-neighborhood slack (`L001` requires an exact `3+3` split; `L003` requires `s2` of degree `9` because degree-`8` `s6` overflows `8:55756767`).

---

## 3. Operations Ideas "Cheapest Decisive Test" (Round 1 = `RSST71 + ST40`, Round 2 = Constructive FORWARD)

### 3A. Round-1 Residual Unkilled Neighborhoods

Profiling `RSST71` and `RSST71 + ST40` with `fast_compress --mode profile --k-thin 0` produced:

- **`RSST71` alone** ([rules_rsst71.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_rsst71.txt), `71` parts): passes `d=5,6`, fails `d=7` (`violated=79`, `2.47s`). Profile ([round1_rsst71_violated.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/round1_rsst71_violated.jsonl)): **`2,477` violated leaves across `120` canonical words** (`d=7`: `1,828 / 79w`, `d=8`: `634 / 37w`, `d=9`: `10 / 3w`, `d=10`: `5 / 1w`), `ub = {6: 2476, 12: 1}`, `kS = []` (`0/2477`), `kU != []` (`2477/2477`).
- **`RSST71 + ST40`** ([rules_rsst71_st40.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_rsst71_st40.txt), `111` parts): passes `d=5,6`, fails `d=7` (`violated=78`, `2.73s`). Profile ([round1_rsst71_st40_violated.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/round1_rsst71_st40_violated.jsonl)):
  - **`4,258` violated leaves across `114` canonical words**: `d=7`: `3,180` leaves / `78` words; `d=8`: `1,078` leaves / `36` words; **`d=9..14`: `0`**.
  - **100% (`4,258/4,258`) have `ub = +6`**; `0/4,258` have sure killers (`kS = []`), and `4,258/4,258` have unsure `active_588` candidates (`kU != []`).
  - All `114` words contain at least one `>=7` spoke (only 4 lack `{7,8}`: `7:5569569, 7:5669569, 8:55569659, 8:55659566`).
  - **`4,258/4,258`** Round-1 leaves intersect at least one of the 174 SP ledgers (`172/174` ledgers intersect at least one leaf).

### 3B. Constructive Round-2 FORWARD Rules (Zero LP)

Using [analyze_round2_forward.py](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/analyze_round2_forward.py), [test_fwd_114_tight.py](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/test_fwd_114_tight.py), and [test_fwd_balanced.py](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/test_fwd_balanced.py), we generated constructive Round-2 FORWARD rule sets directly from the `4,258` Round-1 leaves at two granularities and evaluated them via `fast_compress --mode degs --degs 5..17 --active active_588.txt`:

1. **Level 2 (`498` Exact Canonical Leaf Boxes)**: Splitting non-interval `(5,7,8,9)` leaf domains gives `5,132` raw interval boxes -> `536` intra-word pairwise-disjoint boxes -> **`498` canonical dihedral boxes** (`|elig| = {1:14, 2:168, 3:242, 4:74}`, `|pool78| = {0:15, 1:67, 2:163, 3:187, 4:66}`).
2. **Level 3 (`114` Tight Bounding Hulls)**: One `[min, max]` box per Round-1 canonical word (`114` hulls, `13` reflection-symmetric; `|elig| = {1:5, 2:35, 3:56, 4:18}`, `|pool78| = {0:4, 1:18, 2:41, 3:38, 4:13}`).

| Granularity | Policy / Rule file | Parts | `M` | `lambda*`, `tail_d0` | `d=5,6` viol | `d=7` viol | Time |
|---|---|---:|---:|---|---:|---:|---:|
| 498 exact boxes | [rules_fwd_498_b1_78.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_fwd_498_b1_78.txt) (`fewest5s` in `{7,8}`) | 1107 | 60 | `36/1`, `15` | 0, 0 | **258** | 6.85s |
| 498 exact boxes | [rules_fwd_498_uniform_240.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_fwd_498_uniform_240.txt) | 2855 | 240 | `144/1`, `15` | 0, 0 | **310** | 7.09s |
| 498 exact boxes | [rules_fwd_498_canon_min_78.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_fwd_498_canon_min_78.txt) | 1107 | 60 | `36/1`, `15` | 0, 0 | **316** | 5.07s |
| 498 exact boxes | [rules_fwd_498_b2_slack_78.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_fwd_498_b2_slack_78.txt) | 1107 | 60 | `36/1`, `15` | 0, 0 | **343** | 7.32s |
| 498 exact boxes | [rules_fwd_498_uniform78_240.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_fwd_498_uniform78_240.txt) | 2599 | 240 | `144/1`, `15` | 0, 0 | **346** | 8.39s |
| 114 tight hulls | [rules_fwd_114_tight_b1_78.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_fwd_114_tight_b1_78.txt) (`fewest5s` in `{7,8}`) | 335 | 60 | `36/1`, `15` | 0, 0 | **186** | 5.90s |
| 114 tight hulls | [rules_fwd_114_tight_bal.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_fwd_114_tight_bal.txt) (`(a, d_i, b)` balanced) | 334 | 60 | `36/1`, `15` | 0, 0 | **246** | 5.85s |
| 114 tight hulls | [rules_fwd_114_tight_canon_min_78.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_fwd_114_tight_canon_min_78.txt) | 334 | 60 | `36/1`, `15` | 0, 0 | **265** | 6.94s |
| 114 tight hulls | [rules_fwd_114_tight_b2_slack_78.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_fwd_114_tight_b2_slack_78.txt) | 333 | 60 | `36/1`, `15` | 0, 0 | **290** | 8.79s |
| 114 tight hulls | [rules_fwd_114_tight_uniform_240.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_fwd_114_tight_uniform_240.txt) | 709 | 240 | `144/1`, `15` | 0, 0 | **381** | 8.81s |

*(Note: Unconstrained 1-ring rules in [rules_fwd_114_b1_78.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_fwd_114_b1_78.txt) and [rules_fwd_114_uniform.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_fwd_114_uniform.txt) exist on disk, while profiling focused on exact 498 boxes and 114 tight hulls below.)*

**Root-cause diagnosis from `d=7` leaf profiles**:
- **[fwd_498_b1_78_prof7.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/fwd_498_b1_78_prof7.jsonl)**: **`81,868` violated `d=7` leaves** (`258` words: `30` in Round-1 `d=7` words, `228` new receiver words; top word `'5676857'` with `9,840` leaves), `ub` distribution `{6: 55497, 12: 17174, 18: 7269, 24: 1125, 30: 667, 36: 36, 42: 81, 48: 19}`, `kU != []` on `54,947/81,868` leaves.
  - **Why `ub` hits `+48`**: In `fast_compress`'s `build_ub_terms`, an incoming rule (`h = 1 + i`) can only observe the spoke interface (`slots[0..3]` and visible center/neighbor hats/fans); outer 2nd/3rd-ring differences are `open = true`. Consequently, multiple disjoint `F498` boxes sum independently as `+6` `plus_terms`. On the `ub = 48` leaves (`'5556677'`, `19` leaves), `18` distinct `F498B1` parts simultaneously satisfy just the `j=0..3 + j2.hat` filter at spoke `5` (`deg 7`).
- **[fwd_114_tight_b1_78_prof7.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/fwd_114_tight_b1_78_prof7.jsonl)**: Merging each Round-1 word into a single tight hull eliminates intra-word `open`-slot multiple-counting (`+18..+48` vanish completely), cutting violations to **`26,318` `d=7` leaves** (`186` words: `32` in Round-1 `d=7` words, `154` new receiver words; top `'5556776'` with `3,588` leaves), `kU != []` on `7,309/26,318` leaves, and **`ub` distribution `{3: 15373, 6: 10909, 9: 5, 12: 31}`**. Notice `58.4%` (`15,373/26,318`) fail by only `+3` (half-unit charges from reflection-symmetric `3+3` splits), while the remaining receiver overflows reflect both (i) genuine receiver sensitivity and (ii) over-widening past reducible `active_588` embeddings (`19,009/26,318` leaves have `kU = []`).

---

## 4. Negative Controls

| Control / File | Description | Result (`fast_compress` / `val_out.jsonl`) |
|---|---|---|
| [rules_nc_bad56.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_nc_bad56.txt) | 457 parts (`M=60`), all 174 ledgers mis-targeted to `deg <= 6` spokes (`slots[2]` in `{5:325, 6:21}`) | `fast_compress`: Karp `36/1, d0=15`, fails immediately at **`d=5`** (`violated=57`, `0.19s`). `val_out.jsonl`: `viol_words=80, viol_leaves=20233, first_fail=5:55667` |
| [rules_nc_drop_ledger0.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_nc_drop_ledger0.txt) | 598 parts (`M=60`), exact `rules_orig` minus only Ledger 0's 2 parts | `fast_compress`: `d=5,6,7: violated=0`, fails at **`d=8`** (`violated=1`, `31.33s`) |
| [rules_rsst71.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_rsst71.txt) | 71 RSST `drule` parts only (`M=60`) | `fast_compress`: `d=5,6: 0`, fails at **`d=7`** (`violated=79`, `2.47s`); `2,477` profiled leaves (`d=7..10`) |
| [rules_rsst71_st40.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/rules/rules_rsst71_st40.txt) | 71 `drule` + 40 `ST` parts (`M=60`) | `fast_compress`: `d=5,6: 0`, fails at **`d=7`** (`violated=78`, `2.73s`); `4,258` profiled leaves (`d=7,8`) |
| `L000_drop..L007_drop` ([sweep_30_ref.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/sweep_30_ref.jsonl)) | Dropping any one of ledgers `0..7` from the 604-part baseline | **8/8 FAIL** (`L000` at `d=8`, `L001..L007` at `d=7`) |

---

## 5. Key Files & Scripts Owned by Track 2

- Ledger construction & policy generators: [prepare_ledgers.py](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/prepare_ledgers.py), [run_extra_policies.py](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/run_extra_policies.py), [ledger_meta.json](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/ledger_meta.json)
- Single-ledger sweep engine & case generators: [fast_ledger_sweep.cpp](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/fast_ledger_sweep.cpp), [fast_ledger_sweep](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/fast_ledger_sweep), [gen_ledger_sweep.py](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/gen_ledger_sweep.py), [summarize_sweep.py](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/summarize_sweep.py), [sweep_30.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/sweep_30.txt), [sweep_cases_821.txt](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/sweep_cases_821.txt)
- Round-2 constructive FORWARD scripts: [analyze_round2_forward.py](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/analyze_round2_forward.py), [test_fwd_114_tight.py](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/test_fwd_114_tight.py), [test_fwd_balanced.py](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/test_fwd_balanced.py)
- Verified JSONL outputs: [val_out.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/val_out.jsonl), [sweep_30_ref.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/sweep_30_ref.jsonl), [sweep_30_mono.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/sweep_30_mono.jsonl), [round1_rsst71_violated.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/round1_rsst71_violated.jsonl), [round1_rsst71_st40_violated.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/round1_rsst71_st40_violated.jsonl), [fwd_498_b1_78_prof7.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/fwd_498_b1_78_prof7.jsonl), [fwd_114_tight_b1_78_prof7.jsonl](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/fwd_114_tight_b1_78_prof7.jsonl)
