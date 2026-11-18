# Track 3 Report: 41-Position Template Occupancy, Symmetries, Two-End-Ring Type Alphabet, and Degree-Alphabet Coarsening

**Owner:** `alphabet-sym`  
**Workspace:** `/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track3_alphabet/`  
**Verification engine:** `/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress` against `beat_633/data/pool_input.txt` and `active_588.txt` (588 active configs extracted from `dissipation/families/atlas_page/rule-atlas.html` `proofs["ext588"]["used"]`, `SCALE 60`).

---

## Executive Summary

1. **41-Position Atlas Template Geometry (Step 1):**  
   All four 4CT discharging rule sets — **RSST 71** (71 parts), **Outside 854** (79 parts), **Outside 588** (604 parts), and **Inoue et al. 2026** (84 oriented graph rules = 43 base rules, mapped geometrically around `(s, d) -> (H, s(T))`) — embed cleanly inside the 41-position template (`H`, 8 spokes `s(o)`, 8 hats `h(o)`, up to 3 fans `f1..f3(o)` for `o in {-3,-2,-1,0,1,2,3,4}`).  
   - **Sharp structural boundary:** RSST 71, Outside 854, and Inoue 2026 strictly confine all 2nd-ring conditions to the **central 4 hats `{h(L1), h(T), h(R1), h(R2)}`** and **fans of `{L1, T, R1}`** (occupying **18**, **18**, and **19** of 41 positions, with **0** outer hats and **0** outer fans). Only **Outside 588** populates **all 41 positions** (`2,466` outer hat conditions and `994` outer fan conditions; `16.40` mean non-wildcard slot conditions/rule vs `5.93–6.56` in the other three).
   - **Symmetry & retargeting:** All four proofs have **0 unpaired mirror rules** (`38`, `42`, `306`, and `43` mirror classes). Under full hub-picture dihedral equivalence `D_h`, RSST 71 (`37` pictures) and Outside 854 (`41` pictures) have **0** retargeting pictures, whereas Outside 588 (`221` pictures) has **82** retargeting pictures (`72` `SP_` + `10` `ST_` tunnels).
   - **Alphabet usage:** Across all four proofs, only **9 of 15** intervals on `{5,6,7,8,9+}` ever appear (`=5, <=6, =6, >=6, =7, >=7, =8, >=8, =9+`; `0` occurrences of `<=7, <=8, 6..7, 6..8, 7..8`). RSST 71 and Inoue 2026 never distinguish `8` vs `9+` in any slot (`0` `=8`, `0` `=9+`), whereas Outside 854 (`N2`) and Outside 588 (`SP_/ST_`) introduce `=8` and `=9+` strictly on **spokes** (`0` `=8/=9+/>=8` in hats or fans).

2. **Two-End-Ring Type Alphabet Hypothesis (Step 2):**  
   Decomposing each rule around edge `H -> T` into `(Sender1Ring, Receiver1Ring, Extra2Ball)` refutes exact 1-ring sufficiency (`amount = TABLE[type(sender_1ring), type(receiver_1ring)]`) across all three hub-language proofs at `d >= 6`, and across `d=5..8` in Outside 588:
   - **Rule-level pure end-ring share:** `35/71` (`49.3%`) in RSST 71, `35/79` (`44.3%`) in Outside 854, and only `35/604` (`5.79%`) in Outside 588 (`30/84 = 35.71%` in Inoue 2026). Outside 588 also has **14** `(Sender1Ring, Receiver1Ring)` rule-level keys (7 mirror pairs of `SP_` rules) carrying conflicting weights (`+3` vs `+6`) separated solely by `6–11` Extra2Ball guards.
   - **Exact Extra2Ball ambiguity (eliminating random-sampling sparsity):** On `d=5`, RSST 71 and Outside 854 are **0% ambiguous** (`0/650,000` exhaustive cells, `sum_of_ranks = 100` across `100` active hinges = exact rank 1 per hinge; `4` across per-`T` blocks), whereas Outside 588 already has `6,012/701,000` (`0.86%`) ambiguous cells at `d=5` (`171/231 = 74.03%` on `d=5` rule-support keys; `sum_of_ranks = 122`). On rule-support `(Sender1Ring, Receiver1Ring)` keys across `d=5..8`, **61.02%** (`432/708` in RSST 71), **64.97%** (`512/788` in Outside 854), and **93.51%** (`3963/4238` in Outside 588) have non-constant charge across Extra2Ball equivalence classes (with `d=6..8` ambiguity at `57.5%–96.7%`).

3. **Degree-Alphabet Coarsening on the 588-Config World (Step 3):**  
   Uniform literal coarsening of the fixed 604-part `synth_rules_588.txt` tested with `fast_compress` reveals a **sharp per-layer alphabet threshold**:
   - **Collapsing `{8, 9+} -> 8+` fails:** `P_89_drop_fans` (`>=6, >=7, >=8` partition atoms `{5},{6},{7},{8+}`) triggers **`violated = 9,662`** in full `--mode sep` (`d=7: 2,444; d=8: 4,549; d=9: 2,419; d=10: 250`, `rc=1`; `116` at `d=7` in `--mode degs`; deduplicating 62 merged duplicates to 542 parts still yields `114` at `d=7`). Keeping `=8` and its fans intact while widening only `=9+ -> >=8` inside `SP_` rules (`diag_9to8p_SP_`) already produces `106` violations at `d=7` (whereas widening `=9+ -> >=8` inside `ST_` tunnels passes `d=5..9`!). Even collapsing `{8, 9+} -> 8+` solely on outer spokes (`|o| >= 2`) gives `105` violations at `d=7`. Dropping fans on `=8` spokes alone (`ablation_drop_fans_on_8`) gives `4` violations at `d=7`, and keeping `f0, f2` on `8+` (`P_89_keep_f02`) triggers `fast_compress.cpp:189` assertion `!(link[i] >= 9 && j == 2)` when adjacent-spoke framing hits a `>=9` spoke's middle fan slot.
   - **Coarsest verified `violated == 0` alphabet (`P_789_fans_plus_outer_hats`):** Keeping `{5},{6},{7},{8},{9+}` on `H` + 8 spokes and `{5},{6},{7},{8+}` on the 4 central hats `{h(L1), h(T), h(R1), h(R2)}`, while collapsing **`{7, 8, 9+} -> 7+`** (i.e., **3 atoms `{5}, {6}, {7+}` = threshold bits `>=6, >=7` only**) across **all 24 fan positions and all 4 outer hats** (`h(o)` outside `{-1,0,1,2}`, modifying `32` `=7 -> >=7` literals across `22` mirror-closed rules), **preserves `violated = 0, thin = 0` across all `d = 5..17`** with unchanged Karp bound **`lambda* = 36/1 < 60, max_cp = 36, tail_d0 = 15`** (`131.88s`, `rc=0`, matching baseline `116.98s`).
   - **Exact tightness boundary (negative controls):** Extending `{7, 8, 9+} -> 7+` to the 4 central hats (`P_789_2nd_only`, `P_789_hats_only`) breaks at `d=8` (**`violated = 90`** in full `--mode sep`, `118.92s`, `rc=1`; early-stopped `3` at `d=8` in `--mode degs`). Coarsening fans one step past `{5},{6},{7+}` (`P_67_fans_only`: `136` at `d=7`; `P_56_fans_only`: `158` at `d=6`; `P_ge6_fans_only`: `147` at `d=7`; `P_ge7_fans_only`: `158` at `d=6`; `SingleThresh_fans_le6_ge7`: `47` at `d=7`) or enforcing global 2-atom / single-threshold alphabets (`P_ge6`: `lambda*=102/1, tail_d0=999999`; `SingleThresh_all_le6_ge7_ge8`: `lambda*=363/5, tail_d0=999999`) all fail cleanly.

---

## 1. 41-Position Template Mapping, Alphabet Usage, and Symmetries

Scripts: [`common_rules.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track3_alphabet/common_rules.py), [`step1_template_sym.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track3_alphabet/step1_template_sym.py) -> [`step1_results.json`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track3_alphabet/step1_results.json).

### 1.1 Proof Overview & Symmetries

| Metric | RSST 71 | Outside 854 | Outside 588 | Inoue 2026 |
|---|---:|---:|---:|---:|
| Oriented rules / parts | 71 | 79 (`71 drule + 8 N2`) | 604 (`71 drule + 493 SP_ + 40 ST`) | 84 (`43` base `.rule` graphs) |
| Hub degrees | `5:6, 6:14, 7:40, 8:11` | `5:6, 6:14, 7:48, 8:11` | `5:26, 6:30, 7:395, 8:153` | `=5:1, <=6:6, =6:6, =7:64, =8:7` |
| Weights (`w` at `SCALE 60`) | `6: 71` | `6: 79` | `-6: 20, 3: 300, 6: 284` | `6: 83, 12: 1` |
| Slot non-wildcard conds (`total / mean / min..max`) | `421 / 5.93 / 1..9` | `493 / 6.24 / 1..9` | `9908 / 16.40 / 1..24` | `551 / 6.56 / 0..11` |
| Conditioned positions (of 41) | **18** | **18** | **41 (all)** | **19** |
| Mirror (`self / pairs / classes / unpaired`) | `5 / 33 / 38 / 0` | `5 / 37 / 42 / 0` | `8 / 298 / 306 / 0` | `2 / 41 / 43 / 0` |
| Distinct dihedral hub pictures / ledgers | `37 / 37` | `41 / 41` | `221 / 221` | `43 base rules (74 partial-arc)` |
| Retargeting pictures / mirror-sym pictures | `0 / 4` | `0 / 4` | `82 (72 SP, 10 ST) / 10` | N/A (`74` partial hub arcs) |

### 1.2 Layer-Wise Template Occupancy

| Template Layer (Positions) | RSST 71 | Outside 854 | Outside 588 | Inoue 2026 |
|---|---:|---:|---:|---:|
| Hub `H` (1 pos) | 71 | 79 | 604 | 84 |
| Target spoke `s(T)` (1 pos) | 71 | 79 | 604 | 81 (`rule001, rule003_1/_2` `*`) |
| Adjacent spokes `s(L1), s(R1)` (2 pos) | 116 | 132 | 1180 | 128 |
| Outer spokes `s(L3,L2,R2,R3,R4)` (5 pos) | 162 | 194 | 2378 | 196 |
| Target hats `h(T), h(R1)` (2 pos) | 22 | 22 | 850 | 46 |
| Central bridge hats `h(L1), h(R2)` (2 pos) | 40 | 56 | 1052 | 64 |
| Outer hats `h(L3,L2,R3,R4)` (4 pos) | **0** | **0** | **1414** | **0** |
| Target fans `f1..f3(T)` (3 pos) | 4 | 4 | 594 | 12 |
| Adjacent fans `f1..f3(L1, R1)` (6 pos) | 6 | 6 | 842 | 24 |
| Outer fans `f1..f3(L3,L2,R2,R3,R4)` (15 pos) | **0** | **0** | **994** | **0** |

*Note on Inoue 2026 naive BFS roles vs 41-position embedding:* In [`build_atlas.py`](file:///Users/fulkanjou/GraphColour/dissipation/families/code/build_atlas.py), naive BFS from `[s, d]` mixes geometrically distinct template positions whenever hub neighbors form a partial arc (`74/84` rules): `BFS k=0 -> H (84)`, `BFS k=1 -> s(T) (84)`, `BFS k=2 -> 4 roles (s(L1):42, s(R1):39, s(L2):1, s(R2):1)`, peaking at `BFS k=5 -> 15 distinct roles`. Cyclic triangulation embedding (`common_rules.py:load_nl26()`) maps all `84` rules consistently onto the 41 positions with 0 unassigned or colliding vertices.

### 1.3 Degree-Interval Alphabet Usage (40 Outer Slots, Non-Wildcard)

| Interval | RSST 71 (421) | Outside 854 (493) | Outside 588 (9,908) | Outside 588 Spokes / Hats / Fans | Inoue 2026 (551) |
|---|---:|---:|---:|---:|---:|
| `=5` | 210 | 242 | 4307 | `1424 / 1779 / 1104` | 230 |
| `<=6` | 24 | 24 | 132 | `18 / 82 / 32` | 26 |
| `=6` | 76 | 100 | 2090 | `1138 / 708 / 244` | 104 |
| `>=6` | 34 | 34 | 943 | `38 / 385 / 520` | 56 |
| `=7` | 20 | 22 | 1021 | `965 / 32 / 24` | 52 |
| `>=7` | 53 | 53 | 929 | `93 / 330 / 506` | 71 |
| `=8` | **0** | **6** (`N2` spokes) | **252** | `252 / 0 / 0` | **0** (`7` at hub `H`) |
| `>=8` | 4 | 4 | 4 | `4 / 0 / 0` | 12 |
| `=9+` | **0** | **8** (`N2` spokes) | **230** | `230 / 0 / 0` | **0** |
| `<=7,<=8,6..7,6..8,7..8` | 0 | 0 | 0 | `0 / 0 / 0` | 0 |

---

## 2. Two-End-Ring Type Alphabet Test (`SenderRingType` x `ReceiverRingType`)

Scripts: [`step2_two_end_rings.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track3_alphabet/step2_two_end_rings.py), [`step2_extra_checks.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track3_alphabet/step2_extra_checks.py), [`step2_by_hub.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track3_alphabet/step2_by_hub.py) -> [`step2_results.json`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track3_alphabet/step2_results.json), [`step2_extra_results.json`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track3_alphabet/step2_extra_results.json), [`step2_by_hub.json`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track3_alphabet/step2_by_hub.json).

Each rule centered at edge `H -> T` decomposes into:
- **Shared Hinge (4 pos):** `{H, s(T), s(L1), s(R1)}`
- **Sender 1-Ring:** Shared Hinge + outer spokes `s(o)` (`o not in {-1,0,1}`)
- **Receiver 1-Ring (`R_only` / `R_full`):** `{h(T), h(R1), f1..f3(T)}` (+ Shared Hinge for `R_full`)
- **Extra 2-Ball (28 pos):** outer hats `h(o)` (`o not in {0,1}`) and non-target fans `f1..f3(o)` (`o != 0`)

### 2.1 Rule-Level & Concrete 2-Ball Results

| Metric | RSST 71 | Outside 854 | Outside 588 | Inoue 2026 |
|---|---:|---:|---:|---:|
| Pure end-ring rules (`Extra2Ball = *`) | `35 / 71 (49.3%)` | `35 / 79 (44.3%)` | `35 / 604 (5.79%)` | `30 / 84 (35.71%)` |
| Unique `(S, R_full)` rule keys / w conflicts | `67 / 0` | `75 / 0` | `532 / 14` (`7` `SP_` pairs: `+3` vs `+6`) | `84 / 0` |
| `M_rule[S, R_full]` shape / rank / `rank90` | `67x42 / 42 / 34` | `75x46 / 46 / 38` | `445x275 / 225 / 151` | `84x60 / 60 / 52` |
| `M_rule[S, R_only]` shape / rank / `rank90` | `67x5 / 5 / 3` | `75x5 / 5 / 3` | `445x130 / 100 / 49` | `84x17 / 17 / 9` |
| `d=5` exhaustive `ambig / nonzero` cells | `0 / 650,000 (0%)` | `0 / 650,000 (0%)` | `6,012 / 701,000 (0.86%)` | — |
| `d=5` hinges: `active / sum_ranks` (per-`T` sum) | `100 / 100` (`4`) | `100 / 100` (`4`) | `100 / 122` (`18`) | — |
| Random nonzero `(S, R)` ambig (`1500/deg`) | `420 / 1908 (22.01%)` | `420 / 1908 (22.01%)` | `426 / 1908 (22.33%)` | — |
| Part-support `(S, R)` ambig (`10/part`) | `432 / 708 (61.02%)` | `512 / 788 (64.97%)` | `3963 / 4238 (93.51%)` | — |
| Part-support ambig by hub (`5 / 6 / 7 / 8`) | `0% / 92.9% / 57.5% / 66.4%` | `0% / 92.9% / 64.6% / 66.4%` | `74.0% / 96.3% / 93.6% / 96.7%` | — |
| Sampled hinges (`d=5..8`): `active / sum_ranks` | `220 / 308` | `220 / 308` | `237 / 468` | — |
| Sampled hinges: distinct `S` / `R` types sum | `674 / 327` | `678 / 327` | `1079 / 544` | — |

**Key takeaway:** Comparing against `stage0/alphabet_test.py` (which obtained `3/54,410`, `3/54,690`, and `180/73,495` ambiguous probes because uniform 2-ball sampling mostly hits zero-transfer or `d=5` configurations—only `3/1500` random `d=8` keys trigger any rule), exact Extra2Ball equivalence-class enumeration shows that **`d=5` is genuinely rank-1 per hinge in RSST 71 and Outside 854**, whereas for **`d >= 6` (and all degrees in Outside 588)**, `57.5%–96.7%` of rule-active `(Sender1Ring, Receiver1Ring)` configurations vary with Extra2Ball variables. In Outside 588, 14 `(S, R)` keys (`SP_12052/12219`, `SP_40424/41952`, `SP_40773/41815/42239`, `SP_41409/42133`, `SP_53830/72063`, `SP_66437/66609/66882`, `SP_66438/66610/67314` and mirror mates) even transfer `+3` vs `+6` for the exact same `(Sender1Ring, Receiver1Ring)`.

---

## 3. Degree-Alphabet Coarsening on the 588-Config World (`fast_compress`)

Script: [`step3_alphabet_coarsening.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track3_alphabet/step3_alphabet_coarsening.py) -> [`step3_results.json`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track3_alphabet/step3_results.json), rules in `coarsened_rules/*.txt`.

Every coarsening replaces each slot interval `[lo, hi]` with its tightest enclosing interval in the coarse alphabet while preserving mirror closure (`mirror_closed: true` asserted on all generated files). Because `fast_compress.cpp` requires exact fan count match (`F.size() == sb.fans.size()`) when `any_fan` holds and forbids middle fan testing on `>=9` (`assert(!(link[i] >= 9 && j == 2))`), multi-arity spokes drop fans (`nf=0`); keeping `f0, f2` on `>=8` spokes (`P_89_keep_f02`) aborts at `fast_compress.cpp:189` (`rc=-6`) when adjacent-spoke rules rotate `f0`/`f2` onto `j=2` of a `>=9` spoke.

### 3.1 Full `--mode sep` Verification (`d = 5..17` + Karp Tail, `SCALE 60`, `588` Configs)

| Scheme | Rule File | `rc` | Karp `lambda*` / `tail_d0` | Violated (`d=5..17`) | Total Secs | Role |
|---|---|---:|---|---:|---:|---|
| **`baseline`** | `coarsened_rules/baseline.txt` (`== synth_rules_588.txt`) | **0** | `36/1` / `15` (`max_cp=36`) | **0** (`thin=0`) | 116.98s | Exact 588 baseline |
| **`P_789_fans_plus_outer_hats`** | `coarsened_rules/P_789_fans_plus_outer_hats.txt` | **0** | `36/1` / `15` (`max_cp=36`) | **0** (`thin=0`) | 131.88s | **Coarsest passing** (`{5},{6},{7+}` on all 24 fans + outer hats; `22` rules / `32` lits `=7-> >=7`) |
| `P_789_2nd_only` | `coarsened_rules/P_789_2nd_only.txt` | 1 | `36/1` / `15` | **90** (all at `d=8`) | 118.92s | **Tight negative control** (adding 4 central hats to `P_789_fans_plus_outer_hats` breaks `d=8`) |
| `P_89_drop_fans` | `coarsened_rules/P_89_drop_fans.txt` | 1 | `36/1` / `15` | **9,662** (`d=7:2444, 8:4549, 9:2419, 10:250`) | 126.79s | **Negative control** (`{8,9+}->8+`, `>=6,>=7,>=8` closure) |
| `P_ge6` | `coarsened_rules/P_ge6.txt` | 3 | `102/1 > 60` / `999999` (`max_cp=102`) | Karp fail | 0.22s | **Negative control** (`{5},{6+}` 1-bit) |
| `SingleThresh_all_le6_ge7_ge8` | `coarsened_rules/SingleThresh_all_le6_ge7_ge8.txt` | 3 | `363/5 > 60` / `999999` (`max_cp=141`) | Karp fail | 0.18s | **Negative control** (no bounded `=6, =7, =8`) |

### 3.2 Complete Layer & Partition Screening (`--mode degs --degs 5,6,7,8,9`)

| Partition / Coarsening Scheme | Scope | `parts` / `nlits` | `rc` | First Failed `d` (`violated`) or Karp |
|---|---|---:|---:|---|
| `P_89_drop_fans` (`{5},{6},{7},{8+}`) | All 40 slots | `604 / 9646` | 1 | `d=7` (`116`) |
| `P_89_drop_fans_dedup` (`{5},{6},{7},{8+}`) | All 40 slots (merged dups dropped) | `542 / 8708` | 1 | `d=7` (`114`) |
| `P_89_outer_spokes_only` | Outer spokes `\|o\|>=2` | `604 / 9752` | 1 | `d=7` (`105`) |
| `P_89_nonT_spokes_only` | Non-target spokes `o!=0` | `604 / 9668` | 1 | `d=7` (`116`) |
| `only_9_to_8p` / `diag_9to8p_SP_` | Only `=9+ -> >=8` (all / `SP_` only, 0 fans dropped) | `604` | 1 | `d=7` (`106`) |
| `diag_9to8p_ST` | Only `=9+ -> >=8` in `ST_` tunnels | `604` | **0** | **`violated=0` on `d=5..9`** (`61.64s`) |
| `only_8_to_8p_dropf` / `ablation_drop_fans_on_8` | `=8 -> >=8` (drop fans) / keep `=8` separate, drop fans | `604` | 1 / 1 | `d=7` (`115`) / `d=7` (`4`) |
| `P_78`, `P_67`, `P_67_89`, `P_789` | All 40 slots | `604` | 1 | `d=7 (840)`, `d=6 (930)`, `d=6 (934)`, `d=7 (1827)` |
| `P_56`, `P_56_89`, `P_ge6`, `P_ge7`, `P_ge8`, `SingleThresh_all_*` | All 40 slots | `604` | 3 | Karp `lambda* = 72/1 .. 282/1 > 60`, `tail_d0 = 999999` |
| `P_789_fans_only` (`{5},{6},{7+}`) | All 24 fans | `604 / 9908` | **0** | **`violated=0` on `d=5..9`** (`70.26s`) |
| `P_789_outer_hats_only` (`{5},{6},{7+}`) | Outer hats `o not in {-1,0,1,2}` | `604 / 9908` | **0** | **`violated=0` on `d=5..9`** (`89.69s`) |
| `P_789_outer_2nd_only` (`{5},{6},{7+}`) | Outer hats + outer fans `\|o\|>=2` | `604 / 9908` | **0** | **`violated=0` on `d=5..9`** (`82.39s`) |
| `P_789_fans_plus_outer_hats` (`{5},{6},{7+}`) | **All 24 fans + outer hats** | `604 / 9908` | **0** | **`violated=0` on `d=5..9`** (`65.01s`) & **`d=5..17`** (`131.88s`) |
| `P_789_hats_only` / `P_789_2nd_only` | All 8 hats / all 32 2nd-ring slots | `604 / 9908` | 1 | `d=8` (`3` in `--mode degs`; `90` in full `--mode sep`) |
| `P_67_2nd_only`, `P_56_2nd_only`, `P_ge6_2nd_only`, `P_ge7_2nd_only` | All 32 2nd-ring slots | `604` | 1 | `d=6 (112)`, `d=7 (1336)`, `d=6 (112)`, `d=7 (1336)` |
| `SingleThresh_2nd_only_{le6_ge7, ge6_ge7}` | All 32 2nd-ring slots | `604 / 9908` | 1 | `d=7 (220)`, `d=7 (291)` |
| `P_67_fans_only`, `P_56_fans_only`, `P_ge6_fans_only`, `P_ge7_fans_only` | All 24 fans | `604` | 1 | `d=7 (136)`, `d=6 (158)`, `d=7 (147)`, `d=6 (158)` |
| `SingleThresh_fans_le6_ge7` | All 24 fans (drops `=6`) | `604 / 9908` | 1 | `d=7` (`47`) |

### 3.3 Coarsest Surviving Template Alphabet Summary

For the 588-config rule set (`synth_rules_588.txt`) under uniform literal widening, the minimal coarsest viable partition per template layer is strictly stratified:
1. **Hub `H` & 8 Spokes `s(o)`:** **5-atom `{5}, {6}, {7}, {8}, {9+}`** (collapsing `{8, 9+} -> 8+`, `{7, 8}`, `{6, 7}`, or `{5, 6}` breaks `fast_compress` at `d=6–7` or Karp tail).
2. **4 Central Hats `{h(L1), h(T), h(R1), h(R2)}`:** **4-atom `{5}, {6}, {7}, {8+}`** (`8` vs `9+` is already unused; collapsing `{7, 8+} -> 7+` breaks `d=8` with `violated = 90`).
3. **4 Outer Hats + All 24 Fans:** **3-atom `{5}, {6}, {7+}`** (= 2 threshold bits `>=6, >=7`, `P_789_fans_plus_outer_hats`), verified **`violated = 0, thin = 0, lambda* = 36/1, tail_d0 = 15`** across all `d = 5..17`.
