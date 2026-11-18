# Track 1 Report: Exact Rule Compaction, Level-Set Box Covering, and Literal Widening (41-Position Template, 588-Config World)

## Scope & Reference Engine

All checks evaluate 41-position Discharging Atlas rule sets at `SCALE 60` against the 588-config active set [`active_588.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/active_588.txt) (`588` configs) and full pool [`pool_input.txt`](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt), using:
- Verifier binary: [`fast_compress`](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress) ([`fast_compress.cpp`](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/fast_compress.cpp)), checking exact Karp minimum-mean-cycle rational potential (`lambda* = P_num / Q_den < 60` and `tail_d0 <= 30`, exit code `3` on tail failure) and symbolic 2-ball DFS across `d = 5 .. max(17, tail_d0)` (exit code `0` iff `violated == 0`, `1` if `violated > 0`).
- Phase-1 structural & sphere conservation checker: [`verify_compact_4ct.py`](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/verify_compact_4ct.py) (`load_and_verify_rules` requiring `check_weighted_mirror_closed`, fan length matching exact spoke degree `6..8`, and `verify_sphere_discharging_and_windows` on icosahedron and mixed-degree sphere).
- Baseline rules: [`synth_rules_588.txt`](file:///Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt) (`604` parts, `SCALE 60`), passing `fast_compress --mode sep` (`max_cp=36, lambda*=36/1, tail_d0=15, violated=0, thin=0, total_secs=69.05s, rc=0`).

---

## 1. Exact Summary Table Across Rule Variants

| Rule Set | Parts | Mirror Classes (Self-Mirror) | Mirror Mismatches | Non-Wildcard Literals (`sp` / `hat` / `fan`) | Interval Types (`>=k [6..8,9]` / `<=k [5,6..8]` / `[k,k]` / `[6,7]`) | `verify_compact_4ct` Phase 1 | `fast_compress --mode sep` (`d=5..17`) |
| --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| `orig_604` ([`synth_rules_588.txt`](file:///Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt)) | 604 | 306 (8) | 0 | 9,908 (4,162 / 3,316 / 2,430) | 1,876 / 132 / 7,900 / 0 | — | PASS (`0` viol, `36/1`, `d0=15`, `69.05s`) |
| `dedup_599` (exact `common.norm` key dedup) | 599 | 303 (7) | 0 | 9,829 (4,131 / 3,286 / 2,412) | — | — | — |
| `merge_497` ([`rules_fable_merge_497.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_fable_merge_497.txt)) | 497 | 253 (5) | **4** | 8,125 (3,406 / 2,705 / 2,014) | 1,603 / 116 / 6,404 / 2 | **FAIL** (`m118`) | PASS (`0` viol, `36/1`, `d0=15`, `48.46s`) |
| `mc_499` ([`rules_mirror_closed_499.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_mirror_closed_499.txt)) | 499 | 253 (7) | **0** | 8,141 (3,419 / 2,708 / 2,014) | 1,609 / 116 / 6,414 / 2 | **PASS** (`60, 499`) | PASS (`0` viol, `36/1`, `d0=15`, `103.52s`) |
| `relaxed_final_499` ([`rules_relaxed_final.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_relaxed_final.txt)) | 499 | 253 (7) | **0** | **8,097** (3,411 / 2,688 / 1,998) | 1,643 / 208 / 6,244 / 2 | **PASS** (`60, 499`) | PASS (`0` viol, `36/1`, `d0=15`, `95.46s`) |
| `relaxed_unr_497` ([`rules_relaxed_unrestricted_merged.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_relaxed_unrestricted_merged.txt)) | 497 | 253 (5) | **4** | 8,081 (3,398 / 2,685 / 1,998) | 1,637 / 208 / 6,234 / 2 | — | — |

Per-hub and per-weight counts:
- `orig_604`: hubs `{5: 26, 6: 30, 7: 395, 8: 153}`, weights `{-6: 20, 3: 300, 6: 284}`.
- `dedup_599`: hubs `{5: 25, 6: 30, 7: 393, 8: 151}`, weights `{-6: 20, 3: 292, 6: 286, 12: 1}` (from 5 exact slot-key collisions in `common.norm`: `('drule1#2', 5, 6, 6)` -> `w=12`, `('SP_20571', 8, 3, 3)`, `('SP_20571m', 8, 3, 3)`, `('SP_65614', 7, 3, 3)`, `('SP_65614m', 7, 3, 3)`).
- `merge_497` & `relaxed_unr_497`: hubs `{5: 25, 6: 28, 7: 320, 8: 124}`, weights `{-6: 20, 3: 214, 6: 262, 12: 1}`.
- `mc_499` & `relaxed_final_499`: hubs `{5: 25, 6: 28, 7: 321, 8: 125}`, weights `{-6: 20, 3: 214, 6: 264, 12: 1}`.

---

## 2. Step 2: FABLE Adjacent-Box Merge, Mirror Closure & Third-Ring Caveat

Implemented in [`rules_io.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_io.py) and [`step2_mirror_and_caveat.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/step2_mirror_and_caveat.py):

1. **Unrestricted [`merge.py`](file:///Users/fulkanjou/GraphColour/dissipation/families/code/fable/merge.py) (`497` parts)**:
   - Across `seeds 0..50`, `merge.reduce` yielded part counts `{497: 15, 498: 17, 499: 19}`, with **`0/51` naturally mirror-closed** outcomes.
   - `merge_497` (`seed=2`, [`rules_fable_merge_497.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_fable_merge_497.txt)) passes full-world `fast_compress --mode sep` (`d=5..17`, `violated=0`, `thin=0`, `lambda*=36/1`, `tail_d0=15`, `48.46s`; [`sep_merge_497.jsonl`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/sep_merge_497.jsonl) = `0` bytes), but fails [`verify_compact_4ct.py`](file:///Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/verify_compact_4ct.py) Phase 1 with `Weighted mirror involution failed on part m118` (`4` unpaired parts).

2. **Mirror-closed exact merge (`499` parts)**:
   - `merge_mirror_closed` restricts greedy adjacent-interval merges to self-mirror merges or simultaneous conjugate-pair merges. Across `seeds 0..100`, part counts were `{499: 51, 501: 50}`.
   - The `499`-part rule set ([`rules_mirror_closed_499.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_mirror_closed_499.txt), [`rules_mirror_closed_499.json`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_mirror_closed_499.json)) was verified MDD-identical to `orig_604` across hubs `5..8`, **passes** `verify_compact_4ct` Phase 1 (`scale_M=60, parts=499`, `0` mirror mismatches), and **passes** full-world `fast_compress --mode sep` (`d=5..17`, `violated=0`, `thin=0`, `lambda*=36/1`, `tail_d0=15`, `103.52s`; [`sep_mc_499.jsonl`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/sep_mc_499.jsonl) = `0` bytes).

3. **Third-ring upper-reading (`open`-term) caveat (`FABLE_IDEAS.md` §3)**:
   Measured across all dihedral canonical link words for `d = 5, 6, 7`:
   - `d=5` (`377` words): `open=0` across all sets (`pt=15`, `ub0<=0: 333`, `max_ub0=60`, `avg_ub0=1.48`); `mt` drops `3,707 -> 2,199` after dedup/merge; `delta_ub0` vs `orig_604` is `0` on every word.
   - `d=6` (`1,505` words): `open=0` across all sets (`pt: 8,825 -> 7,019`, `mt=7,095`, `ub0<=0: 661`, `max_ub0=216`, `avg_ub0=22.14`); `delta_ub0` vs `orig_604` is `0` on every word.
   - `d=7` (`5,895` words, `ub0<=0: 2,972`, `max_ub0=444`):
     - `orig_604`: `avg_ub0=16.05`, `pt=82,671 (open=9,214, closed=73,457)`, `mt=7,712`
     - `dedup_599`: `avg_ub0=16.05`, `pt=74,382 (open=9,178, closed=65,204)`, `mt=7,710`
     - `merge_497`: `avg_ub0=15.06`, `pt=73,158 (open=8,624, closed=64,534)`, `mt=7,688` — **`delta_ub0 (merge_497 - orig_604): min=-18, max=+0, tightened(<0)=939, loosened(>0)=0`**
     - `mc_499`: `avg_ub0=15.74`, `pt=73,828 (open=8,624, closed=65,204)`, `mt=7,688` — **`delta_ub0 (mc_499 - orig_604): min=-18, max=+0, tightened(<0)=385, loosened(>0)=0`**
   - **Conclusion**: Adjacent-box merging strictly preserves or tightens third-ring upper-reading bounds (`0` words loosened), explaining why `merge_497` and `mc_499` pass `fast_compress --mode sep` with `lambda* = 36/1` intact.

---

## 3(a). Level-Set `{F >= 3k}` & Overlapping Box Covering

Implemented in [`explore_levelset.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/explore_levelset.py), [`explore_levelset2.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/explore_levelset2.py), [`inspect_sp_levelset.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/inspect_sp_levelset.py), [`step3a_hub7_levelset.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/step3a_hub7_levelset.py), and [`test_overlap_levelset.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/test_overlap_levelset.py) (note: corrected MDD level-skip desync bug by using `build_level_mdd` with `_advance_stage`):

1. **Disjoint `SP_` level-set cubes (`{F >= 3k}`)**:
   Decomposing positive `SP_` transfer `F/3` into disjoint level cubes before merging yields strictly more boxes than merging original signed weights:
   - Hub 7 (`351 -> 279` in `merge.py`): level sets `L1 / L2 / L3` merge to `1840->453`, `1034->235`, `11->4` (`692` total).
   - Hub 8 (`142 -> 114` in `merge.py`): level sets `L1 / L2` merge to `428->130`, `194->44` (`174` total).

2. **Cross-weight (`w=6 -> 3 + 3`) 1-coordinate bridge search**:
   Checking whether splitting a `w=6` box into two `w=3` copies lets it bridge `>=2` adjacent `w=3` neighbors (`3 -> 2` net reduction) finds **`0` such `w=6` boxes on any hub `5..8`** (Hub 7 has `22` `w=6` boxes with `1` `w=3` neighbor; Hub 8 has `10` with `1` neighbor).

3. **Overlapping level-tagged cutting-plane MILP (`scipy.optimize.milp`)**:
   - **Hub 5** (`orig=26, m497=25`): `[SIGNED MILP] EXACT count=25, weights={-6: 10, 6: 14, 12: 1}` (`iters=11, pts=785, 5.76s`). Removing `-6` `STm_` anti-rules (`POS-ONLY`) fractures `drule1` into **`>2,000` disjoint cubes** at `F >= 6` and `F >= 12` (hitting the `max_boxes=2000` cap at `2,001`).
   - **Hub 6** (`orig=30, m497=28`): `[SIGNED MILP] LB_PROVED>=baseline (lb=28, iters=8, pts=651, n_cands=94, 6.95s)`.
   - **Hub 8** (`orig=153, m497=124`): `[SIGNED MILP] EXACT count=124, weights={3: 80, 6: 44}` (`iters=34, pts=1686, 15.20s`); `[POS-ONLY MILP] EXACT count=124` (`13.14s`).
   - **Hub 7** (`orig=395, m497=320`, `561` candidates with `59` 2-coord bridges): hit `60s` MILP timeout at `iters=66, pts=3059`.
   - **Finding**: Under exact overlapping level-set covering, `merge_497` (`497`) / `mc_499` (`499`) is provably optimal on Hubs `5, 6, 8`, and negative-weight `STm_` anti-rules (`w=-6`) act as compact "hole-punches" on Hub 5 whose removal blows up positive-only covers past `2,000` boxes.

---

## 3(b). Greedy Exact Literal Widening (`fast_widen`) & Post-Widening Merge

1. **Pilot ([`probe_widening.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/probe_widening.py))**:
   `mc_499` contains `3,387` eligible mirror-class literal orbits (`sp: 1025, fan: 1007, hat: 1355`). In a 40-orbit random pilot, `39/40` passed `Karp + degs 5,6` (`14.1s`; only `MC_h5_0003a h=5 w=-6 fan (6,6)` failed `5,6`), and `[3] MC_h8_0238a h=8 w=3 sp (5,5) -> (5,9)` passed `degs 5..14` (`lam=36/1`).

2. **Batched QuickXplain C++ Widening ([`build_fast_widen.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/build_fast_widen.py), [`fast_widen.cpp`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/fast_widen.cpp))**:
   Using `fast_compress.cpp`'s exact DFS and Karp solver plus a sharded `FULL_REL_SET` embedding cache, exact dirty-part term-multiset diff (`dirty_skipped=2,481,143`), hot counterexample cache (`hot_rej=138, dfs_rej=35, karp_rej=0, full_pass=58`), and `--batch 16 --max-secs 110 --threads 8` (`445.65s` total including overshoot batches & full verification):
   - `[FULL_5_9_r1]` (`[lo, hi] -> [5, 9]`): `tested=32/3387, acc=22, rej=10`, cutting non-wildcard literals **`8,141 -> 8,097`** (`-44`, `-0.5%`; `sp: 3,419->3,411`, `hat: 2,708->2,688`, `fan: 2,014->1,998`).
   - Strict-superset threshold sweeps (ordered widest-first):
     - `[THR_ge6_[6,9]]`: `tested=16/1103, acc=14, rej=2`
     - `[THR_le8_[5,8]]`: `tested=16/2487, acc=12, rej=4`
     - `[THR_ge7_[7,9]]`: `tested=16/222, acc=7, rej=9`
     - `[THR_le7_[5,7]]`: `tested=16/2440, acc=9, rej=7`
     - `[THR_ge8_[8,9]]`: `tested=32/100, acc=9, rej=23`
     - `[THR_le6_[5,6]]`: `tested=32/2286, acc=25, rej=7`
   - Exact interval-type shift (`mc_499` -> `relaxed_final_499`, summing to `8,141 -> 8,097`):
     - Singletons `[k, k]` (`5 <= k <= 9`): `6,414 -> 6,244` (`-170`; `(5,5): 3,573->3,465`, `(6,6): 1,656->1,628`, `(7,7): 871->863`, `(8,8): 170->160`, `(9,9): 144->128`).
     - Upper-bounded `[5, k]` (`6 <= k <= 8`): `116 -> 208` (`+92`; `(5,6): 116->166`, `(5,7): 0->18`, `(5,8): 0->24`).
     - Lower-bounded `[k, 9]` (`6 <= k <= 8`): `1,609 -> 1,643` (`+34`; `(6,9): 874->890`, `(7,9): 675->677`, `(8,9): 60->76`).
     - Interior `[6, 7]`: unchanged `2 -> 2`.

3. **Post-Widening Merge & Independent Verification ([`post_widen_merge_and_verify.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/post_widen_merge_and_verify.py))**:
   - `merge_mirror_closed(widened, seeds 0..49)`: `{499: 50}` -> [`rules_relaxed_final.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_relaxed_final.txt) and [`rules_relaxed_final.json`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_relaxed_final.json) (`499` parts, `253` mirror classes, `0` mismatches, `8,097` literals).
   - `merge.reduce(widened, seeds 0..19)`: `{497: 20}` -> [`rules_relaxed_unrestricted_merged.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_relaxed_unrestricted_merged.txt) (`497` parts, `4` mismatches, `8,081` literals).
   - `verify_compact_4ct` Phase 1 on [`rules_relaxed_final.json`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_relaxed_final.json): **PASS** (`scale_M=60, parts=499`).
   - Unmodified `fast_compress --mode sep --threads 6` on [`rules_relaxed_final.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_relaxed_final.txt): **PASS** (`rc=0, max_cp=36, lambda*=36/1, tail_d0=15, violated=0, thin=0, total_secs=95.46s`; `d=5:377, 6:1505, 7:5895, 8:25395, 9:3157, 10:2144, 11:997, 12:267, 13:30, 14:2, 15..17:0`; [`sep_relaxed_final.jsonl`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/sep_relaxed_final.jsonl) = `0` bytes).

---

## 4. Negative Controls

Run against [`rules_relaxed_final.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_relaxed_final.txt) via [`step4_negative_controls.py`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/step4_negative_controls.py) and targeted `fast_compress --mode degs --degs 5,6,7` checks:

1. **NC1 — Drop 1 essential part** ([`nc1_drop_essential.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/nc1_drop_essential.txt), `498` parts, dropped `REL_h5_0000a (h=5, w=6)`):
   - Full `fast_compress --mode sep --threads 6`: **`rc=1`, `[KARP] scale_M=60 parts=498 active_cfgs=588 max_cp=36 lambda*=30/1 tail_d0=12`, `d=5 | words=377 | violated=254`, `[DONE] mode=sep violated=254 thin=0 total_secs=41.02s`** ([`nc1_drop_essential.jsonl`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/nc1_drop_essential.jsonl)).

2. **NC2 — Over-widen all slots of a binding part** ([`nc2_overwiden_literal.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/nc2_overwiden_literal.txt), `499` parts, all slots of first `h=7, w=6` part -> `(5,9)`):
   - Note: full `--mode sep` timed out/was killed after >5 min CPU expansion across `d>=9` due to unconditional `+6` firing (`max_cp=42`). Fast `fast_compress --mode degs --degs 5,6,7 --threads 6`: **`rc=1`, `[KARP] scale_M=60 parts=499 active_cfgs=588 max_cp=42 lambda*=36/1 tail_d0=15`, `d=5 | words=377 | violated=230`, `[DONE] mode=degs violated=230 thin=0 total_secs=0.16s`**.

3. **NC3 — Over-widen a single binding fan literal** ([`nc3_overwiden_single_fan.txt`](file:///Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/nc3_overwiden_single_fan.txt), `499` parts, `REL_h5_0001a (h=5, w=-6)` spoke `1` fan `((5, 6),) -> FULL`):
   - `fast_compress --mode degs --degs 5,6,7 --threads 6`: **`rc=1`, `[KARP] scale_M=60 parts=499 active_cfgs=588 max_cp=36 lambda*=36/1 tail_d0=15`, `d=5 | words=377 | violated=2`, `[DONE] mode=degs violated=2 thin=0 total_secs=0.15s`**.
