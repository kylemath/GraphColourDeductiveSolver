# Avenue 4 Report: Hodge Decomposition, Chiral Face-Curl Discharging ($\star d\beta$), and Zero-Open-Slot ($\mathcal{T}_{\text{closed}}$) Compaction

**Directory:** `/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/curl/`  
**Owner:** `@chiral-curl` (Avenue 4)

---

## 1. Executive Summary

We investigated **Avenue 4** across three linked mathematical and computational fronts:
1. **Discrete Hodge Decomposition & Pure Chiral Face-Curl ($\star d\beta$)**:
   - On any planar triangulation $G = (V, E, F)$, discrete 1-forms (skew-symmetric directed edge flows $\omega(u \to v) = -\omega(v \to u)$) decompose orthogonally as
     $$\Omega^1(G) = d\Omega^0(G) \oplus \star d\Omega^2(G) \oplus \mathcal{H}^1(G), \qquad \mathcal{H}^1(S^2) = 0.$$
   - Because any co-exact face-curl $\omega_{\text{curl}} = \star d\beta$ circulates charge counter-clockwise around a 1-ring face $f = (u, v, w)_{\text{CCW}}$ ($\omega_{\text{curl}}(u \to v) = \beta(f) - \beta(f')$), all three vertices of $f$ lie inside each other's 1-ring with **zero `open=true` outer-ring slots**.
   - **Co-Exact Nullity Theorem ($\delta(\star d\beta) \equiv 0$)**: If $\beta(f)$ depends only on the oriented 1-ring triangle/diamond degrees $(d(u), d(v), d(w))_{\text{CCW}}$ (and shared diamond vertices), every face $f$ incident to $u$ injects $+\beta(f)$ along edge $(w \to u)$ (`plus_term`, `alive=1, open=false, conds=[]`) and extracts $-\beta(f)$ along edge $(u \to v)$ (`minus_term`, `sure=1, open=false, conds=[]`), giving **exact cancellation $\Delta ub(u) = 0$ identically at every vertex and on every leaf**.
   - Verified across all **33,172** dihedral-canonical link words ($d \in \{5,6,7,8\}$) in `hodge_curl_theory_results.json`: a 3-edge closed CCW `(5,6,7)` face-curl fires **2,878** incoming `plus_terms` and **2,878** outgoing `minus_terms` with **0 `open=true` instances**, **0 2-ring conditions**, and **0 words with $\Delta ub \ne 0$**.
   - Conversely, if a face-curl edge rule is conditioned on hub-asymmetric 2-ring hats/fans, then on any leaf where the condition is uncertain (`alive=1, sure=0`), the incoming edge adds $+|w|$ while the outgoing edge subtracts $0$, yielding $\Delta ub = |w|(\mathbf{1}_{\text{alive}} - \mathbf{1}_{\text{sure}}) \ge 0$ (never decreasing $ub$).

2. **$\mathbb{Z}_2$ Reynolds Mirror-Averaging Theorem on `world_567_7_std.pkl` (W16 5/6/7 World)**:
   - Because $S^2$ embeddings and `W16` reducibility (`RotOcc` checking $\sigma \in \{+1, -1\}$) are invariant under reflection $r$, the admissible 2-ball world $\mathcal{W}$ is mirror-invariant ($N \in \mathcal{W} \iff \bar{N} \in \mathcal{W}$).
   - Decomposing any rule vector into mirror-even (achiral) and mirror-odd (chiral triangle/diamond curl) components $\omega = \omega_{\text{even}} + \omega_{\text{odd}}$ ($r^*\omega_{\text{odd}} = -\omega_{\text{odd}}$) yields
     $$\max_{N \in \mathcal{W}} c(N; \omega_{\text{even}}) = \max_{N \in \mathcal{W}} \frac{c(N; \omega) + c(\bar{N}; \omega)}{2} \le \max_{N \in \mathcal{W}} c(N; \omega).$$
   - Confirmed by exact LP solves on `world_567_7_std.pkl` (`114,091` canonical labels; `224,197` mirror-complete UB rows + `3,964` conservation rows in `w16_chiral_curl_lp_results.json`):
     - **1-Ring Diamond LP (`1A` Achiral vs `1B` Chiral Curl)**: $t^*_{\text{achiral}} = 3/7 = 0.4285714286$ (`29` vars) vs $t^*_{\text{chiral}} = 3/7 = 0.4285714284$ (`44` vars) $\implies \Delta t^* = 0$.
     - **Closed-Overlap Kite LP (`2A` Achiral vs `2B` Chiral Kite + Face-Curl, with exact `6->6` shared-edge matching)**: $t^*_{\text{achiral}} = 1/7 = 0.1428571429$ (`861` vars) vs $t^*_{\text{chiral}} = 1/7 = 0.1428571429$ (`1,640` vars) $\implies \Delta t^* = 0$.
     - **Half-World Negative Control (`1C`)**: Omitting reflected rows $\bar{N}$ allows chiral curl rules to exploit the arbitrary canonical representative orientation in `world_567_7_std.pkl` (`97.7%` of `R7` labels are chiral), spuriously dropping $t^*$ from $3/7$ (`0.428571`) to $1/3$ (`0.333333`).

3. **Breakthrough Positive Result — Projecting onto the 22-Position Zero-Open-Slot Overlap Template $\mathcal{T}_{\text{closed}}$**:
   - Why did triangle/diamond curl rules have zero `open=true` slots? Because every vertex they inspect lies inside the **shared 2-ball intersection** $B_2(u) \cap B_2(v)$!
   - By exact analysis of `fit_part` in `fast_compress.cpp` and `verify_compact_4ct.py` (where fan slots per spoke are capped at $\text{deg} - 5 \le 3$, giving `41` maximum template positions for hub degree $n \le 8$), **22 positions** lie inside $B_2(u) \cap B_2(v)$ with **`open == false`** at both sender (`h = 0`) and receiver (`h = 1 + i`):
     - Hub degree $d(u)$ (`1` position),
     - All $n$ spoke degrees `j = 0..n-1.sp` (`up to 8` positions),
     - The 4 central/diamond hats `j = 1, 2, 3, 4.hat` (`4` positions),
     - The 3 triangle-spoke fan groups `j = 1, 2, 3.fans` (`up to 3 * 3 = 9` positions).
   - The remaining **19 outer positions** (`4` outer hats `j = 0, 5..n-1.hat` and `up to 5 * 3 = 15` outer fans `j = 0, 4..n-1.fans`) lie in the receiver's 3-ring (`v == -2`) and trigger `open = true` (`kind == 2`) at the receiver.
   - **Crucial Asymmetry of `w > 0` Rules in `fast_compress`**: At the receiver (`h = 1 + i`), any condition on the 19 outer positions sets `open = true` and **is discarded from `plus_terms` (`conds`)**, so those 19 positions act as wildcards `[5,9]` at every receiver anyway! At the sender (`h = 0`), they only restrict `minus_terms`. Worse, when two `SP_` boxes in `synth_rules_588.txt` split on an outer `open=true` coordinate (`6` mirror pairs = `12` parts in `synth_rules_588.txt`, and `392` parts in Track 2's `rules_fwd_498_b1_78.txt`), **both boxes fire simultaneously at the receiver (`+12` instead of `+6`)** while firing at most once at the sender (`-6`)!
   - Projecting `synth_rules_588.txt` (`604` parts) onto $\mathcal{T}_{\text{closed}}$ (widening the 19 outer positions to `[5,9]`), merging mirror-closed adjacent boxes (`rules_closed_mc_431.txt`), and running Benders MILP compaction (`rules_closed_benders_415.txt`) achieves:
     - **604 $\to$ 592 $\to$ 431 $\to$ 415 rule parts** (`-31.3%` parts vs `orig_604`; **84 fewer parts than Track 1's best `rules_mirror_closed_499.txt`**),
     - **211 mirror classes** (`66 drule + 40 ST + 309 SP_`, `7` self-mirror, `0` mirror mismatches),
     - **9,908 $\to$ 7,318 $\to$ 5,233 $\to$ 5,007 non-wildcard literals** (**-49.5% fewer literals** than `orig_604` and **-38.5% fewer literals** than `rules_mirror_closed_499.txt`),
     - **9,214 $\to$ 0 `open=true` rule instances** on `d=7` (`0` across all `d=5..8`),
     - **Full `fast_compress --mode sep` certification (`d=5..17`, `39,669` canonical words)**: **`rc=0, violated=0, thin=0, max_cp=36, lambda*=36/1, tail_d0=15`** (`87.35s`).
   - On Track 2's constructive Round-2 rules (`rules_fwd_498_b1_78.txt`, `1,107` parts), projecting the `996` `F498B1` parts onto $\mathcal{T}_{\text{closed}}$ and mirror-merging (`rules_fwd_498_closed_mc.txt`, `487` parts = `71 drule + 40 ST + 376 F498`, `246` mirror classes, `5` self-mirror, `0` open slots across all `376` `F498` parts) **eliminates 100% of `+18..+48` open-slot receiver blowups** (`max ub` drops `48 -> 12`), cuts violated `d=7` leaves **19.9x (`81,868 -> 4,108`, -95.0%)**, and cuts violated `d=7` words **2.84x (`258 -> 91`)**.

---

## 2. Exact Characterization of the Zero-Open-Slot Overlap Template $\mathcal{T}_{\text{closed}}$

In `fast_compress.cpp` (`fit_part`, lines 281–348) and `verify_compact_4ct.py` (`fit_part`, lines 269–317), when a rule is evaluated at the receiver (`h = 1 + i`, so hub `x = i` in `W = Window2Ball(d)` sends charge along spoke `j = 2` to center `0`):
- Spoke `j = 2` of `x` is the center vertex `0` (`sp_v[2] = 0`).
- Because `W` is the 2-ball around `0`, the neighbors of `x = i` in `W` are:
  - `j = 1`: shared 1-ring neighbor $w_{i+1} \in R_1(0)$ (`sp_v[1] = succ(i, 0)`),
  - `j = 2`: center $0$ (`sp_v[2] = 0`),
  - `j = 3`: shared 1-ring neighbor $w_{i-1} \in R_1(0)$ (`sp_v[3] = prev(i, 0)`),
  - `j = 0, 4..n-1`: outer 2-ring neighbors of `0` (`sp_v[j]` is a hat or fan of `i` in $R_2(0)$).
- Consequently:
  1. **Spoke degrees (`j.sp`)**: For all `j = 0..n-1`, `sp_v[j] >= 0` lies in $\{0\} \cup R_1(0) \cup R_2(0) = B_2(0) \implies$ **`open = false` for all `j = 0..n-1.sp`** (`up to 8` positions).
  2. **Hats (`j.hat = succ(x, sp_v[j])`)**: `j.hat` is in $B_2(0)$ iff either `sp_v[j] == 0` (`j = 2`), `j.hat == 0` (`j = 3`), or `{sp_v[j], j.hat}` touches $R_1(0)$ (`j = 1`, where `sp_v[1] = w_{i+1}`, and `j = 4`, where `j.hat = w_{i-1}`). For `j = 0` and `j = 5..n-1`, both `sp_v[j]` and `j.hat` lie in $R_2(0)$, so the common neighbor opposite `x` lies in $R_3(0)$ (`v = -2`) $\implies$ **`open = false` iff `j in {1, 2, 3, 4}`** (`4` closed hats vs `up to 4` outer hats).
  3. **Fans (`j.fans`, capped at $\text{deg} - 5 \le 3$ per spoke)**: The fan vertices of spoke `sp_v[j]` outside `x` lie in $B_2(0)$ iff `sp_v[j]` is in $\{0\} \cup R_1(0)$, which holds iff **`j in {1, 2, 3}`** (`up to 3 * 3 = 9` closed fan positions vs `up to 5 * 3 = 15` outer fan positions for `j = 0, 4..n-1`).

| Template Tier | Template Coordinates Included | Max Positions ($n \le 8$, $\le 3$ fans/spoke) | `open` at Sender (`h=0`) | `open` at Receiver (`h=1+i`) | Closed under `mirror_part`? |
|---|---|---:|---|---|---|
| **1-Ring Triangle** | `hub`, `j=1,2,3.sp` | 4 | `false` | `false` | Yes (`j=1 <-> j=3`) |
| **1-Ring + Diamond** | `hub`, `j=0..n-1.sp`, `j=1,2,3,4.hat` | 13 | `false` | `false` | Yes (`j.hat -> (5-j)%n`) |
| **Full Closed Overlap $\mathcal{T}_{\text{closed}}$** | Above + `j=1,2,3.fans` (`3*3=9`) | **22** | **`false`** | **`false`** | **Yes (`j.fans -> (4-j)%n`)** |
| **Outer 3-Ring ($\mathcal{T}_{\text{open}}$)** | `j=0,5..n-1.hat` (`4`), `j=0,4..n-1.fans` (`5*3=15`) | 19 | `false` | **`true` (`kind=2`)** | Yes |

---

## 3. Exact Compaction & `fast_compress --mode sep` Results at 588 Configs

All rule sets below are evaluated on `active_588.txt` (`588` active configurations = `633` RSST minus all `45` sym-465 configurations) using `/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress --mode sep` across all degrees $d = 5..17$ (`39,669` dihedral-canonical words) and independently checked by `verify_compact_4ct.py` Phase 1 (`verify_phase1_and_karp_py`). Exact counts are recorded in `closed_overlap_summary.json` (`test_closed_overlap_projection.py`).

| Rule Set | File | Parts | Mirror Classes | Self-Mirror | Non-Wildcard Literals (`sp / hat / fan`) | Parts w/ Outer `open` Slots | `d=7` `open=true` Instances | `fast_compress --mode sep` (`d=5..17`) |
|---|---|---:|---:|---:|---:|---:|---:|---|
| **`orig_604` (Baseline)** | `synth_rules_588.txt` | 604 | 306 | 8 | **9,908** (`4,162 / 3,316 / 2,430`) | 513 | 9,214 | `PASS` (`violated=0, thin=0, lambda*=36/1, tail_d0=15`) |
| **Track 1 Best (`open=true`)** | `rules_mirror_closed_499.txt` | 499 | 253 | 7 | **8,141** (`3,419 / 2,708 / 2,014`) | 413 | 8,624 | `PASS` (`violated=0, thin=0, lambda*=36/1, tail_d0=15`) |
| **Closed Projected (`592`)** | `rules_closed_dedup_592.txt` | 592 | 300 | 8 | **7,318** (`4,078 / 1,856 / 1,384`) | **0** | **0** | `PASS` (`violated=0, thin=0, lambda*=36/1, tail_d0=15`) |
| **Closed Mirror-Merged (`431`)** | `rules_closed_mc_431.txt` | **431** | **219** | 7 | **5,233** (`2,909 / 1,336 / 988`) | **0** | **0** | `PASS` (`violated=0, thin=0, lambda*=36/1, tail_d0=15, 129.37s`) |
| **Closed + Benders MILP (`415`)** | `rules_closed_benders_415.txt` | **415** | **211** | 7 | **5,007** (`2,793 / 1,280 / 934`) | **0** | **0** | `PASS` (`violated=0, thin=0, lambda*=36/1, tail_d0=15, 87.35s`) |

### Key Structural Highlights of `rules_closed_benders_415.txt`:
- **Zero `open=true` slots**: Every single rule part (`66 drule + 40 ST + 309 SP_ = 415` parts, tagged as `375 SP_h* + 40 ST_h*` after `parts_dict_to_list` export) lies strictly inside the 22-position closed overlap template $\mathcal{T}_{\text{closed}}$.
- **Tier decomposition (`tier_and_1ring_analysis.json`)**:
  - **24 parts** (`24 drule`) are **pure 1-ring** (`sp` only, zero hats, zero fans).
  - **98 parts** (`34 drule + 14 ST + 50 SP_`, **23.6% of the proof**) are **pure closed-diamond rules** (`sp` + central diamond hats `j in {1,2,3,4}.hat`, **zero fans**!). In `orig_604`, `0` `SP_` and `0` `ST_` parts were diamond-only because all `493` `SP_` parts and `20` `STp_` parts carried superfluous outer 3-ring `open=true` literals.
  - **293 parts** (`8 drule + 26 ST + 259 SP_`) are **closed 2-ball kite rules** (`sp` + central diamond hats + triangle-spoke fans `j in {1,2,3}.fans`).
- **6 Double-Counted Mirror Pairs Eliminated on Projection**: In `synth_rules_588.txt`, 6 mirror pairs (`12` `SP_` parts: `SP_2681/11311`, `SP_12053/12301`, `SP_41061/42028`, `SP_41816/42240`, `SP_52762/53312`, `SP_66437/66609`) had identical restrictions on all 22 closed-overlap positions and were partitioned only on an outer `open=true` coordinate (`j=0.hat` or `j=5.fans`). At every receiver (`h = 1+i`), both halves had `open = true` and fired simultaneously (`+12` instead of `+6`), whereas at the sender (`h = 0`) they partitioned the space (`-6`). Projecting to $\mathcal{T}_{\text{closed}}$ merges each split pair into a single exact box (`604 -> 592` before adjacent-box merging), cutting `d=7` receiver `plus_terms` from `82,671` to `72,463` (`-10,208` receiver term instances!).

---

## 4. Breaking Open-Slot Blowup on Constructive Round-2 `fwd_498` Rules

In Track 2 (`swarm_atlas/track2_DualLP`), the constructive Round-2 forward rule set `rules_fwd_498_b1_78.txt` (`1,107` parts = `71 drule + 40 ST + 996 F498B1`) suffered severe `open=true` receiver blowup on `d=7` (`258` violated words, `81,868` violated leaves, and leaf `ub` reaching **`+48`** because up to 8 disjoint outer-ring boxes fired simultaneously at a single `d=7` receiver!).

We projected the 996 `F498B1` parts of `rules_fwd_498_b1_78.txt` onto the 22-position Zero-Open-Slot template $\mathcal{T}_{\text{closed}}$ while keeping the `71 drule + 40 ST` base unchanged:
- **Exact Deduplication (`rules_fwd_498_closed_dedup.txt`)**: `996` `F498B1` parts collapse immediately to **`604`** distinct closed-overlap parts (`715` total parts; `392` duplicate `F498B1` boxes differed ONLY on `open=true` outer coordinates!).
- **Mirror-Closed Adjacent-Box Merging (`rules_fwd_498_closed_mc.txt`)**: Collapses the `604` `F498B1` parts further to **`376` `F498` parts** (`487` total parts = `71 drule + 40 ST + 376 F498`, `246` mirror classes, `5` self-mirror, `6,355` literals = `3,323 sp / 1,636 hat / 1,396 fan`, with **`0` outer `open=true` slots across all `376` `F498` parts** and `20` on the unprojected `STp_` base parts (`2,970` `d=7` `open_plus` instances)).

| Constructive `fwd_498` Variant | File | Total Parts | `F498` Parts | `F498` `open=true` Parts (Total `open` Parts) | `d=7` Violated Words | `d=7` Violated Leaves | Max Leaf `ub` | Leaf `ub` Distribution (`d=7`) |
|---|---|---:|---:|---:|---:|---:|---:|---|
| **`fwd_498_b1_78` (Unmerged `open=true`)** | `rules_fwd_498_b1_78.txt` | 1,107 | 996 | 996 (1,016) | 258 | **81,868** | **+48** | `{6: 35660, 12: 29110, 18: 11264, 24: 4585, 30: 993, 36: 215, 42: 39, 48: 2}` |
| **Track 2 `114_tight` Hull (`open=true`)** | `rules_fwd_498_114_tight.txt` | 225 | 114 | 114 (134) | 186 | **26,318** | **+24** | `{6: 21436, 12: 4326, 18: 534, 24: 22}` |
| **Avenue 4 Closed-Overlap (`open=false` on `F498`)** | `rules_fwd_498_closed_mc.txt` | **487** | **376** | **0 (20 `STp_`)** | **91** | **4,108** | **+12** | **`{6: 3744, 12: 364}` (0 leaves with `ub >= 18`!)** |

Projecting the `F498` parts to $\mathcal{T}_{\text{closed}}$ **eliminates 100% of `ub >= 18` open-slot blowups**, reduces violated `d=7` leaves by **19.9x (`-95.0%`)**, and cuts violated `d=7` words from `258` to **`91`** (more than **2x fewer words** and **6.4x fewer leaves** than Track 2's `114_tight` bounding-box hull).

---

## 5. W16 5/6/7 World (`world_567_7_std.pkl`) Chiral Curl LP Results

In `/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/curl/test_567_chiral_curl_lp.py` (`w16_chiral_curl_lp_results.json`), we tested adding chiral 1-ring triangle/diamond curl rules and chiral 2-ball closed-overlap kite rules (including exact shared-edge matching for `6->6` edges in `C6`: `k_in = ("66", side_pair((y, gy7, b7(hy)), (x, gx7, b7(hx))))`, `k_out = ("66", side_pair((x, b7(hx), gx7), (y, b7(hy), gy7)))`) on `world_567_7_std.pkl` (`114,091` canonical 2-ball labels: `110,087` `R7`, `2,020` `S5`, `1,984` `C6`):

| Model | Description | LP Variables | UB Rows (`R7` + `S5`) | Eq Rows (`C6`) | Optimal $t^*$ | Exact Fraction | Solve Time |
|---|---|---:|---:|---:|---:|---|---:|
| **Model 1A** | Achiral 1-Ring Diamond LP ($T(d_u, d_v, \{d_{w_L}, d_{w_R}\})$) | 29 | 112,107 | 1,984 | `0.4285714286` | **$3/7$** | `1.25s` |
| **Model 1B** | Chiral 1-Ring Triangle/Diamond Curl LP ($T(d_u, d_v, d_{w_L}, d_{w_R})$ on $N \cup \bar{N}$) | 44 | 224,197 | 3,964 | `0.4285714284` | **$3/7$ ($\Delta t^* = 0$)** | `2.39s` |
| **Model 1C (NC)** | **Negative Control**: Chiral 1-Ring Curl on half-world (omitting $\bar{N}$) | 44 | 112,107 | 1,984 | `0.3333333333` | **$1/3$ (spurious!)** | `1.23s` |
| **Model 2A** | Achiral Closed-Overlap Kite LP ($T$ sym under $(w_L, \hat{u}_L, \hat{v}_L) \leftrightarrow (w_R, \hat{u}_R, \hat{v}_R)$) | 861 | 112,107 | 1,984 | `0.1428571429` | **$1/7$** | `109.95s` |
| **Model 2B** | Chiral Closed-Overlap Kite + Face-Curl LP (full chiral $T$ on $N \cup \bar{N}$) | 1,640 | 224,197 | 3,964 | `0.1428571429` | **$1/7$ ($\Delta t^* = 0$)** | `652.15s` |

---

## 6. Behavioral Negative Controls (`run_negative_controls.py` & `test_567_chiral_curl_lp.py`)

All negative controls (and dynamic `open_slot_audit` counts) are computed from the rule files in `/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/curl/run_negative_controls.py` and saved in `negative_controls_results.json`:
1. **NC1 (`nc1_drop_closed_unit.txt`) — Drop 1 Essential Mirror Unit from `rules_closed_benders_415.txt`**:
   - Dropping 1 mirror pair (`SP_h7_0123a` / `SP_h7_0123b`, `415 -> 413` parts) preserves Phase-1 weighted mirror closure (`True`), but `fast_compress --mode sep --degs 7` **FAILS** with **`rc=1, violated=8`**, confirming `rules_closed_benders_415.txt` is non-redundant and the verifier has real teeth.
2. **NC2 (`nc2_unpaired_chiral_curl.txt`) — Unpaired Chiral 1-Ring Triangle Rule (`(5,6,7)_CCW`)**:
   - Adding a single chiral 1-ring rule (`5 -> 7` with `j=3.sp == 6` and weight `+3`, without its CW mirror `j=1.sp == 6`) to `rules_closed_benders_415.txt` (`416` parts) is **immediately rejected** by `verify_compact_4ct.py` Phase 1 (`AssertionError: Weighted mirror involution failed on part CHIRAL_1RING_567_CCW`).
3. **NC3 (`nc3_1ring_diamond_only_on_rsst71.txt`) — Pure 1-Ring Triangle/Diamond Rules Added to `RSST71` Without 2-Ring Rules**:
   - Adding mirror-closed 1-ring triangle/diamond rules (`DIAMOND_1RING_CCW` + `DIAMOND_1RING_CW`, `73` parts total) on top of `RSST71` without 2-ring `SP_`/`ST_` rules passes Phase 1 mirror closure (`True`), but **FAILS** `fast_compress --mode sep --degs 7` with **`rc=1, violated=7,209`** (worse than `RSST71`'s `2,477` violated leaves because coarse 1-ring rules inject charge into unforced `d=7` windows), confirming that 1-ring rules alone cannot close the 588-config gap.
4. **NC4 (`nc4_corrupt_closed_weight.txt`) — Perturb Weight (`+6 -> +3`) of 1 Mirror Pair in `rules_closed_benders_415.txt`**:
   - Halving the weight of `SP_h7_0123a` / `SP_h7_0123b` (`+6 -> +3`) in `rules_closed_benders_415.txt` (`415` parts) preserves Phase 1 mirror closure (`True`), but **FAILS** `fast_compress --mode sep --degs 7` with **`rc=1, violated=8`**.
5. **NC5 (`Model 1C` in `w16_chiral_curl_lp_results.json`) — Half-World Chiral LP**:
   - Running chiral 1-ring curl rules on `world_567_7_std.pkl` without enforcing mirror-image inequalities $\bar{N}$ yields a spurious improvement $t^* = 1/3 < 3/7$, which vanishes ($t^* = 3/7$) as soon as $\bar{N}$ is included (`Model 1B`).

---

## 7. Artifact Inventory in `/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/curl/`

- `rules_closed_mc_431.txt` / `rules_closed_mc_431.json`: Certified **431-part** (`219` mirror classes, `5,233` literals, `0` `open=true` slots) mirror-closed Zero-Open-Slot rule set (`fast_compress --mode sep` `rc=0, violated=0, thin=0`).
- `rules_closed_benders_415.txt` / `rules_closed_benders_415.json`: Certified **415-part** (`211` mirror classes, `5,007` literals, `0` `open=true` slots) Benders-pruned Zero-Open-Slot rule set (`fast_compress --mode sep` `rc=0, violated=0, thin=0`).
- `rules_closed_dedup_592.txt` / `rules_closed_dedup_592.json`: Unmerged **592-part** projection (`300` mirror classes, `8` self-mirror, `7,318` literals, `0` `open=true` slots) of `synth_rules_588.txt` onto $\mathcal{T}_{\text{closed}}$.
- `rules_fwd_498_closed_dedup.txt` (`715` parts) & `rules_fwd_498_closed_mc.txt` (`487` parts = `71 drule + 40 ST + 376 F498`): Zero-Open-Slot projection and mirror-closed merge of Track 2's `rules_fwd_498_b1_78.txt`, cutting `d=7` violated leaves from `81,868` to `4,108` (`-95.0%`) and `max ub` from `+48` to `+12`.
- `nc1_drop_closed_unit.txt`, `nc2_unpaired_chiral_curl.txt`, `nc3_1ring_diamond_only_on_rsst71.txt`, `nc4_corrupt_closed_weight.txt`: Negative control rule files + `negative_controls_results.json`.
- Scripts & JSON data:
  - `test_closed_overlap_projection.py` (`closed_overlap_summary.json`)
  - `benders_closed_and_curl.py` (`benders_closed_results.json`)
  - `test_hodge_curl_theory_and_w16.py` (`hodge_curl_theory_results.json`)
  - `test_567_chiral_curl_lp.py` (`w16_chiral_curl_lp_results.json`)
  - `test_1ring_curl_augmentation.py` (`tier_and_1ring_analysis.json`)
  - `run_negative_controls.py` (`negative_controls_results.json`)
