# Route 2 Phase 2 Report (`sub584_bundle/`): Certified `N = 583` Bundled Champion, Pure-RSST `N = 584 ⊂ 633`, and `288`-Sphere `I6C` Packing Lower Bounds (`N* ≥ 11`)

**Directory:** `/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/`
**Status:** **ALL DELIVERABLES COMPLETED & ZERO-GAP REFEREE CERTIFIED (`EXIT 0`)** `[checked]`

---

## 1. Executive Summary & Certified Record Progression `[checked]`

Building strictly inside `sub584_bundle/` (leaving `lean585/`, parent `route2_sub586_extremal/` files, sibling `active_spine/` tracks, and all baseline directories `100%` untouched), we pushed Route 2's extremal unavoidability and constructive `I6C` packing lower-bound program to three new verified milestones:

1. **New Absolute Record `N = 583` (`225 D + 358 C = 582 RSST + 1 Custom C`, `50` below RSST's `633`) `[checked]`:**
   - Bundles the `2-for-1` C-reducible super-swap `dc_super_270_r14_m9` (`pid = 5700`, replacing RSST `[167, 295]`) with a surgical `1-for-0` elimination of RSST D-configuration **`cid = 315` (`1328.1032`, `r = 14, m = 11`)** using **`R = 319`** mirror-closed rules (`281` base + `3` `S2B` pairs + `16` `7 ↔ 7` `Closed-B2` pairs) at clean integer **`SCALE = 20`**, preserving **`max_cp = 12`**, **`λ* = 12/1`**, and **`tail_d0 = 15`**.
   - Passed **all `5 / 5` zero-gap standalone referee gates** in [`verify_sub584_record.py`](verify_sub584_record.py) (`EXIT 0` in `1029.24s`: exact 2-cone reducibility + `checkCRot`, mirror closure + Gauss-Bonnet, exact `Fraction` Karp tail for all `d ≥ 15`, zero-shared Pure-Python Lazy Benders B&B across all `39,629` canonical words on `d = 5..16`, and freshly compiled `-O3` C++ cross-check).

2. **Bonus Pure-RSST Record `N = 584 ⊂ 585 ⊂ 586 ⊂ 633` (`226 D + 358 C`, `49` below RSST's `633`, `0` Custom Configs!) `[checked]`:**
   - Eliminates `cid = 315` (`1328.1032`) directly from `active_585_rsst_only.txt` (`dropped = [299, 315]`) using **only `6` skew-symmetric `7 ↔ 7` `Closed-B2` pairs (`+12` rules: `R = 293`, `SCALE = 20`, `max_cp = 12`, `tail_d0 = 15`)** while keeping rules `1..281` bit-for-bit identical to `rules281_s20.txt`.
   - **Immediate Single-Degree Lean 4 Kernel Portability:** Because all `12` added parts have `n_u = 7, n_v = 7` and `0` non-RSST configurations are introduced, **`d ∈ {5, 6, 8, 9, 10, 11, 12, 13, 14}`, `KarpPure281`, and `584 / 585` reducibility certs in `lean585/Main585.lean` remain 100% unchanged** — only `SignedH9Deg07` (`d = 7`) changes!
   - Passed **all `5 / 5` standalone gates** in [`verify_pure_rsst_584.py`](verify_pure_rsst_584.py) (`EXIT 0` in `351.41s`).

3. **Expanded `288`-Sphere `I6C` Packing Lower-Bound Suite (`N* ≥ 11` on `RSST633`, `POOL5430`, and `POOL5704`) `[checked]`:**
   - Expanded the certified `I6C` triangulation library **`6.5×` (`44 → 288` pairwise-nonisomorphic spheres, including `244` Birkhoff `[5, 5]`-free spheres)** spanning **every vertex degree class `d = 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15`** via multi-belt antiprism barrels, snub/cluster-3 Kleetopes, `5-5`-independent Leapfrog/Midpoint isolation operators, and laser-guided Tabu Benders Steinitz (`edge-flip + vertex-split`) evaders ([`verify_i6c_lower_bound_v2.py`](verify_i6c_lower_bound_v2.py), `EXIT 0` in `400.88s`), lifting exact `0.0`-gap MIP lower bounds to:
     $$N^*_{\text{RSST633}}(\mathcal{I}_{6C}) \ge 11, \qquad N^*_{\text{POOL5430}}(\mathcal{I}_{6C}) \ge 11, \qquad N^*_{\text{POOL5704}}(\mathcal{I}_{6C}) \ge 11, \qquad N^*_{\text{universal}}(r \le 14, D \cup C_{|X|\le 4}) \ge 2.$$

### Complete Route 2 Milestone Progression Table `[checked]`

| Milestone / Pool | Active `N` | `D` / `C` Split | Subset of RSST `633`? | Rules `R` | `SCALE` | `max_cp` (`λ*`) | `tail_d0` | `d = 5..16` Failed Words | Standalone Verification |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **RSST (1997) Baseline** | `633` | `249 D + 384 C` | `633 = 633` | `32` (pos) | — | — | — | `0` | `FourColor/Main.lean` (`EXIT 0`) |
| **Route 1 Signed-H9 Kernel** | `586` | `227 D + 359 C` | **Yes (`586 ⊂ 633`)** | `281` | `20` | `12` (`12/1`) | `15` | `0 / 39,629` | `route1_586_kernel/Main586.lean` (`EXIT 0`) |
| **Route 2 Pure-RSST Kernel** | `585` | `227 D + 358 C` | **Yes (`585 ⊂ 633`)** | `281` | `20` | `12` (`12/1`) | `15` | `0 / 39,629` | `lean585/Main585.lean` (`6/6` Kernel Audit `EXIT 0`) |
| **Route 2 Pure-RSST Surgical** | **`584`** | **`226 D + 358 C`** | **Yes (`584 ⊂ 633`)** | **`293`** | **`20`** | **`12` (`12/1`)** | **`15`** | **`0 / 39,629`** | **`verify_pure_rsst_584.py` (`5/5` Gates `EXIT 0`) `[checked]`** |
| **Route 2 `2-for-1` Super-Swap** | `584` | `226 D + 358 C` | `583 RSST + 1 Custom C` | `295` | `20` | `12` (`12/1`) | `15` | `0 / 39,629` | `../verify_sub586.py` (`5/5` Gates `EXIT 0`) |
| **Route 2 Bundled Champion** | **`583`** | **`225 D + 358 C`** | `582 RSST + 1 Custom C` | **`319`** | **`20`** | **`12` (`12/1`)** | **`15`** | **`0 / 39,629`** | **`verify_sub584_record.py` (`5/5` Gates `EXIT 0`) `[checked]`** |

---

## 2. Part 1 Details: Bundled Super-Swap & Surgical Cascade (`584 → 583`) and Collar-Coupling Floor `[checked]`

### 2.1 Anatomy of the `N = 583` Champion & Pure-RSST `N = 584` `[checked]`
- **Dropped Specialist (`cid = 315`, RSST `1328.1032`):**
  - `2`-cone `D`-reducible configuration, `r = 14, m = 11` (`1` uniquely-forced canonical word on `d = 7`, `4` forced boxes in `active_586`, `10` positive boxes on `C584` / `active_585`).
  - Unlike `[d; 5^k]` Kleetope reducers (`cid = 627`, which hits an unbreakable Euler sphere obstruction), `cid = 315` is **not** uniquely required on any `I6C` spherical triangulation (`verified directly across all 288 certified I6C spheres`: `100%` of spheres hit by `315` also embed another configuration in `584` and `583`).
- **Exact Discharging Closure (`SCALE = 20` Preserved):**
  - Starting from `C584` (`verified_active_C584_dc270_d7_2for1.txt`, `R = 295`), [`bundle_cascade_hunter.py`](bundle_cascade_hunter.py) synthesized `12` additional skew-symmetric `7 ↔ 7` `Closed-B2` mirror pairs (`+24` parts → `R = 319` in [`champion_rules.txt`](champion_rules.txt) / [`verified_rules_C583_s01_drop1_315.txt`](verified_rules_C583_s01_drop1_315.txt)), all dividing cleanly by `gcd = 21` (`420 / 21 = 20`) to preserve **`SCALE = 20`, `max_cp = 12`, `λ* = 12/1`, and `tail_d0 = 15`**.
  - Starting from `active_585_rsst_only.txt` (`R = 281`), [`sniper_finisher.py`](sniper_finisher.py) synthesized just **`6` skew-symmetric `7 ↔ 7` `Closed-B2` mirror pairs (`+12` parts → `R = 293`** in [`bonus_pureRSST_rules_C584_pureRSST_drop315.txt`](bonus_pureRSST_rules_C584_pureRSST_drop315.txt)), yielding a `100%` pure-RSST `N = 584 ⊂ 633` certificate ([`bonus_pureRSST_active_C584_pureRSST_drop315.txt`](bonus_pureRSST_active_C584_pureRSST_drop315.txt)).

### 2.2 Standalone 5-Gate Referee Breakdown on `N = 583` (`verify_sub584_record.py`, `EXIT 0`) `[checked]`

| Gate | Independent Check + Negative Control | `N = 583` Result ([`verify_sub584_summary.json`](verify_sub584_summary.json)) | Time |
| :--- | :--- | :--- | :---: |
| **Gate 1** | Exact 2-cone `check_pure_d_cert` / `check_pure_c_cert` (`1 ≤ |X| ≤ 4`) + `rot_full_ok` / `check_c_rot` + `[5,5]` neg control | **PASS** (`225 D + 358 C`; `582 RSST + 1 Super`, all `r ≤ 14`) | `93.25s` |
| **Gate 2** | Exact mirror pairing $w(\text{rev}(R)) = w(R)$ + asymmetric perturbation neg control + Gauss-Bonnet ($+240$) on `6` `I6C` spheres | **PASS** (`R = 319`, `SCALE = 20`) | `0.09s` |
| **Gate 3** | Independent `3,125`-state 5-gram MaxSAT + exact `fractions.Fraction` Karp cycle bound (`d ≥ tail_d0`) | **PASS** (`max_cp = 12`, `λ* = 12/1`, **ALL `d ≥ 15` `≤ 0`**) | `2.98s` |
| **Gate 4** | Zero-C++-shared Pure-Python Lazy Intra-Word Benders B&B across **all `39,629` canonical words (`d = 5..16`)** + Birkhoff drop neg control | **PASS** (`0 / 39,629` failed words across `d = 5..16`) | `836.08s` |
| **Gate 5** | Freshly compiled (`clang++ -O3 -std=c++17`) zero-cache C++ referee (`sub584_bundle/referee_cpp_sub584`) | **PASS** (`0` violated boxes, `0` violated words, `tail_d0 = 15`) | `96.63s` |

### 2.3 Algorithmic Discoveries & Exact Collar-Coupling Floor Analysis Beyond `N = 583` `[checked]`
1. **Two Algorithmic Pitfalls Resolved During Kelley Cutting-Plane Discharging:**
   - *Unmentioned-Variable Shattering (`default_to_9 = True` → $2^{13} = 8,192$ explosion):* Setting unmentioned `R2` variables (`vc ∉ pd.vars`) to `(9, 9)` in candidate rule extraction introduced up to `13` binary `{5..8}` vs `{9}` splits per `d = 9` word, shattering `85` boxes into `8,192` boxes. Enforcing `default_to_9 = False` (`FULL = (5, 9)` on unmentioned `R2` vertices) reduced `HOT(3w)` closure on `s02_u5439` to `1` iteration.
   - *Birkhoff `[5, 5]` Phantom Over-Constraining (`pt_lo = 5`):* Sampling lower-corner witness points `pt_lo = 5` on `rec["vars"]` simultaneously assigns adjacent unmentioned `R2` vertices to degree `5`, landing inside configurations already reducible via Birkhoff's diamond `[5, 5]` (`cid = 0`) where `charge(pt) ≤ 0` is impossible. Evaluating exclusively at `pt_hi` (`cls[-1]`, default `9`), where every `cnt_ge9 = 0` configuration is provably absent (`kS(pt_hi) = kS(box) = ∅`), eliminated false LP infeasibility.
2. **Why `r ≤ 14` + `Closed-B2` (`vc < 300`) Hits a Sharp Collar-Coupling Floor at `N = 583`:**
   - Across `297` scouted `2-for-1` / `3-for-1` swaps ([`scouted_swaps.json`](scouted_swaps.json)), `132` exact C++-probed swaps ([`true_ranked_swaps.json`](true_ranked_swaps.json)), `26`-iteration stabilized proximal runs ([`sniper_finisher.py`](sniper_finisher.py)), and Wave-2 mining over `724` untested `≤ 2`-miss `r ≤ 14` islands (`160` tested via exact 2-cone `(D ∪ C_{|X|≤4})` + `checkCRot` in [`wave2_mine_and_swap.py`](wave2_mine_and_swap.py), certifying `1` new `D`-super `w2_dc_0_r13_m9` on `[399, 478]`), the closest contenders reach sharp positive floors under `Closed-B2`:
     - `drop1_512` (`1-for-0`): reaches **`8` boxes (`3` words)** across all of `D5-8`,
     - `u5590` (`[363, 388] → dc_super_160_r13_m9`): reaches **`16` boxes (`2` words)** across all of `D5-8`,
     - `dc113` (`[398, 489] → dc_super_113_r12_m8`): reaches **`110` boxes (`12` words)** across all of `D5-8`,
     - `u5561` (`[397, 400] → dc_super_131_r13_m9`): reaches **`171` boxes (`7` words)** across all of `D5-8`.
   - On dense `{5, 6, 7}` `d = 8` collars (`e.g. 55666676`), every degree-`7` neighbor already sits near zero net slack from adjacent pentagons, so draining residual boxes via 2-ball `Closed-B2` (`vc < 300`) triggers multi-hop `{5, 6, 7}` cascades — matching Route 3's finding that `{5, 6, 7}` collar redistribution beyond `B2` requires wider `crown15 + diamond12 + BF` potentials (or `r = 15, 16` super-configurations).

---

## 3. Part 2 Details: `288`-Sphere Constructive & Adversarial `I6C` Packing Lower Bounds `[checked]`

In [`verify_i6c_lower_bound_v2.py`](verify_i6c_lower_bound_v2.py) (`EXIT 0` in `400.88s`; full face-list bank in [`i6c_sphere_bank_v2.json`](i6c_sphere_bank_v2.json), summary in [`i6c_lower_bound_v2_results.json`](i6c_lower_bound_v2_results.json)), every sphere is verified from first principles (`V - E + F = 2`, oriented manifold link cycles, exact Dinic/Menger vertex connectivity `κ(G) ≥ 5`, and exhaustive 3-, 4-, and 5-cycle `Internally6` checks) and deduplicated by canonical isomorphism-invariant rotation-degree fingerprint:

| Sphere Family / Source | Certified Count | Key Structural & Degree Coverage Properties |
| :--- | :---: | :--- |
| **Multi-Degree Algebraic Bank** (`B_5..B_15`, `Barrel(m, 3..5)`, `Snub`, `Cluster-3`, `Leapfrog L(H)`, `Midpoint M(H)`, `L²(H)`, `L(M(H))`, `V19`, Route-3 `.tri`) | `128` | Covers **all `11` degree classes `d = 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15`**; `L(H)` and `M(H)` isolate degree-`5` vertices (`5-5`-free) |
| **Laser-Guided Tabu Benders `AdvRSST` Evaders** (`edge-flip + vertex-split` targeting active hitting-set embeddings) | `80` | Iteratively broke `LB = 8 → 9 → 10 → 11` minimum hitting sets of `RSST633` |
| **Laser-Guided Tabu Benders `AdvPOOL` Evaders** (targeting `POOL5704` minimum hitting sets) | `35` | Iteratively broke `LB = 10 → 11` minimum hitting sets of `unified_pool_r14_dc.txt` (`5,704` configs) |
| **Intermediate Low-Hit Diverse `I6C` Spheres** (`≤ 2` offending embeddings harvested along Tabu trajectories) | `45` | Enriches Birkhoff-free `{5, 6, 7, 8, 9, 10}` diversity |
| **Total Pairwise-Nonisomorphic Certified `I6C` Spheres** | **`288`** (`244` `[5,5]`-free) | `100%` (`288 / 288`) hit by `RSST633`, `active_585`, Pure-RSST `584`, and Champion `583` `[checked]` |

### Exact `0.0`-Gap MIP Packing Lower Bounds (`scipy.optimize.milp` / HiGHS) `[checked]`
- **$N^*_{\text{RSST633}}(\mathcal{I}_{6C}) \ge 11$** `[checked]` (`up from 9`; witness: `[0, 1, 3, 6, 18, 20, 23, 25, 72, 323, 621]`),
- **$N^*_{\text{POOL5430}}(\mathcal{I}_{6C}) \ge 11$** `[checked]` (`up from 8`),
- **$N^*_{\text{POOL5704}}(\mathcal{I}_{6C}) \ge 11$** `[checked]` (witness: `[3, 39, 892, 1083, 1084, 1089, 1098, 1122, 1844, 4031, 4283]`),
- **$N^*_{\text{universal}}(r \le 14,\, D \cup C_{|X|\le 4}) \ge 2$** `[checked]` (across `5` zero-cap `V ≤ 18` symmetric spheres, `7` distinct canonical `r ≤ 14` reducible patches).
  *(Note why degree-pair disjointness alone cannot split `{5, 5}`-free spheres into two edge-disjoint universal classes without hub size constraints: in any `[5, 5]`-free `I6C` triangulation, sending $+1/5$ from each degree-`5` vertex to its `5` neighbors gives $\text{chg}'(5) = 0$, while around any vertex of degree $d \ge 7$ the independent-set bound $|N(u) \cap V_5| \le \lfloor d/2 \rfloor$ gives $\text{chg}'(d) \le (6 - d) + \frac{\lfloor d/2 \rfloor}{5} \le -\frac{2}{5} < 0$ — proving by Euler $+12$ that **every** `[5, 5]`-free `I6C` sphere necessarily contains at least one `{5, 6}` edge!)*

---

## 4. Standalone Zero-Trust Reproduction Commands (`EXIT 0`)

```bash
# 1. Full 5-gate zero-gap standalone referee on Bundled Champion N = 583 (~17m on 4 nice workers, EXIT 0)
nice -n 5 python3 NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/verify_sub584_record.py --threads 4

# 2. Full 5-gate standalone verifier on 100% Pure-RSST N = 584 ⊂ 633 (~5.8m on 4 nice workers, EXIT 0)
nice -n 5 python3 NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/verify_pure_rsst_584.py

# 3. 288-sphere I6C first-principles verifier + exact 0.0-gap MIP lower bounds N* >= 11 (~6.7m on 4 nice workers, EXIT 0)
nice -n 5 python3 NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/verify_i6c_lower_bound_v2.py
```
