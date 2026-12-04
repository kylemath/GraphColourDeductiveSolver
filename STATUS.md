# Current Research Status & Remaining Challenges (`STATUS.md`)

> **Snapshot Date:** `4 Dec 2026` (Post-Tier-1 Integration & Repo Consolidation). Meso-scale snapshot of what is **Done (Verified in Lean 4 Kernel or Exact `ℤ` Arithmetic)**, what is **Live & Actively Worked**, and what is **Retired / Falsified**. For detailed file paths and scripts, see [`NewIdeas/RESEARCH_MAP.md`](NewIdeas/RESEARCH_MAP.md). Before proposing a new approach, read [`NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md`](NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md).

---

## 1. Verified Headlines (`0 sorry`, `0 native_decide`, `0` Custom Axioms / Exact `ℤ`)

### A. Main Proof Spine (`FourColor/` + `SimpleGraph/`): Locked `633` 4CT + Promoted `ZeroKempe` & `FaceWalk` Suite — DONE `[checked]`
- **Core `633`-Config 4CT (`175` active cone modules, `65,924` LOC, strict 1-module vertex cut at `ClassicalPlanarInterface.lean`):** untouched and freshly verified.
- **Tier-1 Promoted Zero-Kempe & Pinched-Ring Suite (`FourColor/EulerHomology.lean` + `FourColor/ZeroKempe/`, `7` modules, `11,836` LOC):**
  - [`G132DiskImpossibility.lean`](FourColor/ZeroKempe/G132DiskImpossibility.lean): interface-free arbitrary-disk degree-14 Zero-Kempe wall on the verified `Internally6` spherical triangulation `G132Map` (`15^12 5^120`) over `ℤ`, `ℚ`, `ℝ` (`zero_kempe_deg14_unavoidability_wall`).
  - [`Pure5PhaseTransition.lean`](FourColor/ZeroKempe/Pure5PhaseTransition.lean): explicit static Zero-Kempe Farkas certificates `s8_reducible_zero_kempe` (`S_8 = [5^8]`) and `h7_reducible_zero_kempe` (`H_7 = [6; 5^6]`).
  - [`G132PinchedRing.lean`](FourColor/ZeroKempe/G132PinchedRing.lean) (`[]` axioms) & [`G132FaceWalkImpossibility.lean`](FourColor/ZeroKempe/G132FaceWalkImpossibility.lean): pinched/folded `FaceWalk` Planar Span Theorem, `ConfigOccW.colorable_of_zero_kempe_farkas`, and `tileTree_faceWalk_subpatch_no_zero_kempe_farkas`.
- **Full Audit:** [`referee_kit/run_kernel_audit.sh`](referee_kit/run_kernel_audit.sh) passes `EXIT 0`: `6 / 6` strict `Challenge.lean <-> Main.lean` `Lean.Expr.equal + levelParams` match, **`95` audited theorem footprints** (`0 sorryAx`, `0 native_decide`, `0` custom axioms), and `verify_standalone.py --cone-only` passes across all `175 + 30` modules.

### B. Route 2 (HEADLINE KERNEL RECORD): Strictly **`584`**-Config Pure-RSST Lean 4 Proof (`Main584.lean`), Bundled **`583`** Champion, & `288`-Sphere Lower Bounds (`N* ≥ 11`) — DONE `[checked]`
- **Unconditional Pure-Kernel Lean 4 Proof at `N = 584 ⊂ 633` (`226 D + 358 C`, `49` below RSST's `633`, `0` custom configs):**
  - [`Main584.lean`](NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean584/Main584.lean) & [`UnconditionalFourColor584.lean`](NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean584/UnconditionalFourColor584.lean) drop both `cid = 299` and `cid = 315` using `293` rules (`150` schemas, adding only `6` pure `7 ↔ 7` `Closed-B2` pairs so `9 / 10` degree proofs reuse zero-recompile), passing all `6 / 6` zero-trust gates in [`run_584_kernel_audit.py`](NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean584/run_584_kernel_audit.py) (`EXIT 0`: `254` local modules, `88,853` LOC, strict `Challenge.lean` `Expr.equal + levelParams` match, `49` audited footprints, `0` forbidden constructs). Companion strictly-`585` (`lean585/Main585.lean`) and `586` (`route1_586_kernel/Main586.lean`) kernel proofs remain intact.
- **Beyond-RSST Bundled Record `N = 583` (`225 D + 358 C = 582 RSST + 1 Custom C`, `50` below RSST):**
  - Bundles `dc_super_270_r14_m9` (`[167, 295] → 1`) with surgical `cid = 315` elimination (`R = 319`, `SCALE = 20`, `max_cp = 12`, `tail_d0 = 15`), passing all `5 / 5` independent Python + C++ referee gates in [`verify_sub584_record.py`](NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/verify_sub584_record.py) (`EXIT 0`).
- **`288`-Sphere Constructive `I6C` Packing Lower Bounds:**
  - Certified by [`verify_i6c_lower_bound_v2.py`](NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/verify_i6c_lower_bound_v2.py) (`EXIT 0`): $N^*_{\text{RSST633}} \ge 11$, $N^*_{\text{POOL5430}} \ge 11$, $N^*_{\text{POOL5704}} \ge 11$, universal $N^*(r \le 14, D \cup C_{|X|\le 4}) \ge 2$.

### C. Route 3 (PURE-MATH BREAKTHROUGH): Exact-`ℤ` `{5, 6, 7}` `r ≤ 14` Pure-D Unavoidability (`1,821` Compressed Bank) & All-Degree Barrier/Reservoirs — DONE `[checked]`
- **Affirmatively settles the `Δ ≤ 7` (`{5, 6, 7}`) core of Steinberger's (2010) `r ≤ 14` D-only problem** (ruling out spheres AND flat tori, `T_∞`, and `T_{5,7}`):
  - Zero-float exact-`ℤ` verifier [`verify_steinberger_567_r14_exact_int.py`](NewIdeas/active_spine/route3_steinberger_r14/verify_steinberger_567_r14_exact_int.py) (`EXIT 0` in `10.13s`, `SCALE = 10^9`, `max_q = -3,037,546 < 0`).
  - Exact MILP compression shrinks the `{5, 6, 7}` Pure-D bank `2,893 → 1,821` configs (`-37.05%`, `0` leaks across all `396,654` 2-balls, `1,001` fewer than Steinberger 2010's `2,822` at `r ≤ 16`).
  - Exact-`ℚ/ℤ` `464`-tile $B_2$ `edge10` Farkas dual barrier (`t* ≥ +0.0293387566 > 0`) + exact-`ℤ` high-degree reservoirs (`d ≥ 10` closed with `0` tight words), verified in [`verify_steinberger_all_deg_r14_exact_int.py`](NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/verify_steinberger_all_deg_r14_exact_int.py) (`EXIT 0`).

### D. Route 4 Extensions (`higher_fulleroid_probe/`): Universal IPR Fullerene 2-Ball Theorem (`24/24`) & Sharp `[15; 5^{15}]` Hub-Crown Flip — DONE `[checked]`
- [`verify_ipr_and_crown_phase_transitions.py`](NewIdeas/active_spine/route4_zero_kempe_obstruction/higher_fulleroid_probe/verify_ipr_and_crown_phase_transitions.py) (`EXIT 0`): proves `G28`/`G54`/`G132` Platonic `T_6`-hierarchy, static Zero-Kempe collapse of `[d; 5^d]` (`d = 6..15`, including `G132`'s `[15; 5^{15}]` hub 1-ball at `codim = 0`), and `24 / 24` $D_5$-distinct IPR fullerene 2-balls (`r = 10..15`, verified mod 3 primes + bit-exact C++/Python cross-check).

---

## 2. Active Research Routes & Remaining Open Challenges (`NewIdeas/active_spine/`)

| Track / Route | Folder | Verified Status (`4 Dec 2026`) | Next Step / Narrow Remaining Gap |
| :--- | :--- | :--- | :--- |
| **Route 3 + Front 1: Full All-Degree (`d = 5..∞`) Contraction-Free (`0`-C) `r ≤ 14` 4CT** | [`route3_steinberger_r14/all_degree_r14/`](NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/) & [`front1_pured_zeroloop/`](NewIdeas/active_spine/front1_pured_zeroloop/) | • Deep `{5, 6, 7}` (`1,821` configs) and `d ≥ 10` reservoirs exact-`ℤ` closed; pure `B₂` closes `99.916%` (`45,189 / 45,227` words) with `464`-tile exact-`ℚ/ℤ` `B₂` dual barrier proved.<br>• Direct splice of unmodified Phase 11 against Front 1 is blocked by `4` quantified seam obstructions (`STEINBERGER_ALL_DEG_R14_REPORT.md`). | **2-Step Seam Closure:** (i) bounded `om == 0` residual Phase 11 re-solve (`|δ| ≤ 0.005`), and (ii) `d = 8, 9` negative-slack `Φ_all` re-solve at `S₂ = 720,720`. |
| **Route 2: Sub-`584` Extremal Unavoidability & `FourColor/` Promotion** | [`route2_sub586_extremal/`](NewIdeas/active_spine/route2_sub586_extremal/) | • **`N = 584 ⊂ 633` in Lean 4 (`lean584/Main584.lean`, `6/6` gates `EXIT 0`)**; **`N = 583` bundled champion (`5/5` gates `EXIT 0`)**; `288`-sphere `I6C` lower bounds (`N* ≥ 11`); `PureKernelCReducer.lean` compiles. | Optionally promote `N = 584` (or `583` via `PureKernelCReducer`) into `FourColor/` as a parallel verified spine. |
| **Route 4: Zero-Kempe Wall & IPR Fullerene Phase Transitions** | [`FourColor/ZeroKempe/`](FourColor/ZeroKempe/) & [`route4_zero_kempe_obstruction/`](NewIdeas/active_spine/route4_zero_kempe_obstruction/) | • **Promoted to `FourColor/ZeroKempe/` (`7` modules, `51` theorems, `run_kernel_audit.sh` `EXIT 0`)**.<br>• Universal IPR Fullerene 2-Ball (`24/24`) & `[15; 5^{15}]` verified in exact mod-$p$ arithmetic. | Optional: intrinsic `G132Deg14ConfigOccW → TileTreeFaceWalkAnnulus` extractor; symmetry-compressed Lean certificates for `[15; 5^{15}]` / IPR. |
| **Manuscripts & Interactive Studio** | [`manuscripts/`](NewIdeas/active_spine/manuscripts/) & [`i6c_spheres_threejs/`](NewIdeas/active_spine/i6c_spheres_threejs/) | • Publication drafts for Paper 1 (`N = 584/585` Lean 4) & Paper 2 (`G132` Zero-Kempe Wall) + Three.js `I6C` sphere viewer. | Sync Paper 2 macros with promoted `FourColor/ZeroKempe/` + `FaceWalk` / IPR results before submission. |
| **Front 2 & Unified Spine** | [`front2_symbolic_families/`](NewIdeas/active_spine/front2_symbolic_families/) & [`unified_spine/`](NewIdeas/active_spine/unified_spine/) | • **COMPLETE `[checked]`:** `Goal2SymbolicFamilies.lean` & `SimpleEquivalencesPlus.lean` compile (`0` warnings, `0 sorry`, `0 native_decide`). | Stable. |
| **Front 3: Primal $\kappa = 5$ `Law 3C-L1`** — **RETIRED** | [`front3_kappa5_moonshot/`](NewIdeas/active_spine/front3_kappa5_moonshot/) | • **FALSIFIED `[checked]`** at `V = 19` strict `I6C` (`verify_law3cl1_v19_counterexample.py`, `0.08s`). | **Retired — do not pursue.** |

---

## 3. Fast Active Verification Commands
```bash
# Main proof + promoted FourColor/ZeroKempe full zero-trust kernel audit (95 footprints, EXIT 0)
zsh referee_kit/run_kernel_audit.sh

# Master active-spine frontier verification suite (584/585/586 Lean, Route 3, Route 4, IPR, Front 3)
zsh NewIdeas/active_spine/verify_all_frontiers.sh

# Individual standalone verifiers
python3 NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean584/run_584_kernel_audit.py
python3 NewIdeas/active_spine/route3_steinberger_r14/verify_steinberger_567_r14_exact_int.py
python3 NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/verify_steinberger_all_deg_r14_exact_int.py
python3 NewIdeas/active_spine/route4_zero_kempe_obstruction/verify_route4.py
python3 NewIdeas/active_spine/route4_zero_kempe_obstruction/higher_fulleroid_probe/verify_ipr_and_crown_phase_transitions.py
```
