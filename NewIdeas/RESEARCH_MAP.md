# Research Map — Focused Working Set (`main`)

> **For Agents & Contributors (`10 Dec 2026`):** Read this file, [`STATUS.md`](../STATUS.md), and [`barriers_and_dead_ends/BARRIERS_CATALOG.md`](barriers_and_dead_ends/BARRIERS_CATALOG.md) **first**. Do **not** read `archive/` unless you need a specific historical witness — `archive/` contains superseded round logs and intermediate search scripts.

## Repository Layout

- **`FourColor/` & `SimpleGraph/`** — Locked, kernel-audited Lean 4 Four-Colour Theorem (`633` RSST configs, `175`-module core cone) **plus** the promoted [`FourColor/EulerHomology.lean`](../FourColor/EulerHomology.lean) and [`FourColor/ZeroKempe/`](../FourColor/ZeroKempe/) suite (`7` modules, `11,836` LOC, `95` audited theorem footprints in [`referee_kit/run_kernel_audit.sh`](../referee_kit/run_kernel_audit.sh), `EXIT 0`).
- **`NewIdeas/active_spine/`** — Active & completed frontier directories (`0` broken `.lean` files anywhere):
  - **`route2_sub586_extremal/`** — **Strictly `584`-config Pure-RSST Lean 4 kernel proof (`sub584_bundle/lean584/Main584.lean`, `49` below RSST)** + **bundled `N = 583` champion (`50` below RSST)** + **strictly `585`-config kernel proof (`lean585/Main585.lean`)** + **`288`-sphere `I6C` packing lower bounds (`N* ≥ 11`)**.
  - **`route1_586_kernel/`** — **Strictly `586`-config Lean 4 kernel proof (`Main586.lean`, `47` below RSST)**, shared read-only kernel base for `lean585/` and `lean584/`.
  - **`route3_steinberger_r14/`** — **Zero-float exact-integer (`ℤ`) proof of `{5, 6, 7}` `r ≤ 14` Pure-D unavoidability** (`verify_steinberger_567_r14_exact_int.py`, `EXIT 0`), plus **`all_degree_r14/`** (`1,821`-config MILP compression, `464`-tile `B₂` `edge10` exact-`ℚ/ℤ` Farkas barrier, `d ≥ 10` exact-`ℤ` reservoirs, and seam-closure diagnostics).
  - **`front1_pured_zeroloop/`** — **All-degree (`d = 5..∞`) contraction-free (`0`-C) `r ≤ 14` Pure-D closure at `99.916%` (`45,189 / 45,227` words)**.
  - **`route4_zero_kempe_obstruction/`** — Standalone verifier [`verify_route4.py`](active_spine/route4_zero_kempe_obstruction/verify_route4.py) targeting canonical [`FourColor/ZeroKempe/`](../FourColor/ZeroKempe/) (`51` headline theorems), [`ROUTE4_ZERO_KEMPE_REPORT.md`](active_spine/route4_zero_kempe_obstruction/ROUTE4_ZERO_KEMPE_REPORT.md), and **`higher_fulleroid_probe/`** (Universal IPR Fullerene 2-Ball `24/24` theorem & `[15; 5^{15}]` hub-crown phase transition).
  - **`definition_hunt/`** — **Non-discharging / representation-theoretic Four-Color laboratory (Papers 4 & 5, `28` zero-import pure-kernel Lean 4 theorems):** Zhuang unitary Tait moduli classification & quantum-colorable snark $S_{70}$ ([`ZhuangDodecahedronDisproof.lean`](active_spine/definition_hunt/ZhuangDodecahedronDisproof.lean), [`QuantumSnarkS70.lean`](active_spine/definition_hunt/QuantumSnarkS70.lean), `verify_paper4_lean_axioms.py`, `18` theorems `EXIT 0`), plus Bar-Natan $\mathfrak{sl}(N)$ $[0,1/4]$-Bernstein excess, `Tube4` $24 \times 24$ BKW limit, and $\mathfrak{so}(N)$ vs. $\mathfrak{sp}(2n)$ Brauer separation ([`BarNatanSlNBernstein.lean`](active_spine/definition_hunt/BarNatanSlNBernstein.lean), `verify_paper5_lean_axioms.py`, `10` theorems `EXIT 0`, [`SUMMARY_OF_RESULTS.md`](active_spine/definition_hunt/SUMMARY_OF_RESULTS.md)).
  - **`manuscripts/`** — LaTeX sources, figure generators, and compiled PDFs for all five companion manuscripts: Paper 1 (`paper1_584_lean4/`), Paper 2 (`paper2_g132_zero_kempe_wall/`), Paper 3 (`paper3_steinberger_r14/`), Paper 4 (`paper4_tait_moduli_and_quantum_snark/`), and Paper 5 (`paper5_barnatan_sln_bernstein/`).
  - **`i6c_spheres_threejs/`** — Offline Three.js interactive studio for the certified `I6C` triangulation bank.
  - **`front2_symbolic_families/` & `unified_spine/`** — Kernel-compiling symbolic family & equivalence modules (`Goal2SymbolicFamilies.lean`, `SimpleEquivalencesPlus.lean`).
  - **`front3_kappa5_moonshot/`** — **Retired**; holds `verify_law3cl1_v19_counterexample.py` (`V = 19` strict `I6C` falsification).
- **`NewIdeas/barriers_and_dead_ends/`** — **Proven dead ends, falsified conjectures, and conditional mathematical walls.**

---

## Detailed Route Summaries (`active_spine/`)

### 1. Route 2 + Route 1 — Sub-`586` Kernel Proofs (`584` in Lean, `583` Champion, & `288`-Sphere Lower Bounds)
- **`N = 584 ⊂ 633` Pure-RSST Lean 4 Kernel Proof (`active_spine/route2_sub586_extremal/sub584_bundle/lean584/`):**
  - Drops both `cid = 299` and `cid = 315` (`226 D + 358 C = 584`, `49` below RSST, `0` custom configs) using `293` rules (`+6` pure `7 ↔ 7` `Closed-B2` pairs, zero-recompile reuse on `d ≠ 7`).
  - Entrypoints: [`Main584.lean`](active_spine/route2_sub586_extremal/sub584_bundle/lean584/Main584.lean), [`run_584_kernel_audit.py`](active_spine/route2_sub586_extremal/sub584_bundle/lean584/run_584_kernel_audit.py) (`6/6` zero-trust gates `EXIT 0`), [`LEAN584_KERNEL_REPORT.md`](active_spine/route2_sub586_extremal/sub584_bundle/lean584/LEAN584_KERNEL_REPORT.md).
- **`N = 583` Bundled Champion & `288`-Sphere `I6C` Lower Bounds (`active_spine/route2_sub586_extremal/sub584_bundle/`):**
  - Bundles `dc_super_270_r14_m9` (`[167, 295] → 1`) + `cid = 315` drop (`582 RSST + 1 Custom C = 583`, `R = 319`, `SCALE = 20`): [`verify_sub584_record.py`](active_spine/route2_sub586_extremal/sub584_bundle/verify_sub584_record.py) (`5/5` gates `EXIT 0`), [`PureKernelCReducer.lean`](active_spine/route2_sub586_extremal/sub584_bundle/PureKernelCReducer.lean), [`verify_i6c_lower_bound_v2.py`](active_spine/route2_sub586_extremal/sub584_bundle/verify_i6c_lower_bound_v2.py) (`N* ≥ 11` across `288` spheres), [`SUB584_BUNDLE_REPORT.md`](active_spine/route2_sub586_extremal/sub584_bundle/SUB584_BUNDLE_REPORT.md).
- **`N = 585` & `N = 586` Kernel Bases:**
  - [`lean585/Main585.lean`](active_spine/route2_sub586_extremal/lean585/Main585.lean) (`6/6` gates `EXIT 0`) and [`route1_586_kernel/Main586.lean`](active_spine/route1_586_kernel/Main586.lean) (`6/6` gates `EXIT 0`).

### 2. Route 3 — Exact-Integer (`ℤ`) `{5, 6, 7}` `r ≤ 14` Pure-D & All-Degree Push (`active_spine/route3_steinberger_r14/`)
- **`{5, 6, 7}` Unavoidability Theorem `[checked]`:** [`verify_steinberger_567_r14_exact_int.py`](active_spine/route3_steinberger_r14/verify_steinberger_567_r14_exact_int.py) (`EXIT 0` in `10.13s`, `0` floats, `max_q = -3,037,546 < 0` at `SCALE = 10^9`), [`STEINBERGER_R14_GLUING_REPORT.md`](active_spine/route3_steinberger_r14/STEINBERGER_R14_GLUING_REPORT.md).
- **All-Degree Compression, Dual Barrier, & Seam Analysis (`all_degree_r14/`):**
  - Core deliverables at top level (`1,821`-config MILP bank, `464`-tile `b2_edge10_farkas_certificate.json`, `verify_steinberger_all_deg_r14_exact_int.py` `EXIT 0`, [`STEINBERGER_ALL_DEG_R14_REPORT.md`](active_spine/route3_steinberger_r14/all_degree_r14/STEINBERGER_ALL_DEG_R14_REPORT.md)); exploratory solver scripts archived neatly under `all_degree_r14/experiments/`.

### 3. Front 1 — All-Degree Contraction-Free (`0`-C) `r ≤ 14` Closure (`active_spine/front1_pured_zeroloop/`)
- `11,648` `dred_exact64`-verified `r ≤ 14` Pure-D configs + `385` `B₂` schemas (`762` rules), closing `45,189 / 45,227` (`99.916%`) canonical words (`PureDZeroLoopSpine.lean`, [`R14_PURED_CLOSURE_REPORT.md`](active_spine/front1_pured_zeroloop/r14_full_closure/R14_PURED_CLOSURE_REPORT.md)).

### 4. Route 4 — Promoted Zero-Kempe Wall (`FourColor/ZeroKempe/`) & IPR Fullerene Probe (`active_spine/route4_zero_kempe_obstruction/`)
- **Canonical Lean 4 Modules (Promoted):** All `7` modules (`11,836` LOC, `51` headline theorems) now live canonically in [`FourColor/ZeroKempe/`](../FourColor/ZeroKempe/) and are verified by both [`referee_kit/run_kernel_audit.sh`](../referee_kit/run_kernel_audit.sh) and [`verify_route4.py`](active_spine/route4_zero_kempe_obstruction/verify_route4.py).
- **IPR Fullerene 2-Ball (`24/24`) & Hub-Crown Phase Transitions (`higher_fulleroid_probe/`):** [`verify_ipr_and_crown_phase_transitions.py`](active_spine/route4_zero_kempe_obstruction/higher_fulleroid_probe/verify_ipr_and_crown_phase_transitions.py) (`EXIT 0`), C++ engine `fast_zk_cone_probe.cpp`.

### 5. Definition Hunt Lab — Papers 4 & 5 (`active_spine/definition_hunt/`)
- **Paper 4 (`verify_paper4_lean_axioms.py`, `18` pure-kernel Lean 4 theorems, `EXIT 0`):** [`ZhuangDodecahedronDisproof.lean`](active_spine/definition_hunt/ZhuangDodecahedronDisproof.lean) (complete chiral classification $\mathcal{M}_{\mathbb{C}}(\mathrm{Dodecahedron}) \cong \mathrm{Fl}(\mathbb{C}^3)^{\sqcup 10} \sqcup \mathrm{PU}(3) \sqcup \mathrm{PU}(3)$) and [`QuantumSnarkS70.lean`](active_spine/definition_hunt/QuantumSnarkS70.lean) (cyclically 5-connected girth-5 quantum-colorable snark $S_{70}$ certified by integer interval Newton--Kantorovich contraction).
- **Paper 5 (`verify_paper5_lean_axioms.py`, `10` pure-kernel Lean 4 theorems, `1,463` LOC, `EXIT 0`):** [`BarNatanSlNBernstein.lean`](active_spine/definition_hunt/BarNatanSlNBernstein.lean) (C++ GMP hex-bitpacked $\mathfrak{sl}(N)$ Bernstein identities, `V = 18` flow separation, `Tube4` $24 \times 24$ transfer matrix, Bézout--Sturm all-$m$ positivity, BKW transverse crossing at $t = 1/4$, Gaussian-integer Rouché Möbius-disk barrier, and from-scratch in-kernel Brauer DP synthesis of $\widehat{W}_{\mathfrak{so}(N)}(J_{84}^*)$), paired with adversarial excess (`breaker_p5_delta_excess_hunt.py`, `15,419` evals) and symplectic (`breaker_p5_sp2n_hunt.py`, `2,973` planar evals + $105 \times 105$ `Tube4` Brauer transfer matrix) suites summarized in [`SUMMARY_OF_RESULTS.md`](active_spine/definition_hunt/SUMMARY_OF_RESULTS.md).

### 6. Front 2, Unified Spine, Manuscripts, 3D Studio, & Retired Front 3
- [`Goal2SymbolicFamilies.lean`](active_spine/front2_symbolic_families/Goal2SymbolicFamilies.lean), [`SimpleEquivalencesPlus.lean`](active_spine/unified_spine/SimpleEquivalencesPlus.lean), [`manuscripts/`](active_spine/manuscripts/), [`i6c_spheres_threejs/`](active_spine/i6c_spheres_threejs/), and retired [`front3_kappa5_moonshot/`](active_spine/front3_kappa5_moonshot/).
