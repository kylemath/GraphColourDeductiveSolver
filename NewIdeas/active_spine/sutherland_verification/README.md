# Sutherland-Style Multi-Kernel Lean 4 Verification Suite & Declaration Explorer

Modeled directly on Andrew Sutherland's MIT multi-kernel Lean verification edition (`alpoge-anon-claude`), this suite packages **27 theorems** (`6` pure-`Mathlib` statements + `21` standalone zero-import statements) into self-contained `statements/`, `challenges/`, and zero-mathematics `bridges/`, and verifies their `lean4export` NDJSON streams across **6 independent Lean 4 kernels + `lake comparator --paranoid`** (`24 / 27` theorems, `231` total checks passed).

## Interactive HTML Dashboard & Proof Explorer

- **Main Verification Table:** [`index.html`](index.html)
- **Interactive Declaration DAG Explorer:** [`explorer/explore.html`](explorer/explore.html) (index: [`explorer/index.html`](explorer/index.html))
- **Machine, SHA-256 & Per-Kernel Logs:** [`logs/`](logs/) and [`results.json`](results.json)

## Quick Reproduction Commands

```bash
# 1. Regenerate and lint all 27 statement / challenge / bridge packages
python3 NewIdeas/active_spine/sutherland_verification/generate_suite.py

# 2. Run all multi-kernel export & comparator checks (resumable via --tier or --only)
python3 NewIdeas/active_spine/sutherland_verification/run_sutherland_checks.py --tier zero_import
python3 NewIdeas/active_spine/sutherland_verification/run_sutherland_checks.py --tier mathlib

# 3. Extract Lean 4 Environment declaration DAGs and rebuild index.html + explorer bundles
python3 NewIdeas/active_spine/sutherland_verification/extract_explorer_data.py
python3 NewIdeas/active_spine/sutherland_verification/build_site.py
```

## Theorem Summary (`24 / 27` Verified)

| Statement | Project | Tier | Lines | Source Theorem | Axioms | Multi-Kernel Status |
| :--- | :--- | :--- | ---: | :--- | :--- | :--- |
| `FourColor633` | `01-four-color-pure-mathlib` | `mathlib` | 31 | `four_color_planar` | `propext, Classical.choice, Quot.sound` | RUNNING (6/9 checks pass so far) |
| `FourColor584` | `01-four-color-pure-mathlib` | `mathlib` | 26 | `four_color_planar_584` | `propext, Classical.choice, Quot.sound` | RUNNING (5/9 checks pass so far) |
| `FourColor583` | `01-four-color-pure-mathlib` | `mathlib` | 26 | `four_color_planar_583` | `propext, Classical.choice, Quot.sound` | RUNNING (4/9 checks pass so far) |
| `G132ZeroKempeWall` | `01-four-color-pure-mathlib` | `mathlib` | 85 | `FourColor.ZeroKempe.G132DiskImpossibility.zero_kempe_deg14_unavoidability_wall` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 10 min 4 s) |
| `Pure5ZeroKempePhaseTransition` | `01-four-color-pure-mathlib` | `mathlib` | 53 | `FourColor.ZeroKempe.Pure5PhaseTransition.s8_reducible_zero_kempe` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 5 min 41 s) |
| `SteinbergerContractionFreeR14Spine` | `01-four-color-pure-mathlib` | `mathlib` | 72 | `SteinbergerAllDeg.steinberger_hbi_spherical_contradiction` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 37.15 s) |
| `ParetoHubSenderLocalization` | `02-pareto-ear-and-twocone-compression` | `zero_import` | 43 | `Course2HumanProofClosure.pareto_hub_sender_drop_localization` | `propext, Quot.sound` | PASS (9 checks, 13.79 s) |
| `SimplicialEarRank1MemoryErasure` | `02-pareto-ear-and-twocone-compression` | `zero_import` | 55 | `Course2HumanProofClosure.earCompose_s3_suffix_forgets_dropped_endpoint` | `propext, Quot.sound` | PASS (9 checks, 19.94 s) |
| `KleinV4FourArcObstructionAndBlindness` | `02-pareto-ear-and-twocone-compression` | `zero_import` | 59 | `Course2HumanProofClosure.klein_v4_s4_eight_eight_eight_and_round1_blind` | `propext, Quot.sound` | PASS (9 checks, 13.88 s) |
| `TwoConeFarkasAndBitwiseEnvelope` | `02-pareto-ear-and-twocone-compression` | `zero_import` | 53 | `TwoConeParametricCompression.two_cone_c_farkas_reducible` | `propext, Quot.sound` | PASS (9 checks, 13.72 s) |
| `HandCheckableBirkhoffAndWheel7Farkas` | `02-pareto-ear-and-twocone-compression` | `zero_import` | 150 | `UnconditionalI6CB2AndFanoE6.birkhoff_diamond_9orbit_hand_checkable_twocone_farkas` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 4 min 21 s) |
| `HusekSamalPlanarGF2AndRibbonKempe` | `02-pareto-ear-and-twocone-compression` | `zero_import` | 21 | `TwoConeParametricCompression.planar_potential_solves_husek_samal_sys2` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 13.32 s) |
| `TwoConeSinglePassAndDecKHopRelay` | `02-pareto-ear-and-twocone-compression` | `zero_import` | 35 | `K6KalmanStinespringObservability.two_cone_swap12_inductive_invariance` | `propext, Quot.sound` | PASS (9 checks, 13.04 s) |
| `ZhuangDodecahedronChiralDisproof` | `03-unitary-tait-moduli-and-barnatan-weights` | `zero_import` | 145 | `ZhuangDodecahedronDisproof.chiral_twin_disjoint_components` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 19.18 s) |
| `QuantumColorableSnarkS70` | `03-unitary-tait-moduli-and-barnatan-weights` | `zero_import` | 132 | `QuantumSnarkS70.blockB_exhaustive_parity_flip` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 3 min 21 s) |
| `BarNatanLieSkeinAndBernsteinControls` | `03-unitary-tait-moduli-and-barnatan-weights` | `zero_import` | 265 | `BarNatanSlNBernstein.ihx_jacobi_skein_verified` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 3 min 35 s) |
| `SymplecticS4S5UniversalPositivity` | `04-symplectic-hilbert-positivity-and-k6-cones` | `zero_import` | 86 | `SymplecticHilbertPositivity.k5_universal_gt_blocks_pos_def_all_pos_rat` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 18.26 s) |
| `UnconditionalI6CGenus2Positivity` | `04-symplectic-hilbert-positivity-and-k6-cones` | `zero_import` | 132 | `UnconditionalI6CB2AndFanoE6.unconditional_i6c_R2_delta2_b2_positivity` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 33.28 s) |
| `K6ConstantPfaffianSplittingAndAllGenusLaw` | `04-symplectic-hilbert-positivity-and-k6-cones` | `zero_import` | 28 | `K6SchurPfaffianSplitting.all_genus_master_conservation_law` | `propext, Quot.sound` | PASS (9 checks, 16.66 s) |
| `K6Hex33EquatorDualityAndLorentzianCone` | `04-symplectic-hilbert-positivity-and-k6-cones` | `zero_import` | 165 | `K6ForwardConePositivity.lorentzian_cone_step_universal` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 20.96 s) |
| `K6DualSosCrossPairingPolarization` | `04-symplectic-hilbert-positivity-and-k6-cones` | `zero_import` | 156 | `K6CrossPairingPositivity.bilinear_pos_of_dual_sos_polarization` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 27.43 s) |
| `Universal130DSingleLyapunovAndMultiConeNoGo` | `04-symplectic-hilbert-positivity-and-k6-cones` | `zero_import` | 44 | `K6BrauerSynthesisAnd130dNoGo.universal_all_signature_single_lyapunov_nogo` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 17.07 s) |
| `KempeDeflatedTwoConeAndCherryOrthogonality` | `04-symplectic-hilbert-positivity-and-k6-cones` | `zero_import` | 91 | `K6SubUnitaryCrossAndR130Tait.kempe_deflated_two_cone_bilinear_pos_universal` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 25.84 s) |
| `Bareiss22SPDAndConicalHullCopositivity` | `04-symplectic-hilbert-positivity-and-k6-cones` | `zero_import` | 125 | `K6Hex33GlobalPositivity.bipent33_0_hex33_0_strict_pos` | `propext, Quot.sound` | PASS (9 checks, 37.64 s) |
| `DihedralD6GroupRingOrthogonalProjectors` | `04-symplectic-hilbert-positivity-and-k6-cones` | `zero_import` | 91 | `K6KalmanStinespringObservability.d6_eight_projectors_pairwise_orthogonal` | `propext, Quot.sound` | PASS (9 checks, 22.06 s) |
| `SteinerOpenProblem15AllK` | `05-erdos-coloring-frontiers` | `zero_import` | 60 | `CochromaticMycielski.steiner_problem_1_5_infinitely_many` | `propext, Classical.choice, Quot.sound` | PASS (9 checks, 31.28 s) |
| `PropertyBLowerBoundM6Ge65` | `05-erdos-coloring-frontiers` | `zero_import` | 317 | `PropBLowerM6Ge65.propertyB_m6_ge_65_all_v` | `propext, Quot.sound` | PASS (9 checks, 4 min 14 s) |
