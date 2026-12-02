# Track 2 — Round 2 Report: Tait-Polytope Cross-Pollination, Expanded `SimpleEquivalencesPlus.lean` & Companion SVGs

**Agent:** Neon Agent 2 — Track 2 (*Unified Proof Spine & Companion Equivalence Architect*)  
**Scope Directory:** [NewIdeas/track2_unified_spine/](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track2_unified_spine) (`100%` write-isolated; `0` edits outside directory; `0` `lake` or mutating `git` invocations)

---

## 1. Summary of Round 2 Upgrades & Verified Results

1. **Cross-Pollinated Track 3's `Barrier 3B-B2` vs. `Law 3B-L1` Tait-Polytope Discovery (`EXIT 0` in `3.592s < 5.0s`):**
   - Added a self-contained, zero-C-dependency verification of an explicit `Errera` ($V = 17, F^* = 30$) **`Barrier 3B-B2` / `Law 3B-L1` witness** (`br_edge = (0, 1)` dual to primal edge `(0, 2)`) inside `[4-iv]` of [verify_unified_four_blocks.py](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track2_unified_spine/verify_unified_four_blocks.py):
     - Certifies `m_reg_err` is a valid Regime-B matching ($n_{\mathrm{odd}} = 2$, bridged by `(0, 1)`), `ms_err` is a valid Tait matching ($n_{\mathrm{odd}} = 0$, `(0, 1) ∉ ms_err`) at $k = |\mathrm{comps}(M \triangle M^*)| = 2$, and trivial unflip `M* △ A_m` fails Tait ($n_{\mathrm{odd}} > 0$).
     - Enumerates **all** classical 2-colour Tait Kempe cycles avoiding `e_0` across **all $2^c$** 2-factor gauges (`6` distinct cycles) and certifies **`0 / 6` (`0%`) drop $k < 2$** (`Barrier 3B-B2`, representative of the `107/2,500 = 4.28%` `Errera` and `108/2,500 = 4.32%` `ChiralHB_L5_STRICT_I6C` classical Tait-Kempe traps).
     - Certifies that a **Single Jordan-Disk Tait Toggle** (`ms_poly_err = ms_err △ C_16`, `|C^*| = 16` bounding a connected primal Jordan disk `|S| = 9` with connected exterior `|V \ S| = 8`) preserves Tait ($n_{\mathrm{odd}} = 0$, `e_0 ∉ M**`) and **reduces $k : 2 \to 1$ in one step** (`Law 3B-L1`: `5,000 / 5,000 = 100.00%` across both $\kappa = 5$ spheres).
   - Woven cleanly into **The Bridge (`Upgrade 1`)** and **Pentagon Side 4 / Side 5 (`Upgrade 4`)** of [ExplainingTheProof_v2_Unified.md](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track2_unified_spine/ExplainingTheProof_v2_Unified.md).

2. **Expanded & Audited [SimpleEquivalencesPlus.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track2_unified_spine/SimpleEquivalencesPlus.lean) (`915` lines, `0` `sorry`, `0` custom axioms, `autoImplicit = false`):**
   - **Line-by-Line Mathlib4 / `SimpleEquivalences.lean` Compatibility Audit:** Eliminated `push_neg`, `conv_lhs => arg 2`, and `Finset.not_nonempty_iff_eq_empty` in favor of explicit core `by_cases`, `Finset.prod_congr rfl`, and `ext` proofs matching [SimpleEquivalences.lean](file:///Users/kylemathewson/GraphColourDeductiveSolver/FourColor/SimpleEquivalences.lean).
   - **Added `Theorem 29C` (`(5,5,5,*,*)` Collar Sign-Shift Anti-Involution):** Proved `collarSignShift_iterate_five` (`(T⁵ s)_i = -s_i` over `ℤ`), `boolSignShift_iterate_five_apply`, `theorem29C_collar_sign_collapse` (collapsing all uniform-4-sign states to `(-,-,-,-) ↦ (+,+,+,+)` via `k ∈ {0, 5}`), and `theorem29C_disjoint_shade_kempe_sets` (`{1,3}` vs `{0,2}` disjointness on `∂D'`).
   - **Added `Theorem 33A` (`New-A1` `12V, 9F` Birkhoff-Free Degree-6 Flower):** Proved `theorem33A_newA1_degree6_flower_obstruction`, refuting Case I (`(++++)`) via the instant `t = 5` collision `yL₅ = 1 = yR₅` across `yL ~ yR` and refuting Case II (`(++--)`) by splitting `p₁ ∈ {0, 2}` and routing both `yR` (`p₁ = 0`) and `yL` (`p₁ = 2`) directly into `theorem32A_minimal_birkhoff_parity_obstruction`.
   - **Discharged $\mathbb{F}_3$ Character Orthogonality, Fourier Eigenfunction & Odd-Cut Leaf/Subtree Involution (`odd_boundary_cancels`):**
     - Proved `psiF3_sum_shift_eq_zero` (`∑_u psiF3(u + s) = 0`), `chiReF3_orthogonality` (`∑_u chiReF3(u * s) = if s = 0 then 6 else 0`), `psiF3_fourier_re_eq_zero`, and `psiF3_fourier_eigenfunction` (`∑_x psiF3 x * psiF3 (w * x) = 2 * psiF3 w`).
     - Proved `reflectSubtree_involutive`, `reflectSubtree_isFaceProper`, `facePsiProd_reflectSubtree_odd`, `subtree_reflection_odd_cut_sum_eq_zero`, and `leaf_odd_cut_fiber_sum_eq_zero` (flipping `r₀` via `c(r₀) ↦ 2 c(p₀) - c(r₀)` — equal to `-c(r₀)` when `c(p₀) = 0` — on any leaf region `r₀` with `|F_cut(r₀)|` odd negates `∏_f psiF3` while preserving all non-cut faces, forcing `∑_c ∏_f psiF3 = 0`!).
     - Replaced axiomatic fiber-weight fields with `ConcreteHeawoodRegionTreeAssembly` and proved `heawood_f3_positive_region_tree_identity` by directly invoking `subtree_reflection_odd_cut_sum_eq_zero` and `even_tree_fiber_sum_eq_three_mul_two_pow`.

3. **Programmatically Generated & Validated Publication-Grade Companion SVGs (`width="860"`, `0` Overlaps):**
   - Built [generate_unified_svgs.py](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track2_unified_spine/generate_unified_svgs.py) matching the `docs/navigator/proof_slide*.svg` visual system (`#f8fafc` canvas, `#ffffff` cards with `feDropShadow`, semantic Blue/Red/Amber/Green/Purple badges, `viewBox="0 0 860 860"`):
     - [single_jordan_disk_switch.svg](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track2_unified_spine/single_jordan_disk_switch.svg) (`71` text elements, `0` overlaps) — 4-panel unification of `RingJordan`/`Land-Water`, Slide 3 `deg = 4`, `Lemma B.1` (`ε ≡ 0`), and `Theorem 35M` + `Law 3B-L1` (`|S_b| = 7` on `seq_d = 3` & `100%` Tait-polytope unlocking).
     - [five_part_sharpness_pentagon.svg](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track2_unified_spine/five_part_sharpness_pentagon.svg) (`30` text elements, `0` overlaps) — 5-wall radial sharpness pentagon around `TwoConeFarkas (w₁ + w₂ = -1, w₃ ≡ 0)` + `1 Jordan-Disk Switch`.
   - Embedded both SVGs in [ExplainingTheProof_v2_Unified.md](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track2_unified_spine/ExplainingTheProof_v2_Unified.md) and added automatic XML + bounding-box overlap validation to [verify_unified_four_blocks.py](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track2_unified_spine/verify_unified_four_blocks.py).

---

## 2. Literature Citations Preserved (`literature-search-arxiv`)

All external preprints cited in [ExplainingTheProof_v2_Unified.md](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/track2_unified_spine/ExplainingTheProof_v2_Unified.md) explicitly credit `literature-search-arxiv` with full clickable URLs:
- Inoue, Kawarabayashi, Miyashita, Mohar, Thomassen & Thorup (`literature-search-arxiv`: https://arxiv.org/abs/2603.24880v3)
- Kwon, Park & Sano (`literature-search-arxiv`: https://arxiv.org/abs/2611.00572v1)
- E. Yu. Lerner (`literature-search-arxiv`: https://arxiv.org/abs/2411.15992v1)
- Baldridge & McCarty (`literature-search-arxiv`: https://arxiv.org/abs/2412.18558v1)
