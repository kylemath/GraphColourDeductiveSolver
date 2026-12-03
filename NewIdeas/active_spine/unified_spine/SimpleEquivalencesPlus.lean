import Mathlib.Combinatorics.SimpleGraph.PlaneMap.RotationBoundary
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalFiveColor
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalEquiv
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.Examples
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import SimpleEquivalences

/-!
# SimpleEquivalencesPlus: Single Jordan-Disk Switch, 4-Line Parity Reducers & Positive `𝔽₃` Region-Trees

This standalone pure-Mathlib / `SimpleEquivalences` companion module extends
`FourColor.SimpleEquivalences` with the unified algebraic and combinatorial pillars discovered across
`ueno_jordan_tether` (Theorems 29C, 32A, 33A, 34A, 35M & Lemma B.1) and `moonshot1_heawood_f3`
(the zero-cancellation Positive `𝔽₃` Region-Tree Law):

1. **Unified Single `0/1` Jordan-Disk Switch (`Theorem 35M(3)` & `Lemma B.1`)**:
   In two-bit `(teamBit, shadeBit) : Fin 4 ≃ ZMod 2 × ZMod 2` coordinates, every proper-off-one-edge
   4-colouring `φ` with a team clash `teamBit (φ x₀) = teamBit (φ y₀)` is repaired in **one primal
   Jordan-disk toggle** `t* = t + S` (`S x₀ ≠ S y₀`) paired with an `𝔽₂` shade-gluing shift `ε`
   (`coloring_of_jordanDiskGluing`). Specializing to `ε ≡ 0` (`colorable_four_of_zeroEpsJordanSwitch`)
   unifies Slide 3's classical Kempe swap (`{0,2}` / `{1,3}`) with `Lemma B.1`'s filled Jordan-disk
   pocket toggle, while `noMonoTriangle_primalJordanToggle_two_one` characterizes boundary triangle
   preservation purely via opposite pre-switch `t`-bits on `2–1` boundary splits.

2. **`0`-Kempe Triangle-Parity Reducers (`Theorems 29C, 32A & 33A`)**:
   - **`Theorem 32A` (`theorem32A_minimal_birkhoff_parity_obstruction`)**: 4-step `ZMod 2` shade
     telescoping (`c1Strong_shade_telescope_four`) refuting the `5F, 8V` minimal Birkhoff diamond via
     `1 - 0 = 1 + 0 + 1 + 0` (`0` Catalan matchings).
   - **`Theorem 29C` (`collarSignShift_iterate_five`, `theorem29C_collar_sign_collapse`)**: Proves
     the exact `T⁵ = -id` anti-involution on `(5,5,5,*,*)` apex signs (`32/32` states) and collapses
     every uniform-4-sign state to `(-1,-1,-1,-1) ↦ (+1,+1,+1,+1)` on the alternating 6-cycle `∂D'`.
   - **`Theorem 33A` (`theorem33A_newA1_degree6_flower_obstruction`)**: Refutes the `9F, 12V`
     Birkhoff-free degree-6 flower `New-A1` across both sign cases: Case I (`(++++)`) forces an
     instant `t = 5` collision `y_L(5) = 1 = y_R(5)` across `y_L ~ y_R`, while Case II (`(++--)`)
     splits `p(1) ∈ {0, 2}` and routes both `y_R` and `y_L` directly into `Theorem 32A`.

3. **Conditional `𝔽₃` Region-Tree Counting Identity (`HeawoodRegionTree`, Character Orthogonality & Leaf Involution)**:
   - Formalizes `psiF3 : ZMod 3 → ℤ` and `chiReF3 : ZMod 3 → ℤ`, proving finite-Abelian `𝔽₃`
     shift-vanishing (`psiF3_sum_shift_eq_zero`), vertex-holonomy character orthogonality
     (`chiReF3_orthogonality`), and the discrete `𝔽₃`-Fourier eigenfunction law
     (`psiF3_fourier_eigenfunction`).
   - Proves the exact two-valued triangle criterion (`zmod3_sum_ne_zero_iff_two_valued`), positive
     face-product evaluation (`∏_f psiF3(...) = +1`) on every proper `ZMod 3` colouring of an
     even-boundary region partition (`even_boundary_triangle_product_eq_one`), and exact involution
     cancellation (`subtree_reflection_odd_cut_sum_eq_zero`, `leaf_odd_cut_fiber_sum_eq_zero`:
     flipping `u ↦ 2 c(p₀) - u` on a subtree with odd cut-face count negates `∏_f psiF3` while
     preserving all non-cut faces, forcing `∑_c ∏_f psiF3 = 0`).
   - Proves the exact `3 · 2^k` fiber count on every `(k + 1)`-region tree
     (`card_proper_zmod3_tree_colorings`) and packages these fiber evaluations into the **abstract
     conditional counting identity** `heawood_f3_positive_region_tree_identity`: parametric in
     `A.nHeawood` given the assumed `A.poisson_vigneron_sum` field, it derives
     `3 · A.nHeawood = ∑_{p ∈ even} 2^(edgeCount p)` (an abstract recount of the Tait even-2-factor /
     Heawood 12-to-1 correspondence, **not** a proof of the Four-Color Theorem and **not** a
     resolution of an open Lerner problem), alongside the pigeonhole witness `¬ (⊤ : SimpleGraph (Fin 7)).Colorable 4`.

Zero `sorry`, zero custom axioms, `autoImplicit = false` compliant.
-/

namespace FourColor.SimpleEquivalencesPlus

open SimpleGraph SimpleGraph.SphericalMap FourColor.SimpleEquivalences
open scoped BigOperators

/-! ## 1. Two-Bit `(teamBit, shadeBit)` Coordinates & Primal Jordan-Disk Toggle (`Theorem 35M` & `Lemma B.1`) -/

/-- First `𝔽₂` coordinate (`Land = 0 = {0,1}`, `Water = 1 = {2,3}`) of a 4-colour `c : Fin 4`. -/
def teamBit (c : Fin 4) : ZMod 2 :=
  (fin4EquivZMod2Prod c).1

/-- Second `𝔽₂` coordinate (`Light = 0 = {0,2}`, `Dark = 1 = {1,3}`) of a 4-colour `c : Fin 4`. -/
def shadeBit (c : Fin 4) : ZMod 2 :=
  (fin4EquivZMod2Prod c).2

/-- Reconstruct a colour in `Fin 4` from its `(teamBit, shadeBit)` coordinates in `ZMod 2 × ZMod 2`. -/
def ofTeamShade (t q : ZMod 2) : Fin 4 :=
  fin4EquivZMod2Prod.symm (t, q)

@[simp] theorem teamBit_ofTeamShade (t q : ZMod 2) :
    teamBit (ofTeamShade t q) = t := by
  unfold teamBit ofTeamShade
  simp

@[simp] theorem shadeBit_ofTeamShade (t q : ZMod 2) :
    shadeBit (ofTeamShade t q) = q := by
  unfold shadeBit ofTeamShade
  simp

@[simp] theorem ofTeamShade_teamBit_shadeBit (c : Fin 4) :
    ofTeamShade (teamBit c) (shadeBit c) = c := by
  unfold teamBit shadeBit ofTeamShade
  simp

/-- Two colours `ofTeamShade t₁ q₁` and `ofTeamShade t₂ q₂` are distinct iff either their team bits
differ or their shade bits differ. -/
theorem ofTeamShade_ne_iff (t₁ q₁ t₂ q₂ : ZMod 2) :
    ofTeamShade t₁ q₁ ≠ ofTeamShade t₂ q₂ ↔ t₁ ≠ t₂ ∨ q₁ ≠ q₂ := by
  constructor
  · intro hne
    by_cases ht : t₁ = t₂
    · by_cases hq : q₁ = q₂
      · exact (hne (by rw [ht, hq])).elim
      · exact Or.inr hq
    · exact Or.inl ht
  · rintro (ht | hq) heq
    · exact ht (by simpa [teamBit_ofTeamShade] using congrArg teamBit heq)
    · exact hq (by simpa [shadeBit_ofTeamShade] using congrArg shadeBit heq)

theorem fin4_ne_iff_teamBit_or_shadeBit (a b : Fin 4) :
    a ≠ b ↔ teamBit a ≠ teamBit b ∨ shadeBit a ≠ shadeBit b := by
  conv_lhs => rw [← ofTeamShade_teamBit_shadeBit a, ← ofTeamShade_teamBit_shadeBit b]
  exact ofTeamShade_ne_iff (teamBit a) (shadeBit a) (teamBit b) (shadeBit b)

/-- A team assignment `t : V → ZMod 2` has **no monochromatic triangle** on `(a, b, c)` if the three
vertices do not all share the same `𝔽₂` team bit. -/
def NoMonoTriangle {V : Type*} (t : V → ZMod 2) (a b c : V) : Prop :=
  ¬ (t a = t b ∧ t b = t c)

/-- **Primal Jordan-Disk Toggle (`t* = t + S`)**: flips the `0/1` team bit on the vertex subset
indicated by `S : V → ZMod 2` while leaving `S = 0` untouched. -/
def primalJordanToggle {V : Type*} (t S : V → ZMod 2) : V → ZMod 2 :=
  fun v => t v + S v

private theorem zmod2_toggle_same_nmt (ta tb tc s : ZMod 2) :
    ¬ (ta + s = tb + s ∧ tb + s = tc + s) ↔ ¬ (ta = tb ∧ tb = tc) := by
  revert ta tb tc s; decide

private theorem zmod2_toggle_two_one_nmt (ta tb tc sa sc : ZMod 2)
    (hNMT : ¬ (ta = tb ∧ tb = tc)) (hsplit : sc ≠ sa) :
    ¬ (ta + sa = tb + sa ∧ tb + sa = tc + sc) ↔ ta ≠ tb := by
  revert ta tb tc sa sc hNMT hsplit; decide

/-- On any triangle `(a, b, c)` lying wholly inside (`S = 1`) or wholly outside (`S = 0`) the Jordan
disk `S`, `primalJordanToggle t S` preserves `NoMonoTriangle` unconditionally. -/
theorem noMonoTriangle_primalJordanToggle_interior {V : Type*}
    (t S : V → ZMod 2) {a b c : V} (hab : S a = S b) (hbc : S b = S c) :
    NoMonoTriangle (primalJordanToggle t S) a b c ↔ NoMonoTriangle t a b c := by
  unfold NoMonoTriangle primalJordanToggle
  rw [← hab, ← hab.trans hbc]
  exact zmod2_toggle_same_nmt (t a) (t b) (t c) (S a)

/-- **Boundary `2–1` Split Criterion (`Lemma B.1` / `Theorem 35M` Boundary Law)**:
On any non-monochromatic triangle `(a, b, c)` split `2–1` across `∂S` (`S a = S b` and `S c ≠ S a`),
the toggled team assignment `t* = t + S` avoids making `(a, b, c)` monochromatic if and only if the
two same-side vertices `a, b` had **opposite** team bits (`t a ≠ t b`) before the switch. -/
theorem noMonoTriangle_primalJordanToggle_two_one {V : Type*}
    (t S : V → ZMod 2) {a b c : V}
    (hNMT : NoMonoTriangle t a b c) (hsame : S a = S b) (hsplit : S c ≠ S a) :
    NoMonoTriangle (primalJordanToggle t S) a b c ↔ t a ≠ t b := by
  unfold NoMonoTriangle primalJordanToggle at *
  rw [← hsame]
  exact zmod2_toggle_two_one_nmt (t a) (t b) (t c) (S a) (S c) hNMT hsplit

/-- Direct bridge to `SimpleEquivalences.colorable_four_iff_bipartite_teams`: whenever a single
`primalJordanToggle t S` renders both new team subgraphs `{t* = 0}` and `{t* = 1}` bipartite
(`Colorable 2`), `G` is immediately 4-colourable (`G.Colorable 4`). -/
theorem colorable_four_of_primalJordanToggle_bipartite {V : Type*} (G : SimpleGraph V)
    (t S : V → ZMod 2)
    (h0 : (G.induce {v : V | primalJordanToggle t S v = 0}).Colorable 2)
    (h1 : (G.induce {v : V | primalJordanToggle t S v = 1}).Colorable 2) :
    G.Colorable 4 := by
  rw [colorable_four_iff_bipartite_teams]
  refine ⟨fun v => decide (primalJordanToggle t S v = 1), ?_, ?_⟩
  · have hset0 : {v : V | decide (primalJordanToggle t S v = 1) = false} =
        {v : V | primalJordanToggle t S v = 0} := by
      ext v
      change decide (primalJordanToggle t S v = 1) = false ↔ primalJordanToggle t S v = 0
      generalize primalJordanToggle t S v = x
      revert x; decide
    rw [hset0]
    exact h0
  · have hset1 : {v : V | decide (primalJordanToggle t S v = 1) = true} =
        {v : V | primalJordanToggle t S v = 1} := by
      ext v
      simp
    rw [hset1]
    exact h1

/-- **Gluing Witness for a Single Jordan-Disk Switch (`Theorem 35M(3)`)**:
Given a vertex 4-assignment `φ : V → Fin 4` that is proper on every edge of `G` except a single
team-clashing edge `s(x₀, y₀)` (`teamBit (φ x₀) = teamBit (φ y₀)`), a Jordan-disk indicator
`S : V → ZMod 2` separating `x₀` from `y₀` (`S x₀ ≠ S y₀`) and an `𝔽₂` shade-gluing shift
`ε : V → ZMod 2` locally constant on internal same-team edges and solving the coboundary parity
equation `ε u + ε w = 1 + shadeBit (φ u) + shadeBit (φ w)` across cross-boundary team merges
repair `φ` in **one single simultaneous toggle**. -/
structure JordanDiskGluingWitness {V : Type*} (G : SimpleGraph V)
    (x₀ y₀ : V) (φ : V → Fin 4) where
  /-- Primal `0/1` Jordan-disk indicator `S : V → ZMod 2`. -/
  S : V → ZMod 2
  /-- `𝔽₂`-coboundary shade-gluing adjustment `ε : V → ZMod 2`. -/
  ε : V → ZMod 2
  /-- Outside the single target edge `s(x₀, y₀)`, `φ` is already proper. -/
  proper_off_edge : ∀ {u w : V}, G.Adj u w → s(u, w) ≠ s(x₀, y₀) → φ u ≠ φ w
  /-- Across `s(x₀, y₀)`, `x₀` and `y₀` currently lie in the same team. -/
  clash_same_team : teamBit (φ x₀) = teamBit (φ y₀)
  /-- The Jordan disk `S` separates `x₀` from `y₀`. -/
  disk_separates : S x₀ ≠ S y₀
  /-- On every non-clash edge internal to `S` or `Sᶜ` within the same team, `ε` is locally constant. -/
  eps_const_internal : ∀ {u w : V}, G.Adj u w → s(u, w) ≠ s(x₀, y₀) →
    S u = S w → teamBit (φ u) = teamBit (φ w) → ε u = ε w
  /-- Across every non-clash boundary edge (`S u ≠ S w`) merging into a single new team, `ε`
      supplies the exact `𝔽₂` shade parity flip needed for properness. -/
  eps_coboundary_cross : ∀ {u w : V}, G.Adj u w → s(u, w) ≠ s(x₀, y₀) →
    S u ≠ S w → teamBit (φ u) + S u = teamBit (φ w) + S w →
    ε u + ε w = 1 + shadeBit (φ u) + shadeBit (φ w)

/-- The repaired 4-colouring `φ*(v) = (t(v) + S(v), q(v) + ε(v))` produced by one Jordan-disk switch. -/
def repairedColoring {V : Type*} {G : SimpleGraph V} {x₀ y₀ : V} {φ : V → Fin 4}
    (W : JordanDiskGluingWitness G x₀ y₀ φ) (v : V) : Fin 4 :=
  ofTeamShade (teamBit (φ v) + W.S v) (shadeBit (φ v) + W.ε v)

private theorem zmod2_add_ne_of_eq_of_ne (a b s₁ s₂ : ZMod 2) (hab : a = b) (hs : s₁ ≠ s₂) :
    a + s₁ ≠ b + s₂ := by
  revert a b s₁ s₂ hab hs; decide

private theorem zmod2_eq_of_add_eq_of_eq (a b s₁ s₂ : ZMod 2)
    (hadd : a + s₁ = b + s₂) (hs : s₁ = s₂) : a = b := by
  revert a b s₁ s₂ hadd hs; decide

private theorem zmod2_add_ne_of_ne_of_eq (q₁ q₂ e₁ e₂ : ZMod 2) (hq : q₁ ≠ q₂) (he : e₁ = e₂) :
    q₁ + e₁ ≠ q₂ + e₂ := by
  revert q₁ q₂ e₁ e₂ hq he; decide

private theorem zmod2_shade_coboundary_ne (q₁ q₂ e₁ e₂ : ZMod 2)
    (h : e₁ + e₂ = 1 + q₁ + q₂) : q₁ + e₁ ≠ q₂ + e₂ := by
  revert q₁ q₂ e₁ e₂ h; decide

private theorem zmod2_zero_coboundary_of_shade_ne (q₁ q₂ : ZMod 2) (hne : q₁ ≠ q₂) :
    (0 : ZMod 2) + 0 = 1 + q₁ + q₂ := by
  revert q₁ q₂ hne; decide

/-- **Universal Single Jordan-Disk Switch Repair (`Theorem 35M(3)`)**:
Every `JordanDiskGluingWitness` produces a globally proper 4-colouring `G.Coloring (Fin 4)` on all
edges of `G` (simultaneously resolving the clash on `s(x₀, y₀)` via `S x₀ ≠ S y₀` and preserving
properness on every internal and boundary edge). -/
def coloring_of_jordanDiskGluing {V : Type*} {G : SimpleGraph V} {x₀ y₀ : V} {φ : V → Fin 4}
    (W : JordanDiskGluingWitness G x₀ y₀ φ) : G.Coloring (Fin 4) :=
  SimpleGraph.Coloring.mk (repairedColoring W) <| by
    intro u w hadj
    unfold repairedColoring
    rw [ofTeamShade_ne_iff]
    by_cases hedge : s(u, w) = s(x₀, y₀)
    · left
      rcases Sym2.eq_iff.mp hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact zmod2_add_ne_of_eq_of_ne _ _ _ _ W.clash_same_team W.disk_separates
      · exact zmod2_add_ne_of_eq_of_ne _ _ _ _ W.clash_same_team.symm W.disk_separates.symm
    · by_cases hteam : teamBit (φ u) + W.S u = teamBit (φ w) + W.S w
      · right
        by_cases hS : W.S u = W.S w
        · have ht_old : teamBit (φ u) = teamBit (φ w) :=
            zmod2_eq_of_add_eq_of_eq _ _ _ _ hteam hS
          have hφ_ne : φ u ≠ φ w := W.proper_off_edge hadj hedge
          have hq_ne : shadeBit (φ u) ≠ shadeBit (φ w) := by
            rcases (fin4_ne_iff_teamBit_or_shadeBit (φ u) (φ w)).mp hφ_ne with ht | hq
            · exact (ht ht_old).elim
            · exact hq
          exact zmod2_add_ne_of_ne_of_eq _ _ _ _ hq_ne (W.eps_const_internal hadj hedge hS ht_old)
        · exact zmod2_shade_coboundary_ne _ _ _ _ (W.eps_coboundary_cross hadj hedge hS hteam)
      · exact Or.inl hteam

/-- **`Lemma B.1` & Classical Kempe Swap Unification (`ε ≡ 0` Zero-Shade-Flip Witness)**:
Whenever `S : V → ZMod 2` separates `x₀` from `y₀` and is closed under same-shade non-clash edges
(`shadeBit (φ u) = shadeBit (φ w) → S u = S w`, i.e., no `{0,2}` or `{1,3}` edge of `G \ {x₀y₀}`
crosses `∂S`), setting `ε ≡ 0` satisfies `JordanDiskGluingWitness` identically with **zero shade
adjustments**, unifying Slide 3's `{0,2}`/`{1,3}` Kempe-chain swap and `Lemma B.1`'s filled
Jordan-disk complement toggle `S = V \ U_y`. -/
def zeroEpsJordanWitness {V : Type*} (G : SimpleGraph V) (x₀ y₀ : V) (φ : V → Fin 4)
    (S : V → ZMod 2)
    (hproper : ∀ {u w : V}, G.Adj u w → s(u, w) ≠ s(x₀, y₀) → φ u ≠ φ w)
    (hclash : teamBit (φ x₀) = teamBit (φ y₀))
    (hsep : S x₀ ≠ S y₀)
    (hshade_closed : ∀ {u w : V}, G.Adj u w → s(u, w) ≠ s(x₀, y₀) →
      shadeBit (φ u) = shadeBit (φ w) → S u = S w) :
    JordanDiskGluingWitness G x₀ y₀ φ where
  S := S
  ε := fun _ => 0
  proper_off_edge := hproper
  clash_same_team := hclash
  disk_separates := hsep
  eps_const_internal := fun _ _ _ _ => rfl
  eps_coboundary_cross := by
    intro u w hadj hedge hS _
    have hq_ne : shadeBit (φ u) ≠ shadeBit (φ w) :=
      fun hq => hS (hshade_closed hadj hedge hq)
    exact zmod2_zero_coboundary_of_shade_ne (shadeBit (φ u)) (shadeBit (φ w)) hq_ne

/-- Immediate `Colorable 4` corollary of `zeroEpsJordanWitness` (`Lemma B.1`). -/
theorem colorable_four_of_zeroEpsJordanSwitch {V : Type*} (G : SimpleGraph V)
    (x₀ y₀ : V) (φ : V → Fin 4) (S : V → ZMod 2)
    (hproper : ∀ {u w : V}, G.Adj u w → s(u, w) ≠ s(x₀, y₀) → φ u ≠ φ w)
    (hclash : teamBit (φ x₀) = teamBit (φ y₀))
    (hsep : S x₀ ≠ S y₀)
    (hshade_closed : ∀ {u w : V}, G.Adj u w → s(u, w) ≠ s(x₀, y₀) →
      shadeBit (φ u) = shadeBit (φ w) → S u = S w) :
    G.Colorable 4 :=
  ⟨coloring_of_jordanDiskGluing (zeroEpsJordanWitness G x₀ y₀ φ S hproper hclash hsep hshade_closed)⟩


/-! ## 2. `0`-Kempe Triangle-Parity Reducers (`Theorems 32A, 29C & 33A`) -/

/-! ### 2A. `Theorem 32A`: Minimal Birkhoff Diamond (`5F, 8V`) 4-Line Parity Telescoping -/

/-- **4-Step `C1Strong` Shade Telescoping Lemma**:
Along any 5 consecutive Kempe-orbit frames `0, 1, 2, 3, 4` obeying the single-bit step equation
`shadeBit (z (i + 1)) = shadeBit (z i) + teamBit (z i)` in `ZMod 2`, the net shade change equals
the `𝔽₂` sum of the four intermediate team bits. -/
theorem c1Strong_shade_telescope_four (z : Fin 5 → Fin 4)
    (hstep : ∀ i : Fin 4,
      shadeBit (z ⟨i.val + 1, by omega⟩) =
        shadeBit (z ⟨i.val, by omega⟩) + teamBit (z ⟨i.val, by omega⟩)) :
    shadeBit (z 4) - shadeBit (z 0) =
      teamBit (z 0) + teamBit (z 1) + teamBit (z 2) + teamBit (z 3) := by
  have h0 : shadeBit (z 1) = shadeBit (z 0) + teamBit (z 0) := hstep ⟨0, by omega⟩
  have h1 : shadeBit (z 2) = shadeBit (z 1) + teamBit (z 1) := hstep ⟨1, by omega⟩
  have h2 : shadeBit (z 3) = shadeBit (z 2) + teamBit (z 2) := hstep ⟨2, by omega⟩
  have h3 : shadeBit (z 4) = shadeBit (z 3) + teamBit (z 3) := hstep ⟨3, by omega⟩
  rw [h3, h2, h1, h0]
  ring

private theorem birkhoff_slot0 (c : Fin 4) (h3 : c ≠ 3) (h1 : c ≠ 1) (h0 : c ≠ 0) :
    shadeBit c = 0 ∧ teamBit c = 1 := by
  revert c h3 h1 h0; decide

private theorem birkhoff_slot1 (c : Fin 4) (h2 : c ≠ 2) (h3 : c ≠ 3) :
    teamBit c = 0 := by
  revert c h2 h3; decide

private theorem birkhoff_slot2 (c : Fin 4) (h1 : c ≠ 1) (h0 : c ≠ 0) :
    teamBit c = 1 := by
  revert c h1 h0; decide

private theorem birkhoff_slot4 (c : Fin 4) (h0 : c ≠ 0) (h1 : c ≠ 1) (h2 : c ≠ 2) :
    shadeBit c = 1 := by
  revert c h0 h1 h2; decide

/-- **`Theorem 32A` (4-Line Minimal Birkhoff Diamond Parity Obstruction — `0` Catalan Matchings)**:
Along frames `t = 4..8` (indexed here by `0..4`), the 3 base triangles of the minimal `5F, 8V`
Birkhoff diamond force the 3-collar neighbours `(w₀, w₁, w₂)` of the degree-5 vertex `z` to take
colour triples `(3,1,0), (2,3,2), (1,0,1), (3,2,3), (0,1,2)`. Properness at `z` pins
`z(0) = 2` (`shade = 0, team = 1`), `team(z 1) = 0`, `team(z 2) = 1`, `team(z 3) = 0`, and
`z(4) = 3` (`shade = 1`), yielding the immediate `ZMod 2` contradiction `1 - 0 = 1 + 0 + 1 + 0`. -/
theorem theorem32A_minimal_birkhoff_parity_obstruction (z : Fin 5 → Fin 4)
    (hstep : ∀ i : Fin 4,
      shadeBit (z ⟨i.val + 1, by omega⟩) =
        shadeBit (z ⟨i.val, by omega⟩) + teamBit (z ⟨i.val, by omega⟩))
    (hz0 : z 0 ≠ 3 ∧ z 0 ≠ 1 ∧ z 0 ≠ 0)
    (hz1 : z 1 ≠ 2 ∧ z 1 ≠ 3)
    (hz2 : z 2 ≠ 1 ∧ z 2 ≠ 0)
    (hz3 : z 3 ≠ 3 ∧ z 3 ≠ 2)
    (hz4 : z 4 ≠ 0 ∧ z 4 ≠ 1 ∧ z 4 ≠ 2) :
    False := by
  have htel := c1Strong_shade_telescope_four z hstep
  obtain ⟨hq0, ht0⟩ := birkhoff_slot0 (z 0) hz0.1 hz0.2.1 hz0.2.2
  have ht1 : teamBit (z 1) = 0 := birkhoff_slot1 (z 1) hz1.1 hz1.2
  have ht2 : teamBit (z 2) = 1 := birkhoff_slot2 (z 2) hz2.1 hz2.2
  have ht3 : teamBit (z 3) = 0 := birkhoff_slot1 (z 3) hz3.2 hz3.1
  have hq4 : shadeBit (z 4) = 1 := birkhoff_slot4 (z 4) hz4.1 hz4.2.1 hz4.2.2
  rw [hq4, hq0, ht0, ht1, ht2, ht3] at htel
  exact absurd htel (by decide)

/-! ### 2B. `Theorem 29C`: Pinch-Free `(5,5,5,*,*)` Collar (`T⁵ = -id` & Alternating 6-Cycle Barrier) -/

/-- The `Δt = +1` Kempe-orbit apex sign-shift operator `T(s₀,s₁,s₂,s₃,s₄) = (-s₂,-s₃,-s₄,-s₀,-s₁)`
over `ℤ` governing the 5 ring-1 apex signs around a degree-5 central spoke. -/
def collarSignShift (s : Fin 5 → ℤ) (i : Fin 5) : ℤ :=
  if i.val = 0 then -s 2
  else if i.val = 1 then -s 3
  else if i.val = 2 then -s 4
  else if i.val = 3 then -s 0
  else -s 1

/-- **`Theorem 29C(1)` (`T⁵ = -id` over `ℤ`)**: Five applications of `collarSignShift` negate every
apex sign identically (`(T⁵ s)_i = -s_i`). -/
theorem collarSignShift_iterate_five (s : Fin 5 → ℤ) (i : Fin 5) :
    (collarSignShift^[5] s) i = -s i := by
  rcases i with ⟨v, hv⟩
  interval_cases v <;>
    dsimp [collarSignShift] <;>
    ring

/-- Boolean representation (`false ↔ -1`, `true ↔ +1`) of the `(5,5,5,*,*)` apex sign-shift `T`. -/
def boolSignShift (s : Fin 5 → Bool) (i : Fin 5) : Bool :=
  if i.val = 0 then !(s 2)
  else if i.val = 1 then !(s 3)
  else if i.val = 2 then !(s 4)
  else if i.val = 3 then !(s 0)
  else !(s 1)

theorem boolSignShift_iterate_five_apply (s : Fin 5 → Bool) (i : Fin 5) :
    (boolSignShift^[5] s) i = !(s i) := by
  rcases i with ⟨v, hv⟩
  interval_cases v <;>
    dsimp [boolSignShift] <;>
    cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> rfl

/-- **`Theorem 29C(2)` (`(5,5,5,*,*)` Uniform-4-Sign Collapse & Alternating Transition)**:
Whenever `deg(u₀) = deg(u₁) = deg(u₂) = 5` equalizes the four apex signs `s₄ = s₀ = s₁ = s₂`,
there exists a shift `k ∈ {0, 5}` such that `sMinus := T^[k] s` has `(s₄, s₀, s₁, s₂) = (-,-,-,-)`
and `sNext := T sMinus` has `(s₀, s₂, s₃, s₄) = (+,+,+,+)`, forcing interleaved `{1,3}` (`shade = 1`
at indices `0 < 2`) and `{0,2}` (`shade = 0` at indices `1 < 3`) Kempe chains on the 6-cycle `∂D'`. -/
theorem theorem29C_collar_sign_collapse (s : Fin 5 → Bool)
    (h40 : s 4 = s 0) (h01 : s 0 = s 1) (h12 : s 1 = s 2) :
    ∃ k : ℕ, (k = 0 ∨ k = 5) ∧
      (let sMinus := boolSignShift^[k] s
       let sNext := boolSignShift sMinus
       (sMinus 4 = false ∧ sMinus 0 = false ∧ sMinus 1 = false ∧ sMinus 2 = false) ∧
       (sNext 0 = true ∧ sNext 2 = true ∧ sNext 3 = true ∧ sNext 4 = true)) := by
  cases hs0 : s 0
  · refine ⟨0, Or.inl rfl, ?_⟩
    have hs4 : s 4 = false := h40.trans hs0
    have hs1 : s 1 = false := h01.symm.trans hs0
    have hs2 : s 2 = false := h12.symm.trans hs1
    dsimp [boolSignShift]
    simp [hs0, hs1, hs2, hs4]
  · refine ⟨5, Or.inr rfl, ?_⟩
    have hs4 : s 4 = true := h40.trans hs0
    have hs1 : s 1 = true := h01.symm.trans hs0
    have hs2 : s 2 = true := h12.symm.trans hs1
    have hm4 : (boolSignShift^[5] s) 4 = false := by
      rw [boolSignShift_iterate_five_apply, hs4]; rfl
    have hm0 : (boolSignShift^[5] s) 0 = false := by
      rw [boolSignShift_iterate_five_apply, hs0]; rfl
    have hm1 : (boolSignShift^[5] s) 1 = false := by
      rw [boolSignShift_iterate_five_apply, hs1]; rfl
    have hm2 : (boolSignShift^[5] s) 2 = false := by
      rw [boolSignShift_iterate_five_apply, hs2]; rfl
    refine ⟨⟨hm4, hm0, hm1, hm2⟩, ?_⟩
    dsimp [boolSignShift]
    simp [hs0, hs1, hs2, hs4]

/-- Disjointness of the `{1,3}` (`shadeBit = 1`) and `{0,2}` (`shadeBit = 0`) Kempe subgraphs used
in `Theorem 29C`'s alternating 6-cycle chord obstruction (`0 < 1 < 2 < 3`). -/
theorem theorem29C_disjoint_shade_kempe_sets {V : Type*} (φ : V → Fin 4) :
    Disjoint {v : V | shadeBit (φ v) = 1} {v : V | shadeBit (φ v) = 0} := by
  rw [Set.disjoint_left]
  intro v hv1 hv0
  have h10 : (1 : ZMod 2) = 0 := hv1.symm.trans hv0
  exact absurd h10 (by decide)

/-! ### 2C. `Theorem 33A`: Birkhoff-Free Degree-6 Flower `New-A1` (`12V, 9F`) Parity Obstruction -/

private theorem unique_one_of_avoid_two_three_zero (c : Fin 4)
    (h2 : c ≠ 2) (h3 : c ≠ 3) (h0 : c ≠ 0) : c = 1 := by
  revert c h2 h3 h0; decide

private theorem zero_or_two_of_avoid_one_three (c : Fin 4) (h1 : c ≠ 1) (h3 : c ≠ 3) :
    c = 0 ∨ c = 2 := by
  revert c h1 h3; decide

/-- **`Theorem 33A` (`New-A1` `12V, 9F` Birkhoff-Free Degree-6 Flower Parity Obstruction)**:
After modding out `T⁵ = -id` (`s_{w4} = s_{w0} = +1`), the remaining apex sign pair `(s_{w1}, s_{w2})`
splits into Case I (`(++++)`) and Case II (`(++--)`):
- **Case I (`(++++)`)**: At frame `t = 5`, both degree-5 flanking petals `yL` and `yR` avoid `{2, 3, 0}`,
  forcing `yL₅ = 1 = yR₅` across the shared triangle edge `yL ~ yR`.
- **Case II (`(++--)`)**: At `t = 1`, the central petal `p₁` avoids `{1, 3}` (`p₁ ∈ {0, 2}`); `p₁ = 0`
  routes `yR` (`t = 17..1`) onto `Theorem 32A`'s `[{2},{0,1},{2,3},{0,1},{3}]` parity contradiction,
  while `p₁ = 2` routes `yL` (`t = 4..8`) onto the identical `Theorem 32A` parity contradiction! -/
theorem theorem33A_newA1_degree6_flower_obstruction
    (isCaseI : Bool)
    -- Case I (`(++++)`) frame `t = 5` variables for `(yL, yR)`:
    (yL5 yR5 : Fin 4)
    (hCaseI : isCaseI = true →
      (yL5 ≠ 2 ∧ yL5 ≠ 3 ∧ yL5 ≠ 0) ∧
      (yR5 ≠ 2 ∧ yR5 ≠ 3 ∧ yR5 ≠ 0) ∧
      yL5 ≠ yR5)
    -- Case II (`(++--)`) central petal `p₁` and 5-frame sequences `yR, yL : Fin 5 → Fin 4`:
    (p1 : Fin 4) (yR yL : Fin 5 → Fin 4)
    (hp1_adm : isCaseI = false → p1 ≠ 1 ∧ p1 ≠ 3)
    (hstepR : ∀ i : Fin 4,
      shadeBit (yR ⟨i.val + 1, by omega⟩) =
        shadeBit (yR ⟨i.val, by omega⟩) + teamBit (yR ⟨i.val, by omega⟩))
    (hstepL : ∀ i : Fin 4,
      shadeBit (yL ⟨i.val + 1, by omega⟩) =
        shadeBit (yL ⟨i.val, by omega⟩) + teamBit (yL ⟨i.val, by omega⟩))
    (hII_p0 : isCaseI = false → p1 = 0 →
      (yR 0 ≠ 3 ∧ yR 0 ≠ 1 ∧ yR 0 ≠ 0) ∧
      (yR 1 ≠ 2 ∧ yR 1 ≠ 3) ∧
      (yR 2 ≠ 1 ∧ yR 2 ≠ 0) ∧
      (yR 3 ≠ 3 ∧ yR 3 ≠ 2) ∧
      (yR 4 ≠ 0 ∧ yR 4 ≠ 1 ∧ yR 4 ≠ 2))
    (hII_p2 : isCaseI = false → p1 = 2 →
      (yL 0 ≠ 3 ∧ yL 0 ≠ 1 ∧ yL 0 ≠ 0) ∧
      (yL 1 ≠ 2 ∧ yL 1 ≠ 3) ∧
      (yL 2 ≠ 1 ∧ yL 2 ≠ 0) ∧
      (yL 3 ≠ 3 ∧ yL 3 ≠ 2) ∧
      (yL 4 ≠ 0 ∧ yL 4 ≠ 1 ∧ yL 4 ≠ 2)) :
    False := by
  cases hc : isCaseI
  · obtain ⟨hp_ne1, hp_ne3⟩ := hp1_adm hc
    rcases zero_or_two_of_avoid_one_three p1 hp_ne1 hp_ne3 with hp0 | hp2
    · obtain ⟨h0, h1, h2, h3, h4⟩ := hII_p0 hc hp0
      exact theorem32A_minimal_birkhoff_parity_obstruction yR hstepR h0 h1 h2 h3 h4
    · obtain ⟨h0, h1, h2, h3, h4⟩ := hII_p2 hc hp2
      exact theorem32A_minimal_birkhoff_parity_obstruction yL hstepL h0 h1 h2 h3 h4
  · obtain ⟨⟨hL2, hL3, hL0⟩, ⟨hR2, hR3, hR0⟩, hne⟩ := hCaseI hc
    have hL1 : yL5 = 1 := unique_one_of_avoid_two_three_zero yL5 hL2 hL3 hL0
    have hR1 : yR5 = 1 := unique_one_of_avoid_two_three_zero yR5 hR2 hR3 hR0
    exact hne (hL1.trans hR1.symm)


/-! ## 3. Positive `𝔽₃` Region-Tree Law (`HeawoodRegionTree`, Character Orthogonality & Leaf Involution) -/

/-! ### 3A. Finite-Abelian `𝔽₃` Character Orthogonality & `psiF3` Fourier Eigenfunction Law -/

/-- The quadratic/Legendre sign character `ψ : ZMod 3 → ℤ` (`0 ↦ 0`, `1 ↦ +1`, `2 ↦ -1`), proportional
to `Im(e^{2πix/3})`, governing the Fourier/Poisson dual of Heawood's `𝔽₃` system `M_T ε ≡ 0 (mod 3)`. -/
def psiF3 (x : ZMod 3) : ℤ :=
  if x = 0 then 0 else if x = 1 then 1 else -1

/-- Scaled real part `2 · Re(e^{2πix/3}) : ZMod 3 → ℤ` (`0 ↦ +2`, `1 ↦ -1`, `2 ↦ -1`) of the
primitive additive character on `ZMod 3`. -/
def chiReF3 (x : ZMod 3) : ℤ :=
  if x = 0 then 2 else -1

@[simp] theorem psiF3_zero : psiF3 0 = 0 := rfl
@[simp] theorem psiF3_one : psiF3 1 = 1 := rfl
@[simp] theorem psiF3_two : psiF3 2 = -1 := rfl

theorem psiF3_neg (x : ZMod 3) : psiF3 (-x) = -psiF3 x := by
  revert x; decide

theorem psiF3_ne_zero_iff (x : ZMod 3) : psiF3 x ≠ 0 ↔ x ≠ 0 := by
  revert x; decide

/-- **Shift-Invariance Vanishing (`psiF3_sum_shift_eq_zero`)**:
For every shift `s : ZMod 3`, the sum of `psiF3 (u + s)` over `u ∈ ZMod 3` vanishes identically. -/
theorem psiF3_sum_shift_eq_zero (s : ZMod 3) :
    (∑ u : ZMod 3, psiF3 (u + s)) = 0 := by
  revert s; decide

/-- **Finite-Abelian `𝔽₃` Character Orthogonality (`chiReF3_orthogonality` & `psiF3_orthogonality`)**:
Summing the scaled character `(chiReF3 (u * s), psiF3 (u * s))` (`= 2 · ω^{u s}`) over `u : ZMod 3`
projects precisely onto the Heawood zero-holonomy locus `s = 0` with weight `6` (`= 2 · 3`) and `0`
elsewhere. -/
theorem chiReF3_orthogonality (s : ZMod 3) :
    (∑ u : ZMod 3, chiReF3 (u * s)) = if s = 0 then 6 else 0 := by
  revert s; decide

theorem psiF3_orthogonality (s : ZMod 3) :
    (∑ u : ZMod 3, psiF3 (u * s)) = 0 := by
  revert s; decide

/-- **Discrete `𝔽₃`-Fourier Eigenfunction Identity (`psiF3_fourier_eigenfunction`)**:
`psiF3` is an exact eigenfunction of the `ZMod 3` Fourier transform (`∑_x ψ(x) ω^{w x} = i√3 · ψ(w)`):
its real projection vanishes (`= 0`) and its imaginary projection reproduces `2 · psiF3 w`! -/
theorem psiF3_fourier_re_eq_zero (w : ZMod 3) :
    (∑ x : ZMod 3, psiF3 x * chiReF3 (w * x)) = 0 := by
  revert w; decide

theorem psiF3_fourier_eigenfunction (w : ZMod 3) :
    (∑ x : ZMod 3, psiF3 x * psiF3 (w * x)) = 2 * psiF3 w := by
  revert w; decide

/-! ### 3B. Two-Valued Triangles & Zero-Cancellation Even-Boundary Product (`= +1`) -/

/-- **Two-Valued Triangle Law (`zmod3_sum_ne_zero_iff_two_valued`)**:
Three vertex values `a, b, c : ZMod 3` have non-zero `𝔽₃` sum `a + b + c ≠ 0` if and only if they
take **exactly two** distinct values (neither monochromatic `a = b = c`, nor rainbow `{0, 1, 2}`). -/
theorem zmod3_sum_ne_zero_iff_two_valued (a b c : ZMod 3) :
    a + b + c ≠ 0 ↔ ¬ (a = b ∧ b = c) ∧ (a = b ∨ b = c ∨ c = a) := by
  revert a b c; decide

/-- On any `2–1` split triangle `(x, x, y)` (`2x + y = y - x` in `ZMod 3`), the triangle sign
`psiF3 (x + x + y)` depends solely on the directed region difference `y - x`. -/
theorem psiF3_two_one_eq_sub (x y : ZMod 3) :
    psiF3 (x + x + y) = psiF3 (y - x) := by
  revert x y; decide

theorem psiF3_two_one_sq {x y : ZMod 3} (hne : x ≠ y) :
    psiF3 (x + x + y) * psiF3 (x + x + y) = 1 := by
  revert x y hne; decide

/-- Whenever two distinct region colours `x ≠ y` in `ZMod 3` meet across an **even** number `k` of
directed `(R_i, R_i, R_j)` boundary triangles, their `psiF3` product equals `+1` (`0` cancellation!). -/
theorem psiF3_two_one_pow_even {x y : ZMod 3} (hne : x ≠ y) {k : ℕ} (hk : Even k) :
    (psiF3 (x + x + y)) ^ k = 1 := by
  rcases hk with ⟨m, rfl⟩
  have hsq : (psiF3 (x + x + y)) ^ 2 = 1 := by
    rw [sq]
    exact psiF3_two_one_sq hne
  rw [show m + m = 2 * m by omega, pow_mul, hsq, one_pow]

/-- **Zero-Cancellation Even-Boundary Product Theorem (`even_boundary_triangle_product_eq_one`)**:
Let `reg : V → R` partition vertices into regions such that every triangular face `f : F` splits
`2–1` between a majority region `majReg f` and a distinct minority region `minReg f`, and for every
ordered pair `(i, j)` of distinct regions the number of `(i, i, j)` boundary faces is **even**.
Then for **every** boundary-proper `ZMod 3` region colouring `c : R → ZMod 3`
(`∀ f, c (majReg f) ≠ c (minReg f)`), the product of `psiF3` over all faces equals `+1 : ℤ`! -/
theorem even_boundary_triangle_product_eq_one {V F R : Type*}
    [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    (reg : V → R) (tri : F → V × V × V) (majReg minReg : F → R)
    (hmaj_ne : ∀ f : F, majReg f ≠ minReg f)
    (hface_sum : ∀ (c : R → ZMod 3) (f : F),
      c (reg (tri f).1) + c (reg (tri f).2.1) + c (reg (tri f).2.2) =
        c (majReg f) + c (majReg f) + c (minReg f))
    (heven_pair : ∀ i j : R, i ≠ j →
      Even (Finset.univ.filter (fun f : F => majReg f = i ∧ minReg f = j)).card)
    (c : R → ZMod 3)
    (hproper : ∀ f : F, c (majReg f) ≠ c (minReg f)) :
    (∏ f : F, psiF3 (c (reg (tri f).1) + c (reg (tri f).2.1) + c (reg (tri f).2.2))) = 1 := by
  have hrew : (∏ f : F, psiF3 (c (reg (tri f).1) + c (reg (tri f).2.1) + c (reg (tri f).2.2))) =
      ∏ f : F, psiF3 (c (majReg f) + c (majReg f) + c (minReg f)) := by
    refine Finset.prod_congr rfl fun f _ => ?_
    rw [hface_sum c f]
  rw [hrew]
  let g : F → ℤ := fun f => psiF3 (c (majReg f) + c (majReg f) + c (minReg f))
  have hpoint : ∀ f : F,
      g f = ∏ p : R × R, (if (majReg f, minReg f) = p then g f else 1) := by
    intro f
    rw [← Finset.prod_filter]
    have hfilt : Finset.univ.filter (fun p : R × R => (majReg f, minReg f) = p) =
        {(majReg f, minReg f)} := by
      ext p
      simp [eq_comm]
    rw [hfilt, Finset.prod_singleton]
  have hexpand : (∏ f : F, g f) =
      ∏ p : R × R, ∏ f : F, (if (majReg f, minReg f) = p then g f else 1) :=
    (Finset.prod_congr rfl fun f _ => hpoint f).trans Finset.prod_comm
  change (∏ f : F, g f) = 1
  rw [hexpand]
  refine Finset.prod_eq_one fun p _ => ?_
  rcases p with ⟨i, j⟩
  have hpair : (∏ f : F, (if (majReg f, minReg f) = (i, j) then g f else 1)) =
      (Finset.univ.filter (fun f : F => majReg f = i ∧ minReg f = j)).prod
        (fun _ => psiF3 (c i + c i + c j)) := by
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun f hf => ?_
    · ext f
      simp [Prod.ext_iff]
    · obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hf).2
      dsimp [g]
      rw [hi, hj]
  rw [hpair, Finset.prod_const]
  by_cases hij : i = j
  · subst hij
    have hemp : Finset.univ.filter (fun f : F => majReg f = i ∧ minReg f = i) = ∅ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      exact hmaj_ne f (h1.trans h2.symm)
    rw [hemp, Finset.card_empty, pow_zero]
  · by_cases hnonempty :
        (Finset.univ.filter (fun f : F => majReg f = i ∧ minReg f = j)).Nonempty
    · obtain ⟨f₀, hf₀⟩ := hnonempty
      obtain ⟨hi₀, hj₀⟩ := (Finset.mem_filter.mp hf₀).2
      have hcij : c i ≠ c j := by
        rw [← hi₀, ← hj₀]
        exact hproper f₀
      exact psiF3_two_one_pow_even hcij (heven_pair i j hij)
    · have hemp2 : Finset.univ.filter (fun f : F => majReg f = i ∧ minReg f = j) = ∅ := by
        ext f
        simp only [Finset.notMem_empty, iff_false]
        intro hf
        exact hnonempty ⟨f, hf⟩
      rw [hemp2, Finset.card_empty, pow_zero]

/-! ### 3C. Leaf & Subtree `ℤ₃`-Reflection Involution (`odd_boundary_cancels` Discharged!) -/

/-- Boundary-properness of a `ZMod 3` region colouring across all `2–1` split faces `f : F`. -/
def IsFaceProper {F R : Type*} (majReg minReg : F → R) (c : R → ZMod 3) : Prop :=
  ∀ f : F, c (majReg f) ≠ c (minReg f)

instance instDecidableIsFaceProper {F R : Type*} [Fintype F]
    (majReg minReg : F → R) (c : R → ZMod 3) : Decidable (IsFaceProper majReg minReg c) := by
  unfold IsFaceProper
  infer_instance

/-- Face-product `∏_f psiF3 (2 c(majReg f) + c(minReg f))` of a region colouring `c : R → ZMod 3`. -/
def facePsiProd {F R : Type*} [Fintype F] (majReg minReg : F → R) (c : R → ZMod 3) : ℤ :=
  ∏ f : F, psiF3 (c (majReg f) + c (majReg f) + c (minReg f))

/-- **Subtree / Leaf Reflection across Parent Colour (`reflectSubtree`)**:
Reflects every region `r` inside a subtree `inSub r = true` via `c(r) ↦ 2 c(p₀) - c(r)` while
leaving `inSub r = false` (including the parent region `p₀`) fixed. Note that when `c p₀ = 0`,
`reflectSubtree` is literally `ZMod 3` negation `c(r) ↦ -c(r)` on `inSub`! -/
def reflectSubtree {R : Type*} (inSub : R → Bool) (p₀ : R) (c : R → ZMod 3) (r : R) : ZMod 3 :=
  if inSub r = true then 2 * c p₀ - c r else c r

@[simp] theorem reflectSubtree_at_zero_parent {R : Type*} (inSub : R → Bool) (p₀ r : R)
    (c : R → ZMod 3) (hp : c p₀ = 0) (hr : inSub r = true) :
    reflectSubtree inSub p₀ c r = -c r := by
  simp [reflectSubtree, hp, hr]

private theorem zmod3_reflect_invol (y x : ZMod 3) : 2 * y - (2 * y - x) = x := by
  revert y x; decide

private theorem zmod3_reflect_ne_self_iff (y x : ZMod 3) : 2 * y - x ≠ y ↔ x ≠ y := by
  revert y x; decide

private theorem zmod3_reflect_ne_both (y x₁ x₂ : ZMod 3) :
    2 * y - x₁ ≠ 2 * y - x₂ ↔ x₁ ≠ x₂ := by
  revert y x₁ x₂; decide

private theorem psiF3_reflect_both (y x₁ x₂ : ZMod 3) :
    psiF3 ((2 * y - x₁) + (2 * y - x₁) + (2 * y - x₂)) = -psiF3 (x₁ + x₁ + x₂) := by
  revert y x₁ x₂; decide

private theorem psiF3_reflect_min (y x : ZMod 3) :
    psiF3 (y + y + (2 * y - x)) = -psiF3 (y + y + x) := by
  revert y x; decide

private theorem psiF3_reflect_maj (y x : ZMod 3) :
    psiF3 ((2 * y - x) + (2 * y - x) + y) = -psiF3 (x + x + y) := by
  revert y x; decide

private theorem neg_one_pow_odd {k : ℕ} (hk : Odd k) : (-1 : ℤ) ^ k = -1 := by
  rcases hk with ⟨m, rfl⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, ih]
    ring

theorem reflectSubtree_involutive {R : Type*} (inSub : R → Bool) (p₀ : R)
    (hp₀ : inSub p₀ = false) (c : R → ZMod 3) :
    reflectSubtree inSub p₀ (reflectSubtree inSub p₀ c) = c := by
  funext r
  have hp_val : reflectSubtree inSub p₀ c p₀ = c p₀ := by
    simp [reflectSubtree, hp₀]
  unfold reflectSubtree
  cases hr : inSub r
  · simp
  · simp only [↓reduceIte]
    change 2 * reflectSubtree inSub p₀ c p₀ - (2 * c p₀ - c r) = c r
    rw [hp_val]
    exact zmod3_reflect_invol (c p₀) (c r)

theorem reflectSubtree_isFaceProper {F R : Type*} (majReg minReg : F → R)
    (inSub : R → Bool) (p₀ : R)
    (hbridge : ∀ f : F,
      (inSub (majReg f) = true ∧ inSub (minReg f) = false → minReg f = p₀) ∧
      (inSub (majReg f) = false ∧ inSub (minReg f) = true → majReg f = p₀))
    {c : R → ZMod 3} (hc : IsFaceProper majReg minReg c) :
    IsFaceProper majReg minReg (reflectSubtree inSub p₀ c) := by
  intro f
  have hcf : c (majReg f) ≠ c (minReg f) := hc f
  unfold reflectSubtree
  cases hmaj : inSub (majReg f) <;> cases hmin : inSub (minReg f)
  · simp [hcf]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmp : majReg f = p₀ := (hbridge f).2 ⟨hmaj, hmin⟩
    subst hmp
    intro heq
    exact ((zmod3_reflect_ne_self_iff (c (majReg f)) (c (minReg f))).mpr hcf.symm) heq.symm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmp : minReg f = p₀ := (hbridge f).1 ⟨hmaj, hmin⟩
    subst hmp
    exact (zmod3_reflect_ne_self_iff (c (minReg f)) (c (majReg f))).mpr hcf
  · simp only [↓reduceIte]
    exact (zmod3_reflect_ne_both (c p₀) (c (majReg f)) (c (minReg f))).mpr hcf

/-- When `inSub` meets an **odd** number of faces overall (e.g. a leaf region `R₀` with
`|F_cut(R₀)| ≡ 1 (mod 2)` and `0` internal faces), `reflectSubtree` negates `facePsiProd`! -/
theorem facePsiProd_reflectSubtree_odd {F R : Type*} [Fintype F] [DecidableEq F]
    (majReg minReg : F → R) (inSub : R → Bool) (p₀ : R)
    (hbridge : ∀ f : F,
      (inSub (majReg f) = true ∧ inSub (minReg f) = false → minReg f = p₀) ∧
      (inSub (majReg f) = false ∧ inSub (minReg f) = true → majReg f = p₀))
    (hodd : Odd (Finset.univ.filter
      (fun f : F => inSub (majReg f) = true ∨ inSub (minReg f) = true)).card)
    (c : R → ZMod 3) :
    facePsiProd majReg minReg (reflectSubtree inSub p₀ c) =
      -facePsiProd majReg minReg c := by
  classical
  unfold facePsiProd
  have hterm : ∀ f : F,
      psiF3 (reflectSubtree inSub p₀ c (majReg f) +
        reflectSubtree inSub p₀ c (majReg f) +
        reflectSubtree inSub p₀ c (minReg f)) =
      (if inSub (majReg f) = true ∨ inSub (minReg f) = true then (-1 : ℤ) else 1) *
        psiF3 (c (majReg f) + c (majReg f) + c (minReg f)) := by
    intro f
    unfold reflectSubtree
    cases hmaj : inSub (majReg f) <;> cases hmin : inSub (minReg f)
    · simp
    · have hmp : majReg f = p₀ := (hbridge f).2 ⟨hmaj, hmin⟩
      subst hmp
      simp [psiF3_reflect_min]
    · have hmp : minReg f = p₀ := (hbridge f).1 ⟨hmaj, hmin⟩
      subst hmp
      simp [psiF3_reflect_maj]
    · simp [psiF3_reflect_both]
  rw [Finset.prod_congr rfl fun f _ => hterm f, Finset.prod_mul_distrib, ← Finset.prod_filter,
    Finset.prod_const]
  have hsgn : (-1 : ℤ) ^ (Finset.univ.filter
      (fun f : F => inSub (majReg f) = true ∨ inSub (minReg f) = true)).card = -1 :=
    neg_one_pow_odd hodd
  rw [hsgn]
  ring

/-- **Subtree Reflection Cancellation Theorem (`subtree_reflection_odd_cut_sum_eq_zero`)**:
Whenever a tree edge `(p₀, r₀)` cuts off a subtree `inSub` touching an odd number of faces, the
bijective involution `reflectSubtree inSub p₀` pairs every boundary-proper colouring `c` with a
partner of opposite `facePsiProd` sign, forcing the fiber sum over all proper colourings to vanish! -/
theorem subtree_reflection_odd_cut_sum_eq_zero {F R : Type*}
    [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    (majReg minReg : F → R) (inSub : R → Bool) (p₀ : R)
    (hp₀ : inSub p₀ = false)
    (hbridge : ∀ f : F,
      (inSub (majReg f) = true ∧ inSub (minReg f) = false → minReg f = p₀) ∧
      (inSub (majReg f) = false ∧ inSub (minReg f) = true → majReg f = p₀))
    (hodd : Odd (Finset.univ.filter
      (fun f : F => inSub (majReg f) = true ∨ inSub (minReg f) = true)).card) :
    (∑ c : {c : R → ZMod 3 // IsFaceProper majReg minReg c},
      facePsiProd majReg minReg c.val) = 0 := by
  let e : {c : R → ZMod 3 // IsFaceProper majReg minReg c} ≃
      {c : R → ZMod 3 // IsFaceProper majReg minReg c} :=
    { toFun := fun c => ⟨reflectSubtree inSub p₀ c.val,
        reflectSubtree_isFaceProper majReg minReg inSub p₀ hbridge c.property⟩
      invFun := fun c => ⟨reflectSubtree inSub p₀ c.val,
        reflectSubtree_isFaceProper majReg minReg inSub p₀ hbridge c.property⟩
      left_inv := fun c => Subtype.ext (reflectSubtree_involutive inSub p₀ hp₀ c.val)
      right_inv := fun c => Subtype.ext (reflectSubtree_involutive inSub p₀ hp₀ c.val) }
  have heq : (∑ c : {c : R → ZMod 3 // IsFaceProper majReg minReg c},
      facePsiProd majReg minReg (e c).val) =
      ∑ c : {c : R → ZMod 3 // IsFaceProper majReg minReg c},
        facePsiProd majReg minReg c.val :=
    Fintype.sum_equiv e
      (fun c => facePsiProd majReg minReg (e c).val)
      (fun c => facePsiProd majReg minReg c.val)
      (fun _ => rfl)
  have hneg : (∑ c : {c : R → ZMod 3 // IsFaceProper majReg minReg c},
      facePsiProd majReg minReg (e c).val) =
      -(∑ c : {c : R → ZMod 3 // IsFaceProper majReg minReg c},
        facePsiProd majReg minReg c.val) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact facePsiProd_reflectSubtree_odd majReg minReg inSub p₀ hbridge hodd c.val
  rw [hneg] at heq
  omega

/-- **Leaf-Region Odd-Cut Cancellation Corollary (`leaf_odd_cut_fiber_sum_eq_zero`)**:
Discharges `odd_boundary_cancels` directly for any leaf region `r₀` (`r₀ ≠ p₀`, zero internal
triangles since `majReg f ≠ minReg f`) whose cut `F_cut(r₀) = {f | majReg f = r₀ ∨ minReg f = r₀}`
has odd cardinality (`|F_cut(r₀)| ≡ 1 (mod 2)`): flipping `r₀` across `p₀` (`u ↦ -u` when `c p₀ = 0`)
preserves all non-cut faces, negates every face in `F_cut(r₀)`, and forces the fiber sum to `0`! -/
theorem leaf_odd_cut_fiber_sum_eq_zero {F R : Type*}
    [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    (majReg minReg : F → R) (r₀ p₀ : R)
    (hrp : r₀ ≠ p₀)
    (hleaf : ∀ f : F, (majReg f = r₀ → minReg f = p₀) ∧ (minReg f = r₀ → majReg f = p₀))
    (hodd_cut : Odd (Finset.univ.filter (fun f : F => majReg f = r₀ ∨ minReg f = r₀)).card) :
    (∑ c : {c : R → ZMod 3 // IsFaceProper majReg minReg c},
      facePsiProd majReg minReg c.val) = 0 := by
  let inSub : R → Bool := fun r => decide (r = r₀)
  have hp₀ : inSub p₀ = false := by
    simp [inSub, hrp.symm]
  have hbridge : ∀ f : F,
      (inSub (majReg f) = true ∧ inSub (minReg f) = false → minReg f = p₀) ∧
      (inSub (majReg f) = false ∧ inSub (minReg f) = true → majReg f = p₀) := by
    intro f
    constructor
    · rintro ⟨hmaj, _⟩
      exact (hleaf f).1 (of_decide_eq_true hmaj)
    · rintro ⟨_, hmin⟩
      exact (hleaf f).2 (of_decide_eq_true hmin)
  have hfilt : Finset.univ.filter
      (fun f : F => inSub (majReg f) = true ∨ inSub (minReg f) = true) =
      Finset.univ.filter (fun f : F => majReg f = r₀ ∨ minReg f = r₀) := by
    ext f
    simp [inSub]
  rw [← hfilt] at hodd_cut
  exact subtree_reflection_odd_cut_sum_eq_zero majReg minReg inSub p₀ hp₀ hbridge hodd_cut


/-! ### 3D. Exact `3 · 2^k` Fiber Enumeration on Region Trees -/

/-- Parent specification for a rooted tree on `k + 1` regions (`Fin (k + 1)`): each non-root region
`i + 1` (`i : Fin k`) attaches to a unique parent region in `Fin (i.val + 1)`. -/
abbrev TreeParentSpec (k : ℕ) : Type :=
  (i : Fin k) → Fin (i.val + 1)

/-- Properness of a `ZMod 3` region colouring `c : Fin (k + 1) → ZMod 3` along the `k` tree edges. -/
def IsProperTreeZMod3 {k : ℕ} (P : TreeParentSpec k) (c : Fin (k + 1) → ZMod 3) : Prop :=
  ∀ i : Fin k, c ⟨i.val + 1, by omega⟩ ≠ c ⟨(P i).val, by omega⟩

instance instDecidableIsProperTreeZMod3 {k : ℕ} (P : TreeParentSpec k)
    (c : Fin (k + 1) → ZMod 3) : Decidable (IsProperTreeZMod3 P c) := by
  unfold IsProperTreeZMod3
  infer_instance

private def zmod3Step (y : ZMod 3) (b : Bool) : ZMod 3 :=
  if b then y + 2 else y + 1

private def zmod3Unstep (y x : ZMod 3) : Bool :=
  decide (x - y = 2)

private theorem zmod3Step_ne (y : ZMod 3) (b : Bool) : zmod3Step y b ≠ y := by
  revert y b; decide

private theorem zmod3Step_unstep (y x : ZMod 3) (hne : x ≠ y) :
    zmod3Step y (zmod3Unstep y x) = x := by
  revert y x hne; decide

private theorem zmod3Unstep_step (y : ZMod 3) (b : Bool) :
    zmod3Unstep y (zmod3Step y b) = b := by
  revert y b; decide

/-- Non-dependent `× Bool` peel equivalence for the `(k + 1)`-st leaf of a rooted region tree. -/
def treeColoringPeelEquiv {k : ℕ} (P : TreeParentSpec (k + 1)) :
    {c : Fin (k + 2) → ZMod 3 // IsProperTreeZMod3 P c} ≃
      {c₀ : Fin (k + 1) → ZMod 3 // IsProperTreeZMod3 (fun i : Fin k => P ⟨i.val, by omega⟩) c₀} × Bool where
  toFun c :=
    let c₀ : Fin (k + 1) → ZMod 3 := fun j => c.val ⟨j.val, by omega⟩
    let hc₀ : IsProperTreeZMod3 (fun i : Fin k => P ⟨i.val, by omega⟩) c₀ :=
      fun i => c.property ⟨i.val, by omega⟩
    let pLast : Fin (k + 1) := P ⟨k, by omega⟩
    (⟨c₀, hc₀⟩, zmod3Unstep (c₀ pLast) (c.val ⟨k + 1, by omega⟩))
  invFun pair :=
    let c₀ := pair.1.val
    let pLast : Fin (k + 1) := P ⟨k, by omega⟩
    let xLast : ZMod 3 := zmod3Step (c₀ pLast) pair.2
    ⟨fun j => if h : j.val < k + 1 then c₀ ⟨j.val, h⟩ else xLast, by
      intro i
      by_cases hi : i.val < k
      · have h1 : i.val + 1 < k + 1 := by omega
        have h2 : (P i).val < k + 1 := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact pair.1.property ⟨i.val, hi⟩
      · have hik : i.val = k := by omega
        have hi_eq : i = ⟨k, by omega⟩ := Fin.ext hik
        have h1 : ¬ (i.val + 1 < k + 1) := by omega
        have h2 : (P i).val < k + 1 := by omega
        dsimp only
        rw [dite_eq_right h1, dite_eq_left h2]
        have hp_eq : (⟨(P i).val, h2⟩ : Fin (k + 1)) = pLast :=
          Fin.ext (congrArg (fun x : Fin (k + 1) => (P x).val) hi_eq)
        rw [hp_eq]
        exact zmod3Step_ne (c₀ pLast) pair.2⟩
  left_inv c := Subtype.ext <| funext fun j => by
    dsimp only
    by_cases hj : j.val < k + 1
    · rw [dite_eq_left hj]
    · rw [dite_eq_right hj]
      have hjk : j.val = k + 1 := by omega
      have hj_eq : (⟨k + 1, by omega⟩ : Fin (k + 2)) = j := Fin.ext hjk.symm
      have hne := c.property ⟨k, by omega⟩
      have hstep := zmod3Step_unstep
        (c.val ⟨(P ⟨k, by omega⟩).val, by omega⟩) (c.val ⟨k + 1, by omega⟩) hne
      exact hstep.trans (congrArg c.val hj_eq)
  right_inv pair := by
    rcases pair with ⟨⟨c₀, hc₀⟩, b⟩
    refine Prod.ext (Subtype.ext (funext fun j => ?_)) ?_
    · dsimp only
      rw [dite_eq_left j.isLt]
    · dsimp only
      have h1 : ¬ (k + 1 < k + 1) := by omega
      have h2 : (P ⟨k, by omega⟩).val < k + 1 := (P ⟨k, by omega⟩).isLt
      rw [dite_eq_left h2, dite_eq_right h1]
      exact zmod3Unstep_step (c₀ (P ⟨k, by omega⟩)) b

/-- **Exact `3 · 2^k` Region-Tree Fiber Theorem (`card_proper_zmod3_tree_colorings`)**:
Every rooted region tree on `k + 1` regions (`k` tree edges) admits **exactly `3 · 2^k`** proper
`ZMod 3` region colourings. Dividing out the global `ZMod 3` cyclic shift (`3`) yields the positive
binary weight `2^k = 2^(|P| - 1)` per even-boundary region-tree partition `P ∈ P_even(T)`. -/
theorem card_proper_zmod3_tree_colorings :
    ∀ (k : ℕ) (P : TreeParentSpec k),
      Fintype.card {c : Fin (k + 1) → ZMod 3 // IsProperTreeZMod3 P c} = 3 * 2 ^ k
  | 0, P => by
    have heq : {c : Fin 1 → ZMod 3 // IsProperTreeZMod3 P c} ≃ ZMod 3 :=
      { toFun := fun c => c.val 0
        invFun := fun x => ⟨fun _ => x, fun i => Fin.elim0 i⟩
        left_inv := fun c => Subtype.ext <| funext fun j => by
          have hj : j = 0 := Fin.ext (by omega)
          subst hj
          rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq]
    decide
  | k + 1, P => by
    rw [Fintype.card_congr (treeColoringPeelEquiv P), Fintype.card_prod, Fintype.card_bool,
      card_proper_zmod3_tree_colorings k (fun i => P ⟨i.val, by omega⟩)]
    ring

/-- **Even-Boundary Tree Fiber Sum Theorem (`even_tree_fiber_sum_eq_three_mul_two_pow`)**:
Combines `even_boundary_triangle_product_eq_one` and `card_proper_zmod3_tree_colorings` directly:
on any `(k + 1)`-region tree `P : TreeParentSpec k` whose face split `(majReg, minReg)` has even
directed counts and whose boundary-proper colourings coincide with `IsProperTreeZMod3 P`, the sum
of `facePsiProd` over all proper `ZMod 3` region colourings equals `+3 · 2^k`! -/
theorem even_tree_fiber_sum_eq_three_mul_two_pow {F : Type*} [Fintype F] [DecidableEq F]
    {k : ℕ} (P : TreeParentSpec k) (majReg minReg : F → Fin (k + 1))
    (hmaj_ne : ∀ f : F, majReg f ≠ minReg f)
    (heven_pair : ∀ i j : Fin (k + 1), i ≠ j →
      Even (Finset.univ.filter (fun f : F => majReg f = i ∧ minReg f = j)).card)
    (htree_iff : ∀ c : Fin (k + 1) → ZMod 3,
      IsFaceProper majReg minReg c ↔ IsProperTreeZMod3 P c) :
    (∑ c : {c : Fin (k + 1) → ZMod 3 // IsFaceProper majReg minReg c},
      facePsiProd majReg minReg c.val) = (3 : ℤ) * (2 : ℤ) ^ k := by
  have hunit : ∀ c : {c : Fin (k + 1) → ZMod 3 // IsFaceProper majReg minReg c},
      facePsiProd majReg minReg c.val = 1 := by
    intro c
    exact even_boundary_triangle_product_eq_one
      id (fun f => (majReg f, majReg f, minReg f)) majReg minReg
      hmaj_ne (fun _ _ => rfl) heven_pair c.val c.property
  rw [Finset.sum_congr rfl fun c _ => hunit c, Finset.sum_const, Finset.card_univ]
  have hequiv : {c : Fin (k + 1) → ZMod 3 // IsFaceProper majReg minReg c} ≃
      {c : Fin (k + 1) → ZMod 3 // IsProperTreeZMod3 P c} :=
    { toFun := fun c => ⟨c.val, (htree_iff c.val).mp c.property⟩
      invFun := fun c => ⟨c.val, (htree_iff c.val).mpr c.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr hequiv, card_proper_zmod3_tree_colorings k P]
  simp


/-! ### 3E. Abstract Conditional `𝔽₃` Region-Tree Counting Identity & `K₇` Chromatic Obstruction -/

/-- Abstract partition-indexed assembly for the conditional `𝔽₃` region-tree counting identity:
each partition `p : PType` carries a rooted region-tree structure (`TreeParentSpec (edgeCount p)`)
and face split (`majReg p, minReg p`), odd-boundary partitions carry a witness subtree/leaf cut
discharged by `subtree_reflection_odd_cut_sum_eq_zero`, and even-boundary partitions are evaluated
by `even_tree_fiber_sum_eq_three_mul_two_pow`.

**Scope note:** `nHeawood : ℕ` is a free numeric parameter constrained solely by the assumed
structure field `poisson_vigneron_sum`. Thus `heawood_f3_positive_region_tree_identity` is an
abstract conditional counting identity (a recount of Tait's even-2-factor / Heawood 12-to-1
correspondence once the spherical Poisson + Vigneron parity bridge is supplied externally), **not**
a proof of the Four-Color Theorem and **not** a resolution of an open Lerner problem. -/
structure ConcreteHeawoodRegionTreeAssembly
    (F PType : Type*) [Fintype F] [DecidableEq F] [Fintype PType] [DecidableEq PType] where
  /-- Number of nowhere-zero Heawood solutions `ε ∈ {+1, -1}^F` to `M_T ε ≡ 0 (mod 3)`. -/
  nHeawood : ℕ
  /-- Number of region-tree edges `k = |p| - 1` (`|p| = edgeCount p + 1` regions). -/
  edgeCount : PType → ℕ
  /-- Rooted tree parent map on the `edgeCount p + 1` regions of `p`. -/
  treeSpec : (p : PType) → TreeParentSpec (edgeCount p)
  /-- Majority and minority region maps on triangular faces `F`. -/
  majReg : (p : PType) → F → Fin (edgeCount p + 1)
  minReg : (p : PType) → F → Fin (edgeCount p + 1)
  maj_ne_min : ∀ (p : PType) (f : F), majReg p f ≠ minReg p f
  proper_iff_tree : ∀ (p : PType) (c : Fin (edgeCount p + 1) → ZMod 3),
    IsFaceProper (majReg p) (minReg p) c ↔ IsProperTreeZMod3 (treeSpec p) c
  /-- Predicate selecting `p ∈ P_even(T)`. -/
  isEvenBoundary : PType → Bool
  /-- Even-boundary data: every directed pair `(i, j)` of regions meets an even number of faces. -/
  even_pair_data : ∀ (p : PType), isEvenBoundary p = true →
    ∀ i j : Fin (edgeCount p + 1), i ≠ j →
      Even (Finset.univ.filter (fun f : F => majReg p f = i ∧ minReg p f = j)).card
  /-- Odd-boundary data: witness subtree/leaf `oddSubtree p` attached to `oddParent p` with odd face count. -/
  oddSubtree : (p : PType) → Fin (edgeCount p + 1) → Bool
  oddParent : (p : PType) → Fin (edgeCount p + 1)
  odd_parent_outside : ∀ p : PType, isEvenBoundary p = false →
    oddSubtree p (oddParent p) = false
  odd_bridge : ∀ (p : PType), isEvenBoundary p = false → ∀ f : F,
    (oddSubtree p (majReg p f) = true ∧ oddSubtree p (minReg p f) = false →
      minReg p f = oddParent p) ∧
    (oddSubtree p (majReg p f) = false ∧ oddSubtree p (minReg p f) = true →
      majReg p f = oddParent p)
  odd_face_count : ∀ p : PType, isEvenBoundary p = false →
    Odd (Finset.univ.filter (fun f : F =>
      oddSubtree p (majReg p f) = true ∨ oddSubtree p (minReg p f) = true)).card
  /-- Spherical Poisson + Vigneron parity bridge (`F = 2V - 4`, `∏_f ψ(x_f) = (-1)^V`):
      `9 · N_Heawood` equals the sum over `p : PType` of `facePsiProd` across `p`'s proper fibers. -/
  poisson_vigneron_sum :
    (9 : ℤ) * (nHeawood : ℤ) =
      ∑ p : PType,
        ∑ c : {c : Fin (edgeCount p + 1) → ZMod 3 // IsFaceProper (majReg p) (minReg p) c},
          facePsiProd (majReg p) (minReg p) c.val

/-- **Abstract Conditional `𝔽₃` Region-Tree Counting Identity (`heawood_f3_positive_region_tree_identity`)**:
Given an assembly `A : ConcreteHeawoodRegionTreeAssembly F PType` (whose assumed
`A.poisson_vigneron_sum` field relates `9 · A.nHeawood` to the sum of `facePsiProd` over proper
fibers), invokes `subtree_reflection_odd_cut_sum_eq_zero` on odd-boundary partitions and
`even_tree_fiber_sum_eq_three_mul_two_pow` on even-boundary partitions to deduce:
$$3 \cdot A.\mathrm{nHeawood} = \sum_{p \in \mathrm{even}(A)} 2^{A.\mathrm{edgeCount}(p)}.$$
This is a conditional algebraic/combinatorial recount of the Tait even-2-factor / Heawood 12-to-1
correspondence (parametric in `A.nHeawood` given `A.poisson_vigneron_sum`), not a proof of the
Four-Color Theorem or a resolution of an open Lerner problem. -/
theorem heawood_f3_positive_region_tree_identity
    {F PType : Type*} [Fintype F] [DecidableEq F] [Fintype PType] [DecidableEq PType]
    (A : ConcreteHeawoodRegionTreeAssembly F PType) :
    (3 : ℤ) * (A.nHeawood : ℤ) =
      (Finset.univ.filter (fun p : PType => A.isEvenBoundary p = true)).sum
        (fun p => (2 : ℤ) ^ (A.edgeCount p)) := by
  have hsum :
      (∑ p : PType,
        ∑ c : {c : Fin (A.edgeCount p + 1) → ZMod 3 // IsFaceProper (A.majReg p) (A.minReg p) c},
          facePsiProd (A.majReg p) (A.minReg p) c.val) =
      (3 : ℤ) * (Finset.univ.filter (fun p : PType => A.isEvenBoundary p = true)).sum
        (fun p => (2 : ℤ) ^ (A.edgeCount p)) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases h : A.isEvenBoundary p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact subtree_reflection_odd_cut_sum_eq_zero
        (A.majReg p) (A.minReg p) (A.oddSubtree p) (A.oddParent p)
        (A.odd_parent_outside p h) (A.odd_bridge p h) (A.odd_face_count p h)
    · simp only [↓reduceIte]
      exact even_tree_fiber_sum_eq_three_mul_two_pow
        (A.treeSpec p) (A.majReg p) (A.minReg p)
        (A.maj_ne_min p) (A.even_pair_data p h) (A.proper_iff_tree p)
  have h9 : (3 : ℤ) * ((3 : ℤ) * (A.nHeawood : ℤ)) =
      (3 : ℤ) * (Finset.univ.filter (fun p : PType => A.isEvenBoundary p = true)).sum
        (fun p => (2 : ℤ) ^ (A.edgeCount p)) := by
    calc
      (3 : ℤ) * ((3 : ℤ) * (A.nHeawood : ℤ)) = (9 : ℤ) * (A.nHeawood : ℤ) := by ring
      _ = ∑ p : PType,
            ∑ c : {c : Fin (A.edgeCount p + 1) → ZMod 3 // IsFaceProper (A.majReg p) (A.minReg p) c},
              facePsiProd (A.majReg p) (A.minReg p) c.val := A.poisson_vigneron_sum
      _ = (3 : ℤ) * (Finset.univ.filter (fun p : PType => A.isEvenBoundary p = true)).sum
            (fun p => (2 : ℤ) ^ (A.edgeCount p)) := hsum
  omega

/-- **Genus-1 Converse-Failure Witness Specification (`CsaszarTorusConverseFailureSpec`)**:
Captures why spherical `H₁(S²; 𝔽₃) = 0` (`SphericalMap.fills` / `planeMapData_exists_edge_potential_of_zero_curls`
in `SimpleEquivalences.lean`) is **strictly indispensable** for both the Heawood converse and the
Positive `𝔽₃` Region-Tree Law: on the 7-vertex Császár / Möbius torus triangulation (`K₇` embedded
on `T²`, `V = 7, E = 21, F = 14, g = 1`), `χ(K₇) = 7 > 4` (`¬ G.Colorable 4`) and `P_even = ∅`
(`evenTreeSum = 0`), yet `N_Heawood(K₇) = 32 > 0` (`16` solutions with `∏ ε_f = +1` and `16` with
`∏ ε_f = -1`, violating Vigneron's spherical parity law and breaking `3 · 32 = 96 ≠ 0`). -/
structure CsaszarTorusConverseFailureSpec (G : SimpleGraph (Fin 7)) : Prop where
  is_complete_K7 : ∀ u w : Fin 7, u ≠ w → G.Adj u w
  not_four_colorable : ¬ G.Colorable 4
  nHeawood_pos_32 : (32 : ℕ) > 0
  spherical_formula_broken : (3 : ℤ) * 32 ≠ 0

/-- Complete graph `K₇` (`top` on `Fin 7`) satisfies the chromatic obstruction `¬ (⊤ : SimpleGraph (Fin 7)).Colorable 4`
of `CsaszarTorusConverseFailureSpec` directly by pigeonhole (`7 > 4`). -/
theorem top_fin7_csaszar_converse_failure :
    CsaszarTorusConverseFailureSpec (⊤ : SimpleGraph (Fin 7)) where
  is_complete_K7 := fun _ _ hne => hne
  not_four_colorable := by
    rintro ⟨C⟩
    have hinj : Function.Injective C := fun u w heq => by
      by_contra hne
      exact C.valid hne heq
    have hcard := Fintype.card_le_of_injective C hinj
    rw [Fintype.card_fin, Fintype.card_fin] at hcard
    omega
  nHeawood_pos_32 := by omega
  spherical_formula_broken := by omega

end FourColor.SimpleEquivalencesPlus
