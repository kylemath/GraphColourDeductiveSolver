import Mathlib.Combinatorics.SimpleGraph.PlaneMap.MinimalFrame
import SepAll
import DCheckOccWalk

/-!
# ClaimGlue: Forward Strong-Induction Structural Split (`Internally6 ∨ Colorable 4`)

Connects strong induction on vertex support (`SmallerColorable T`) directly to the internally
6-connected minimum-degree-5 class (`Internally6 T`) without assuming a hypothetical minimal
counterexample:

* `noSep_or_colorable`: any triangulated `T` with `SmallerColorable T` either has no separating
  triangle (`NoSep T`) or is directly 4-colourable by splitting along a separating triangle
  (`colorable_of_separating_triangle`).
* `noShortSep_or_colorable`: any `T` with `SmallerColorable T` either has no separating 3-, 4-,
  or non-trivial 5-cycle (`NoShortSepCycle T`) or is directly 4-colourable by Birkhoff splitting
  (`colorable_of_short_separating_cycle`).
* `internally6_or_colorable`: combines both splits so that every connected triangulation of
  minimum degree 5 with `SmallerColorable T` satisfies `Internally6 T ∨ T.graph.Colorable 4`.
-/

namespace SimpleGraph.SphericalMap.ClaimGlue
open VacancySlide VacancyShortFill VacancyIcosahedral VacancyCliqueLift SimpleGraph.SphericalMap
  DCheck DCheck.R2

variable {n : ℕ}

/-- Induction hypothesis on strictly smaller vertex support: every spherical map of strictly
smaller support is 4-colourable. -/
def SmallerColorable (T : SphericalMap n) : Prop :=
  ∀ (m' : ℕ) (N : SphericalMap m'), Nat.card N.graph.support < Nat.card T.graph.support →
    N.graph.Colorable 4

/-- No separating cycle of length `≤ 5` in the Birkhoff sense: a cycle of length `3..5` with a
non-isolated vertex off it on each side (two on each side for length 5). -/
def NoShortSepCycle (T : SphericalMap n) : Prop :=
  ∀ (r : ℕ) (ρ : ℕ → Fin n) (c : T.Face → ZMod 2), Cyc T r ρ → r ≤ 5 → CycPotential T r ρ c →
    BothSides T r ρ c → (r = 5 → BothSides2 T r ρ c) → False

/-- Internally 6-connected triangulations of minimum degree five: the structural class on which
Euler–Kirchhoff discharging exhibits a reducible configuration. -/
structure Internally6 (T : SphericalMap n) : Prop where
  pos : 0 < n
  connected : T.graph.Connected
  triangulated : T.Triangulated
  minDeg : ∀ x, 5 ≤ T.graph.degree x
  noSep : NoSep T
  noShortSep : NoShortSepCycle T

/-- **Forward separating-triangle split**: either `NoSep T` holds, or `T` is 4-colourable from
smaller maps by splitting along a non-facial triangle. -/
theorem noSep_or_colorable {T : SphericalMap n} (htri : T.Triangulated)
    (IH : SmallerColorable T) : NoSep T ∨ T.graph.Colorable 4 := by
  by_cases hns : NoSep T
  · exact Or.inl hns
  · simp only [NoSep, not_forall] at hns
    obtain ⟨x, y, z, hxy, hyz, hzx, hnf⟩ := hns
    exact Or.inr (colorable_of_separating_triangle htri hxy hyz hzx hnf IH)

/-- **Forward short-separating-cycle split (Birkhoff ≤5-cut)**: either `NoShortSepCycle T` holds,
or `T` is 4-colourable from smaller maps by splitting along a separating 3-, 4-, or non-trivial
5-cycle. -/
theorem noShortSep_or_colorable {T : SphericalMap n}
    (IH : SmallerColorable T) : NoShortSepCycle T ∨ T.graph.Colorable 4 := by
  by_cases hNS : NoShortSepCycle T
  · exact Or.inl hNS
  · simp only [NoShortSepCycle, not_forall] at hNS
    obtain ⟨r, ρ, c, C, hr, hc, hs, h5, -⟩ := hNS
    exact Or.inr (colorable_of_short_separating_cycle ⟨C.three, C.per, C.adj, C.inj⟩ hr hc hs h5 IH)

/-- **Forward structural reduction to `Internally6`**: every connected triangulation of minimum
degree 5 whose smaller maps are 4-colourable is either internally 6-connected or already
4-colourable via a ≤5 separating cycle. -/
theorem internally6_or_colorable {T : SphericalMap n}
    (hn : 0 < n) (hconn : T.graph.Connected) (htri : T.Triangulated)
    (hdeg : ∀ x, 5 ≤ T.graph.degree x) (IH : SmallerColorable T) :
    Internally6 T ∨ T.graph.Colorable 4 := by
  rcases noSep_or_colorable htri IH with hns | hcol
  · rcases noShortSep_or_colorable IH with hNS | hcol
    · exact Or.inl ⟨hn, hconn, htri, hdeg, hns, hNS⟩
    · exact Or.inr hcol
  · exact Or.inr hcol

/-- Reduction-ready occurrence of a `DCheck.Conf` in `T`. -/
def OccursW (cf : DCheck18.Conf) (T : SphericalMap n) : Prop :=
  ∃ (G : SphericalMap n) (ρ : ℕ → Fin n) (ι : Fin cf.m → Fin n),
    ConfigOccW T G cf.r cf.m ρ ι (intAdjOf (Conf.of18 cf)) (ringAdjOf (Conf.of18 cf)) ∧
      supportSize G < supportSize T

end SimpleGraph.SphericalMap.ClaimGlue
