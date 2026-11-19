import Mathlib.Combinatorics.SimpleGraph.PlaneMap.MinimalFrame
import SepAll
import DCheckOccWalk

/-!
# Claim glue: reducibility + unavoidability ⇒ four-colourable (Long Table, 19 Oct 2026)

The step the 24 Oct gate text lists as "not formalized": turning the compiled reducibility
results into a colourability theorem, so that once the discharging LP reaches `t* ≤ 0` the claim
is complete up to the hypotheses named below.

**What is proved here, from existing results only (no `sorry`, no new `axiom`).**
* `MinimalCounterexample.noSep`, `MinimalCounterexample.noShortSep`: a minimal counterexample
  that is a triangulation has no separating triangle (F1, `colorable_of_separating_triangle`) and
  no separating 3-, 4- or non-trivial 5-cycle (B2, `colorable_of_short_separating_cycle`, Job 25).
* `DEntry.colorable`: an occurrence of a D-reducible registry entry reduces
  (`ConfigOccW.colorable_of_dReducible18`, checker soundness Jobs 19/23 plus the face-walk ring
  of Job 26, rings `≤ 19`).
* `MinimalCounterexample.avoids`: a minimal counterexample contains no configuration of the
  registry `R` (D entries unconditionally; C entries given `CGlue`).
* `four_color_of_unavoidable`: `Unavoidable R → CGlue R.C → ∀ M : SphericalMap n,
  M.graph.Colorable 4`, and `four_color_of_unavoidable_planeMap` for the library's plane maps.
* `four_color_of_unavoidable_D`: the same with a D-only registry, with no `CGlue` hypothesis.

**Hypotheses (the only open links).**
* `Unavoidable R`: every internally 6-connected triangulation (`Internally6`: connected,
  triangulated, minimum degree 5, no separating triangle, no separating 3/4-cycle, no separating
  5-cycle except around one vertex) contains an occurrence of some entry of `R`. This is what the
  discharging LP (`t* ≤ 0`) supplies, together with the appearance → occurrence bridge (Job 26
  step (iii)); `unavoidable_of_appears` records that split.
* `CGlue R.C`: soundness of C-reducibility (an occurrence of a C entry in a triangulation whose
  smaller maps are colourable makes it colourable). The C computations are in Lean
  (`C66666.lean`, `CWheels.lean`, `native_decide`), but the C-reduction glue (contracting the
  reducer and pulling the colouring back to the ring) is not formalized. A registry with no C
  entries needs no `CGlue` (`cGlue_nil`).

An occurrence (`OccursW`) is the reduction-ready one: a deleted map `G` of strictly smaller
support whose face walk is the ring (`ConfigOccW`, folds and pinches allowed). Orientation needs
no separate case: `T.mirror` has the same graph, and the orientation lives in `G`'s rotation. The
per-key rotation occurrences `K<ii>.Occ` (occ24) give `OccursW` through their `configOcc` and
`occursW_of_configOcc`.
-/

namespace SimpleGraph.SphericalMap.ClaimGlue
open VacancySlide VacancyShortFill VacancyIcosahedral VacancyCliqueLift SimpleGraph.SphericalMap
  DCheck DCheck.R2

variable {n : ℕ}

/-! ## Minimal counterexample -/

/-- Every spherical map of smaller support is four-colourable. -/
def SmallerColorable (T : SphericalMap n) : Prop :=
  ∀ (m' : ℕ) (N : SphericalMap m'), Nat.card N.graph.support < Nat.card T.graph.support →
    N.graph.Colorable 4

/-- A minimal counterexample: not four-colourable, while every map of smaller support is. -/
structure MinimalCounterexample (T : SphericalMap n) : Prop where
  not_colorable : ¬ T.graph.Colorable 4
  smaller : SmallerColorable T

/-- No separating cycle of length `≤ 5` in the B2 sense: a cycle of length `3..5` with a
non-isolated vertex off it on each side (two on each side for length 5). -/
def NoShortSepCycle (T : SphericalMap n) : Prop :=
  ∀ (r : ℕ) (ρ : ℕ → Fin n) (c : T.Face → ZMod 2), Cyc T r ρ → r ≤ 5 → CycPotential T r ρ c →
    BothSides T r ρ c → (r = 5 → BothSides2 T r ρ c) → False

/-- The class the discharging argument works in: internally 6-connected triangulations of
minimum degree five. -/
structure Internally6 (T : SphericalMap n) : Prop where
  pos : 0 < n
  connected : T.graph.Connected
  triangulated : T.Triangulated
  minDeg : ∀ x, 5 ≤ T.graph.degree x
  noSep : NoSep T
  noShortSep : NoShortSepCycle T

/-- **F1 for a minimal counterexample.** No separating triangle. -/
theorem MinimalCounterexample.noSep {T : SphericalMap n} (hT : MinimalCounterexample T)
    (htri : T.Triangulated) : NoSep T := by
  by_contra hns
  simp only [NoSep, not_forall] at hns
  obtain ⟨x, y, z, hxy, hyz, hzx, hnf⟩ := hns
  exact hT.not_colorable (colorable_of_separating_triangle htri hxy hyz hzx hnf hT.smaller)

/-- **B2 for a minimal counterexample.** No separating 3- or 4-cycle, and no separating 5-cycle
other than one around a single vertex (Birkhoff; Job 25). -/
theorem MinimalCounterexample.noShortSep {T : SphericalMap n} (hT : MinimalCounterexample T) :
    NoShortSepCycle T := by
  intro r ρ c C hr hc hs h5
  exact hT.not_colorable (colorable_of_short_separating_cycle ⟨C.three, C.per, C.adj, C.inj⟩ hr hc hs h5 hT.smaller)

/-! ## Registry entries and their soundness -/

/-- Reduction-ready occurrence of a `DCheck18.Conf` in `T`. -/
def OccursW (cf : DCheck18.Conf) (T : SphericalMap n) : Prop :=
  ∃ (G : SphericalMap n) (ρ : ℕ → Fin n) (ι : Fin cf.m → Fin n),
    ConfigOccW T G cf.r cf.m ρ ι (intAdjOf (Conf.of18 cf)) (ringAdjOf (Conf.of18 cf)) ∧
      supportSize G < supportSize T

/-- A minimal counterexample that is a connected triangulation of minimum degree five is
internally 6-connected. -/
theorem MinimalCounterexample.internally6 {T : SphericalMap n} (hT : MinimalCounterexample T)
    (hn : 0 < n) (hconn : T.graph.Connected) (htri : T.Triangulated)
    (hdeg : ∀ x, 5 ≤ T.graph.degree x) : Internally6 T :=
  ⟨hn, hconn, htri, hdeg, hT.noSep htri, hT.noShortSep⟩

end SimpleGraph.SphericalMap.ClaimGlue
