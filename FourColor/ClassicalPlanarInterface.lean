import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalEquiv
import CGlueMerge
import COccBridge
import DCheckMirror

/-!
# ClassicalPlanarInterface: Single Chokepoint for Classical Planar-Graph Theory

Isolates all **62 background planar-graph modules**—formalizing classical 18th- to
20th-century theorems not yet present in `Mathlib.Combinatorics.SimpleGraph`—behind a single import
boundary so that Layer 4 contains **only** the novel proof components:

1. **Tutte / Mac Lane Planar Carriers & Specification Equivalence (Mac Lane 1937, Tutte 1963):**
   `SimpleGraph.PlaneMap`, `SimpleGraph.SphericalMap`, `SimpleGraph.IsPlanar`,
   `SphericalMap.connected_iff_exists_planeMap_mapIso`, `not_isPlanar_completeGraph_five`, and
   `not_isPlanar_k33`.
2. **Euler's Triangulation Charge Sum (Euler 1752):**
   `spherical_euler_charge_sum_ge_twelve : 12 ≤ ∑ v, (6 - deg v)` on any `Internally6`
   spherical triangulation.
3. **Heawood & Birkhoff Forward Inductive Reductions (Heawood 1890, Birkhoff 1913):**
   `ClaimGlue.internally6_or_colorable : Internally6 T ∨ T.graph.Colorable 4` (low-degree Kempe
   extension, triangulation completion, and separating `3`-, `4`-, and non-trivial `5`-ring splits),
   plus orientation reflection `SphericalMap.mirror` (`DCheckMirror`).
4. **Classical Kempe-Chain & Spoke-Contraction Replacement (Kempe 1879, Birkhoff 1913, RSST 1997):**
   Catalan non-crossing Kempe closure (`DCheckSound.GoodT`, `DCheckR2D`, `DCheckR2C`) and loop-free
   fold-safe (`CGlue`) / merged-ring (`CGlueMerge`) C-reducibility replacements.

Every Layer-4 module accesses Layers 1–3 **exclusively** through `ClassicalPlanarInterface`
(verified as a strict 1-module vertex cut by `referee_kit/verify_standalone.py`).
-/

namespace SimpleGraph.SphericalMap

open scoped BigOperators
open Finset

/-- **Euler's Triangulation Charge Formula (Euler 1752)**:
For any non-empty triangulated spherical map `T` on `Fin m`, the discrete curvature sum
`∑ v, (6 - deg v)` is at least `+12` (equivalently, average vertex degree is `< 6`). -/
theorem spherical_euler_charge_sum_ge_twelve_of_dart {m : ℕ} (T : SphericalMap m)
    (d : T.Dart) (htri : T.Triangulated) :
    (12 : ℤ) ≤ ∑ v : Fin m, (6 - (T.graph.degree v : ℤ)) := by
  classical
  have htriF : ∀ f : T.Face, T.rotation.faceLength f = 3 := by
    intro f
    rcases f with q | ⟨_, hEmpty⟩
    · exact Quotient.inductionOn q (fun e => htri e)
    · exact (hEmpty.false d).elim
  have hE : 2 * T.graph.edgeFinset.card + 12 ≤ 6 * m :=
    T.twice_edges_add_twelve_le d htriF
  have hdeg : ∑ v : Fin m, T.graph.degree v = 2 * T.graph.edgeFinset.card :=
    T.graph.sum_degrees_eq_twice_card_edges
  have hcast : ∑ v : Fin m, (T.graph.degree v : ℤ) = 2 * (T.graph.edgeFinset.card : ℤ) := by
    have h1 : ((∑ v : Fin m, T.graph.degree v : ℕ) : ℤ) = ∑ v : Fin m, (T.graph.degree v : ℤ) := by
      push_cast; rfl
    rw [← h1, hdeg]; push_cast; rfl
  have hsub : ∑ v : Fin m, (6 - (T.graph.degree v : ℤ)) =
      6 * (m : ℤ) - ∑ v : Fin m, (T.graph.degree v : ℤ) := by
    rw [Finset.sum_sub_distrib]
    simp [mul_comm]
  have hE' : 2 * (T.graph.edgeFinset.card : ℤ) + 12 ≤ 6 * (m : ℤ) := by exact_mod_cast hE
  rw [hsub, hcast]
  omega

/-- **Euler's Charge Sum on `Internally6` Triangulations**: `∑ v, (6 - deg v) ≥ 12`. -/
theorem spherical_euler_charge_sum_ge_twelve {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) :
    (12 : ℤ) ≤ ∑ v : Fin m, (6 - (T.graph.degree v : ℤ)) := by
  let v0 : Fin m := ⟨0, hInt6.pos⟩
  have hd0 : 0 < T.graph.degree v0 := by
    have := hInt6.minDeg v0; omega
  obtain ⟨w, hw⟩ := (T.graph.degree_pos_iff_exists_adj v0).mp hd0
  exact spherical_euler_charge_sum_ge_twelve_of_dart T ⟨(v0, w), hw⟩ hInt6.triangulated

end SimpleGraph.SphericalMap
