import Mathlib.Combinatorics.SimpleGraph.PlaneMap.EulerSharp
import TangleCore

/-!
# SphericalKirchhoffKarp: Gauss–Bonnet + Skew-Symmetric Kirchhoff Discharging + 625-State Karp Tail

Proves directly on `SimpleGraph.SphericalMap m`:
1. `spherical_euler_charge_sum_ge_twelve`: Discrete Gauss–Bonnet (`∑ v, (6 - deg v) ≥ 12`) for any
   `Internally6` spherical triangulation, derived from `EulerSharp.twice_edges_add_twelve_le` and
   `SimpleGraph.sum_degrees_eq_twice_card_edges`.
2. `spherical_kirchhoff_exists_pos_discharged_vertex` (and vertex-pair variant): For any dart
   transfer `φ : T.Dart → ℤ` satisfying `∀ d, φ d.symm + φ d = 0` and any `scale_M > 0`, total net
   transfer vanishes (`∑ v, dartNet T φ v = 0`), forcing at least one vertex `v₀ : Fin m` with
   strictly positive discharged charge `scale_M * (6 - deg v₀) + dartNet T φ v₀ > 0`.
3. `karp_tail_eliminates_deg_ge_16`: Formalizes the exact 625-state Bellman–Ford / Karp integer
   potential (`phi625`, `cp3125` from `cert_karp_tail.json`, `scale_M = 2520`, `P = 1512`) and
   proves by telescoping potential sums that every cyclic link sequence of degree `d ≥ 16` has
   discharged upper bound `≤ 15120 - 1008 * d < 0`.

Zero `sorry`, zero custom axioms.
-/

namespace SimpleGraph.SphericalMap

open scoped BigOperators
open Finset

/-! ## 1. Global Gauss–Bonnet Charge Sum (`∑ (6 - deg v) ≥ 12`) -/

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

theorem spherical_euler_charge_sum_ge_twelve {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) :
    (12 : ℤ) ≤ ∑ v : Fin m, (6 - (T.graph.degree v : ℤ)) := by
  let v0 : Fin m := ⟨0, hInt6.pos⟩
  have hd0 : 0 < T.graph.degree v0 := by
    have := hInt6.minDeg v0; omega
  obtain ⟨w, hw⟩ := (T.graph.degree_pos_iff_exists_adj v0).mp hd0
  exact spherical_euler_charge_sum_ge_twelve_of_dart T ⟨(v0, w), hw⟩ hInt6.triangulated

/-! ## 2. Skew-Symmetric Kirchhoff Conservation on `T.Dart` (and Vertex Pairs) -/

/-- Net transfer at vertex `v` from all darts leaving `v` (`d.fst = v`). -/
noncomputable def dartNet {m : ℕ} (T : SphericalMap m) (φ : T.Dart → ℤ) (v : Fin m) : ℤ :=
  ∑ d ∈ Finset.univ.filter (fun d : T.Dart => d.fst = v), φ d

theorem sum_dartNet_eq_sum_darts {m : ℕ} (T : SphericalMap m) (φ : T.Dart → ℤ) :
    (∑ v : Fin m, dartNet T φ v) = ∑ d : T.Dart, φ d := by
  classical
  unfold dartNet
  exact Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset T.Dart))
    (t := (Finset.univ : Finset (Fin m))) (g := fun d : T.Dart => d.fst) (f := φ)
    (fun _ _ => Finset.mem_univ _)

theorem sum_darts_eq_zero_of_skew {m : ℕ} (T : SphericalMap m) (φ : T.Dart → ℤ)
    (hskew : ∀ d : T.Dart, φ d.symm + φ d = 0) :
    (∑ d : T.Dart, φ d) = 0 := by
  classical
  let symmEquiv : T.Dart ≃ T.Dart :=
    ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩
  have hsymm : (∑ d : T.Dart, φ d.symm) = ∑ d : T.Dart, φ d :=
    Fintype.sum_equiv symmEquiv (fun d => φ d.symm) φ (fun _ => rfl)
  have hzero : (∑ d : T.Dart, (φ d.symm + φ d)) = 0 := by
    simp [hskew]
  rw [Finset.sum_add_distrib, hsymm] at hzero
  omega

theorem sum_dartNet_eq_zero_of_skew {m : ℕ} (T : SphericalMap m) (φ : T.Dart → ℤ)
    (hskew : ∀ d : T.Dart, φ d.symm + φ d = 0) :
    (∑ v : Fin m, dartNet T φ v) = 0 := by
  rw [sum_dartNet_eq_sum_darts, sum_darts_eq_zero_of_skew T φ hskew]

/-- **Kirchhoff Positive-Charge Existence Theorem (Dart Form)**:
    For any skew-symmetric dart transfer `φ : T.Dart → ℤ` and `scale_M > 0` on an `Internally6`
    spherical map `T`, some vertex `v₀ : Fin m` ends with strictly positive discharged charge. -/
theorem spherical_kirchhoff_exists_pos_discharged_vertex {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (scale_M : ℤ) (hM : 0 < scale_M)
    (φ : T.Dart → ℤ) (hskew : ∀ d : T.Dart, φ d.symm + φ d = 0) :
    ∃ v₀ : Fin m, 0 < scale_M * (6 - (T.graph.degree v₀ : ℤ)) + dartNet T φ v₀ := by
  classical
  have heuler := spherical_euler_charge_sum_ge_twelve T hInt6
  have hnet0 := sum_dartNet_eq_zero_of_skew T φ hskew
  have htot : scale_M * 12 ≤
      ∑ v : Fin m, (scale_M * (6 - (T.graph.degree v : ℤ)) + dartNet T φ v) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hnet0, add_zero]
    exact Int.mul_le_mul_of_nonneg_left heuler (le_of_lt hM)
  by_contra hAll
  have hAll' : ∀ v : Fin m, scale_M * (6 - (T.graph.degree v : ℤ)) + dartNet T φ v ≤ 0 :=
    fun v => Int.not_lt.mp (fun hv => hAll ⟨v, hv⟩)
  have hle0 : (∑ v : Fin m, (scale_M * (6 - (T.graph.degree v : ℤ)) + dartNet T φ v)) ≤ 0 :=
    Finset.sum_nonpos (fun v _ => hAll' v)
  omega

/-- Vertex-pair skew-symmetric Kirchhoff variant (for 1-hop or 2-hop transfers `Φ u v`). -/
def pairNet {m : ℕ} (Φ : Fin m → Fin m → ℤ) (v : Fin m) : ℤ :=
  ∑ u : Fin m, Φ u v

theorem sum_pairNet_eq_zero_of_skew {m : ℕ} (Φ : Fin m → Fin m → ℤ)
    (hskew : ∀ u v : Fin m, Φ u v + Φ v u = 0) :
    (∑ v : Fin m, pairNet Φ v) = 0 := by
  unfold pairNet
  have hswap : (∑ v : Fin m, ∑ u : Fin m, Φ v u) = ∑ v : Fin m, ∑ u : Fin m, Φ u v :=
    Finset.sum_comm
  have hzero : (∑ v : Fin m, ∑ u : Fin m, (Φ u v + Φ v u)) = 0 := by
    simp [hskew]
  have hsplit : (∑ v : Fin m, ∑ u : Fin m, (Φ u v + Φ v u)) =
      (∑ v : Fin m, ∑ u : Fin m, Φ u v) + (∑ v : Fin m, ∑ u : Fin m, Φ v u) := by
    simp_rw [Finset.sum_add_distrib]
  rw [hsplit, hswap] at hzero
  omega

theorem spherical_kirchhoff_exists_pos_pair_vertex {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (scale_M : ℤ) (hM : 0 < scale_M)
    (Φ : Fin m → Fin m → ℤ) (hskew : ∀ u v : Fin m, Φ u v + Φ v u = 0) :
    ∃ v₀ : Fin m, 0 < scale_M * (6 - (T.graph.degree v₀ : ℤ)) + pairNet Φ v₀ := by
  have heuler := spherical_euler_charge_sum_ge_twelve T hInt6
  have hnet0 := sum_pairNet_eq_zero_of_skew Φ hskew
  have htot : scale_M * 12 ≤
      ∑ v : Fin m, (scale_M * (6 - (T.graph.degree v : ℤ)) + pairNet Φ v) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hnet0, add_zero]
    exact Int.mul_le_mul_of_nonneg_left heuler (le_of_lt hM)
  by_contra hAll
  have hAll' : ∀ v : Fin m, scale_M * (6 - (T.graph.degree v : ℤ)) + pairNet Φ v ≤ 0 :=
    fun v => Int.not_lt.mp (fun hv => hAll ⟨v, hv⟩)
  have hle0 : (∑ v : Fin m, (scale_M * (6 - (T.graph.degree v : ℤ)) + pairNet Φ v)) ≤ 0 :=
    Finset.sum_nonpos (fun v _ => hAll' v)
  omega

/-! ## 3. Exact 625-State Bellman–Ford / Karp Potential Tail (`d ≥ 16`) -/

def scaleM586 : ℤ := 2520
def karpLambda586 : ℤ := 1512

/-- Exact 625-state Bellman–Ford potential `phi_625` from `cert_karp_tail.json`. -/
def phi625 : Array ℤ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

/-- Exact 3,125-entry 5-gram upper bound table `cplus_3125` from `cert_karp_tail.json`. -/
def cp3125 : Array ℤ := #[
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008,
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756,
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  1008, 1008, 1008, 1008, 1008, 252, 252, 252, 252, 252, 0, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  252, 252, 252, 252, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008,
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756,
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  1008, 1008, 1008, 1008, 1008, 252, 252, 252, 252, 252, 0, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  252, 252, 252, 252, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  252, 252, 252, 252, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008,
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756,
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  1008, 1008, 1008, 1008, 1008, 252, 252, 252, 252, 252, 0, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  252, 252, 252, 252, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008,
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756,
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  1008, 1008, 1008, 1008, 1008, 252, 252, 252, 252, 252, 0, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  252, 252, 252, 252, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008, 1008,
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756,
  1512, 1512, 1512, 1512, 1512, 1260, 1260, 1260, 1260, 1260, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  1008, 1008, 1008, 1008, 1008, 252, 252, 252, 252, 252, 0, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 756,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  1260, 1260, 1260, 1260, 1260, 1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  252, 252, 252, 252, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  756, 756, 756, 756, 756, 756, 756, 756, 756, 756, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1008, 1008, 1008, 1008, 1008, 756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 504,
  756, 756, 756, 756, 756, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  504, 504, 504, 504, 504, 504, 504, 504, 504, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

/-- Constant-depth 4-ary/5-ary decision-tree accessors for `phi_625` and `cplus_3125` so
    `decide +kernel` verifies all 3,125 Bellman–Ford inequalities in sub-second kernel time
    with zero `native_decide` axioms! -/
def phiVal : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ :=
  fun x4 : Fin 5 => match x4.val with
    | 0 => fun x3 : Fin 5 => match x3.val with
        | 0 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 1 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 2 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 3 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | _ => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
    | 1 => fun x3 : Fin 5 => match x3.val with
        | 0 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 1 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 2 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 3 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | _ => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
    | 2 => fun x3 : Fin 5 => match x3.val with
        | 0 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 1 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 2 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 3 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | _ => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
    | 3 => fun x3 : Fin 5 => match x3.val with
        | 0 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 1 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 2 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 3 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | _ => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
    | _ => fun x3 : Fin 5 => match x3.val with
        | 0 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 1 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 2 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | 3 => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
        | _ => fun x2 : Fin 5 => match x2.val with
            | 0 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 1 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 2 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | 3 => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0
            | _ => fun x1 : Fin 5 => match x1.val with         | 0 => 0         | 1 => 0         | 2 => 0         | 3 => 0         | _ => 0

def cpVal : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ :=
  fun x5 : Fin 5 => match x5.val with
    | 0 => fun x4 : Fin 5 => match x4.val with
        | 0 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 252           | 1 => 252           | 2 => 252           | 3 => 252           | _ => 252
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 252           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 1 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 252           | 1 => 252           | 2 => 252           | 3 => 252           | _ => 252
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 2 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 3 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | _ => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
    | 1 => fun x4 : Fin 5 => match x4.val with
        | 0 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 252           | 1 => 252           | 2 => 252           | 3 => 252           | _ => 252
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 252           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 1 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 252           | 1 => 252           | 2 => 252           | 3 => 252           | _ => 252
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 2 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 252           | 1 => 252           | 2 => 252           | 3 => 252           | _ => 252
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 3 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | _ => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
    | 2 => fun x4 : Fin 5 => match x4.val with
        | 0 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 252           | 1 => 252           | 2 => 252           | 3 => 252           | _ => 252
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 252           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 1 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 252           | 1 => 252           | 2 => 252           | 3 => 252           | _ => 252
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 2 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 3 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | _ => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
    | 3 => fun x4 : Fin 5 => match x4.val with
        | 0 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 252           | 1 => 252           | 2 => 252           | 3 => 252           | _ => 252
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 252           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 1 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 252           | 1 => 252           | 2 => 252           | 3 => 252           | _ => 252
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 2 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 3 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | _ => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
    | _ => fun x4 : Fin 5 => match x4.val with
        | 0 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1512           | 1 => 1512           | 2 => 1512           | 3 => 1512           | _ => 1512
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 252           | 1 => 252           | 2 => 252           | 3 => 252           | _ => 252
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 252           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 1 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1260           | 1 => 1260           | 2 => 1260           | 3 => 1260           | _ => 1260
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 252           | 1 => 252           | 2 => 252           | 3 => 252           | _ => 252
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 2 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | 3 => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
        | _ => fun x3 : Fin 5 => match x3.val with
            | 0 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 1008           | 1 => 1008           | 2 => 1008           | 3 => 1008           | _ => 1008
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
            | 1 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 756           | 1 => 756           | 2 => 756           | 3 => 756           | _ => 756
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 2 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 504           | 1 => 504           | 2 => 504           | 3 => 504           | _ => 504
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | 3 => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
            | _ => fun x2 : Fin 5 => match x2.val with
                | 0 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 1 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 2 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | 3 => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0
                | _ => fun x1 : Fin 5 => match x1.val with           | 0 => 0           | 1 => 0           | 2 => 0           | 3 => 0           | _ => 0

def karpPotentialCheck : Bool :=
  (List.finRange 5).all fun a =>
  (List.finRange 5).all fun b =>
  (List.finRange 5).all fun c =>
  (List.finRange 5).all fun d =>
  (List.finRange 5).all fun e =>
    decide (cpVal a b c d e + phiVal b c d e - phiVal a b c d ≤ 1512)

theorem karpPotentialCheck_ok : karpPotentialCheck = true := by decide +kernel

theorem karp_step_le_1512 (a b c d e : Fin 5) :
    cpVal a b c d e + phiVal b c d e - phiVal a b c d ≤ 1512 := by
  have h := karpPotentialCheck_ok
  simp only [karpPotentialCheck, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  exact h a b c d e

theorem sum_range_telescope_int (f : ℕ → ℤ) :
    ∀ d : ℕ, (∑ i ∈ Finset.range d, (f (i + 1) - f i)) = f d - f 0
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ, sum_range_telescope_int f d]
    omega

theorem sum_cpVal_le_1512_mul (d : ℕ) (L : ℕ → Fin 5) (hper : ∀ i, L (i + d) = L i) :
    (∑ i ∈ Finset.range d, cpVal (L i) (L (i + 1)) (L (i + 2)) (L (i + 3)) (L (i + 4))) ≤
      1512 * (d : ℤ) := by
  let f : ℕ → ℤ := fun i => phiVal (L i) (L (i + 1)) (L (i + 2)) (L (i + 3))
  have hfper : f d = f 0 := by
    simp only [f]
    have h0 : L d = L 0 := by simpa using hper 0
    have h1 : L (d + 1) = L 1 := by rw [Nat.add_comm]; exact hper 1
    have h2 : L (d + 2) = L 2 := by rw [Nat.add_comm]; exact hper 2
    have h3 : L (d + 3) = L 3 := by rw [Nat.add_comm]; exact hper 3
    rw [h0, h1, h2, h3]
  have htel : (∑ i ∈ Finset.range d, (f (i + 1) - f i)) = 0 := by
    rw [sum_range_telescope_int f d, hfper, sub_self]
  have hstep : ∀ i ∈ Finset.range d,
      cpVal (L i) (L (i + 1)) (L (i + 2)) (L (i + 3)) (L (i + 4)) ≤ 1512 - (f (i + 1) - f i) := by
    intro i _
    have hk := karp_step_le_1512 (L i) (L (i + 1)) (L (i + 2)) (L (i + 3)) (L (i + 4))
    have hf0 : f i = phiVal (L i) (L (i + 1)) (L (i + 2)) (L (i + 3)) := rfl
    have hf1 : f (i + 1) = phiVal (L (i + 1)) (L (i + 2)) (L (i + 3)) (L (i + 4)) := by
      simp only [f, Nat.add_assoc]
    rw [hf0, hf1]
    omega
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_sub_distrib, htel, sub_zero] at hsum
  have hconst : (∑ _i ∈ Finset.range d, (1512 : ℤ)) = 1512 * (d : ℤ) := by
    simp [mul_comm]
  rwa [hconst] at hsum

/-- **Karp Tail Elimination Theorem (`d ≥ 16`)**:
    For any cyclic sequence `L : ℕ → Fin 5` of period `d ≥ 16`, if `net` is bounded above by the
    cyclic 5-gram `cpVal` sum, then `2520 * (6 - d) + net ≤ 15120 - 1008 * d < 0`. -/
theorem karp_tail_eliminates_deg_ge_16 (d : ℕ) (hd : 16 ≤ d) (L : ℕ → Fin 5)
    (hper : ∀ i, L (i + d) = L i) (net : ℤ)
    (hnet : net ≤ ∑ i ∈ Finset.range d,
      cpVal (L i) (L (i + 1)) (L (i + 2)) (L (i + 3)) (L (i + 4))) :
    2520 * (6 - (d : ℤ)) + net ≤ 15120 - 1008 * (d : ℤ) ∧
    2520 * (6 - (d : ℤ)) + net < 0 := by
  have hcp := sum_cpVal_le_1512_mul d L hper
  constructor <;> omega

end SimpleGraph.SphericalMap

#print axioms SimpleGraph.SphericalMap.spherical_euler_charge_sum_ge_twelve
#print axioms SimpleGraph.SphericalMap.spherical_kirchhoff_exists_pos_discharged_vertex
#print axioms SimpleGraph.SphericalMap.spherical_kirchhoff_exists_pos_pair_vertex
#print axioms SimpleGraph.SphericalMap.karpPotentialCheck_ok
#print axioms SimpleGraph.SphericalMap.karp_tail_eliminates_deg_ge_16
