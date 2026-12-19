import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

namespace G132ZeroKempeWall

open scoped BigOperators
attribute [local instance] Classical.propDecidable

def IsEulerSphereMapWith (G : SimpleGraph (Fin 132)) (next : Equiv.Perm G.Dart) : Prop :=
  G.Connected ∧
  (∀ d : G.Dart, (next d).fst = d.fst) ∧
  (∀ d e : G.Dart, d.fst = e.fst → ∃ n : ℕ, (next^[n]) d = e) ∧
  132 +
    Nat.card (Quotient (Relation.EqvGen.setoid fun d e : G.Dart => e = next d.symm) ⊕
      { _u : Unit // IsEmpty G.Dart }) =
    Nat.card G.edgeSet + 2

structure NCPartition (r : ℕ) where
  rep : Fin r → Fin r
  rep_le : ∀ i, rep i ≤ i
  rep_idem : ∀ i, rep (rep i) = rep i
  nonCrossing : ∀ i j k l : Fin r, i < j → j < k → k < l →
    rep i = rep k → rep j = rep l → rep i = rep j

def ProperRingColoring (r q : ℕ) (κ : Fin r → Fin q) : Prop :=
  ∀ i : Fin r, κ i ≠ κ ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩

def NCPartition.Proper {r : ℕ} (π : NCPartition r) : Prop :=
  ∀ i : Fin r, π.rep i ≠ π.rep ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩

noncomputable def ncBasisVec {r q : ℕ} (π : NCPartition r) (κ : Fin r → Fin q) : ℤ :=
  if ∀ i : Fin r, κ i = κ (π.rep i) then 1 else 0

def S0_disk (G : SimpleGraph (Fin 132)) (I : Finset (Fin 132)) (r : ℕ) (ρ : ℕ → Fin 132) :
    (Fin r → Fin 4) → Prop :=
  fun κ => ∃ c : Fin 132 → Fin 4,
    (∀ t : Fin r, c (ρ t.val) = κ t) ∧
    (∀ u v : Fin 132, G.Adj u v → (u ∈ I ∨ v ∈ I) → c u ≠ c v)

structure Deg14Disk (G : SimpleGraph (Fin 132)) [DecidableRel G.Adj]
    (next : Equiv.Perm G.Dart) (r : ℕ) where
  I : Finset (Fin 132)
  nonempty : I.Nonempty
  deg_le_14 : ∀ v ∈ I, G.degree v ≤ 14
  ρ : ℕ → Fin 132
  r_pos : 3 ≤ r
  per : ∀ t, ρ (t + r) = ρ t
  inj : ∀ s t, s < r → t < r → ρ s = ρ t → s = t
  ring_disjoint : ∀ t, ρ t ∉ I
  ring_adj : ∀ t, G.Adj (ρ t) (ρ (t + 1))
  nbr_on_ring : ∀ v ∈ I, ∀ w, G.Adj v w → w ∈ I ∨ ∃ t < r, ρ t = w
  ring_sector : ∀ t, ∃ m : ℕ, 2 ≤ m ∧
    (next^[m] ⟨(ρ (t + 1), ρ t), (ring_adj t).symm⟩).snd = ρ (t + 2) ∧
    (∀ j, 0 < j → j < m → (next^[j] ⟨(ρ (t + 1), ρ t), (ring_adj t).symm⟩).snd ∈ I) ∧
    (∀ w, G.Adj (ρ (t + 1)) w → w ∈ I →
      ∃ j, 0 < j ∧ j < m ∧ (next^[j] ⟨(ρ (t + 1), ρ t), (ring_adj t).symm⟩).snd = w)

def Statement : Prop :=
  ∃ (G : SimpleGraph (Fin 132)) (_ : DecidableRel G.Adj) (next : Equiv.Perm G.Dart),
    IsEulerSphereMapWith G next ∧
    G.Colorable 4 ∧
    (∀ v : Fin 132, G.degree v = 5 ∨ G.degree v = 15) ∧
    Nonempty (Deg14Disk G next 5) ∧
    Nonempty (Deg14Disk G next 13) ∧
    (∀ (r : ℕ) (D : Deg14Disk G next r),
      ¬ ∃ w : (Fin r → Fin 4) → ℚ,
        (∀ κ, ¬ ProperRingColoring r 4 κ → w κ = 0) ∧
        (∀ π : NCPartition r, π.Proper →
          ∑ κ : Fin r → Fin 4, w κ * (ncBasisVec π κ : ℚ) = 0) ∧
        (∀ κ : Fin r → Fin 4, ProperRingColoring r 4 κ → ¬ S0_disk G D.I r D.ρ κ → 0 < w κ)) ∧
    (∀ (r : ℕ) (D : Deg14Disk G next r),
      ¬ ∃ w : (Fin r → Fin 4) → ℝ,
        (∀ κ, ¬ ProperRingColoring r 4 κ → w κ = 0) ∧
        (∀ π : NCPartition r, π.Proper →
          ∑ κ : Fin r → Fin 4, w κ * (ncBasisVec π κ : ℝ) = 0) ∧
        (∀ κ : Fin r → Fin 4, ProperRingColoring r 4 κ → ¬ S0_disk G D.I r D.ρ κ → 0 < w κ))

end G132ZeroKempeWall
