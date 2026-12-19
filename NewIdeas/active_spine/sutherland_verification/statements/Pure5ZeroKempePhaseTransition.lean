import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

namespace Pure5ZeroKempePhaseTransition

def IsEulerSphereMapWith {n : ℕ} (G : SimpleGraph (Fin n)) (next : Equiv.Perm G.Dart) : Prop :=
  G.Connected ∧
  (∀ d : G.Dart, (next d).fst = d.fst) ∧
  (∀ d e : G.Dart, d.fst = e.fst → ∃ k : ℕ, (next^[k]) d = e) ∧
  n +
    Nat.card (Quotient (Relation.EqvGen.setoid fun d e : G.Dart => e = next d.symm) ⊕
      { _u : Unit // IsEmpty G.Dart }) =
    Nat.card G.edgeSet + 2

structure RingFaceData {n : ℕ} (G : SimpleGraph (Fin n)) (next : Equiv.Perm G.Dart)
    (r : ℕ) (ρ : ℕ → Fin n) : Prop where
  pos : 0 < r
  per : ∀ t, ρ (t + r) = ρ t
  adj : ∀ t, G.Adj (ρ t) (ρ (t + 1))
  step : ∀ t, next (⟨(ρ t, ρ (t + 1)), adj t⟩ : G.Dart).symm = ⟨(ρ (t + 1), ρ (t + 2)), adj (t + 1)⟩
  inj : ∀ s t, s < r → t < r → ρ s = ρ t → s = t

def ExtendsPatch (r m : ℕ) (ra ia : List (List ℕ)) (κ : Fin r → Fin 4) : Prop :=
  ∃ cInt : Fin m → Fin 4,
    (∀ a : Fin m, ∀ t ∈ ra.getD a.val [], (ht : t < r) → cInt a ≠ κ ⟨t, ht⟩) ∧
    (∀ a b : Fin m, b.val < a.val → b.val ∈ ia.getD a.val [] → cInt a ≠ cInt b)

def s8RA : List (List ℕ) := [[0, 1, 2], [0], [0], [0, 5], [3, 2], [3], [3], [3, 5, 4]]
def s8IA : List (List ℕ) := [[], [0], [1], [2], [0, 1], [1, 2, 4], [2, 3, 5], [3, 6]]

def h7RA : List (List ℕ) := [[], [0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 0]]
def h7IA : List (List ℕ) := [[], [0], [0, 1], [0, 2], [0, 3], [0, 4], [0, 1, 5]]

def cf7RA : List (List ℕ) := [[], [1, 0], [1, 2], [2, 3, 4], [4, 5, 6], [6, 7, 0]]
def cf7IA : List (List ℕ) := [[2, 3, 4, 5, 1], [2, 0, 5], [3, 0, 1], [4, 0, 2], [5, 0, 3], [1, 0, 4]]

def ZeroKempeReducible (r m : ℕ) (ra ia : List (List ℕ)) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (next : Equiv.Perm G.Dart) (ρ : ℕ → Fin n),
    IsEulerSphereMapWith G next →
    RingFaceData G next r ρ →
    (∃ c : Fin n → Fin 4, ∀ u v, G.Adj u v → c u ≠ c v) →
    ∃ c : Fin n → Fin 4,
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      ExtendsPatch r m ra ia (fun i : Fin r => c (ρ i.val))

def Statement : Prop :=
  ZeroKempeReducible 6 8 s8RA s8IA ∧
  ZeroKempeReducible 6 7 h7RA h7IA ∧
  ZeroKempeReducible 8 6 cf7RA cf7IA

end Pure5ZeroKempePhaseTransition
