import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

namespace FourColor633

def IsEulerSphereMap {V : Type*} [Finite V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧
  ∃ next : Equiv.Perm G.Dart,
    (∀ d : G.Dart, (next d).fst = d.fst) ∧
    (∀ d e : G.Dart, d.fst = e.fst → ∃ n : ℕ, (next^[n]) d = e) ∧
    Nat.card V +
      Nat.card (Quotient (Relation.EqvGen.setoid fun d e : G.Dart => e = next d.symm) ⊕
        { _u : Unit // IsEmpty G.Dart }) =
      Nat.card G.edgeSet + 2

def IsPlanarEuler {V : Type*} [Finite V] (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, IsEulerSphereMap (G.induce C.supp)

def Statement.{u} : Prop :=
  (∀ {V : Type u} [Finite V] (G : SimpleGraph V), IsEulerSphereMap G → G.Colorable 4) ∧
  (∀ {V : Type u} [Finite V] (G : SimpleGraph V), IsPlanarEuler G → G.Colorable 4) ∧
  (∀ {V : Type u} [Finite V] (G : SimpleGraph V), IsPlanarEuler G → G.Colorable 5) ∧
  IsEulerSphereMap (⊤ : SimpleGraph (Fin 4)) ∧
  ¬ IsEulerSphereMap (⊤ : SimpleGraph (Fin 5)) ∧
  ¬ IsEulerSphereMap (completeBipartiteGraph (Fin 3) (Fin 3))

end FourColor633
