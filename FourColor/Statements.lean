import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Statements: Zero-Trust Pure-`Mathlib` Specification of the Four-Color Theorem

This module imports **only upstream `Mathlib`** (`0` local proof or planar-map files).
A referee need only inspect the 2 definitions and 6 theorem propositions below to verify what is
proved in `FourColor/Main.lean` (`Challenge.lean` + `comparator.json` + `referee_kit/run_kernel_audit.sh`).
-/

namespace FourColor.Statements

/-- A connected finite simple graph `G` embeds on the sphere (`IsEulerSphereMap G`) if its
oriented edges (`G.Dart`) admit a vertex-cyclic permutation `next : Equiv.Perm G.Dart` whose face
orbits (`d ↦ next d.symm`, or one ambient face when `G` is edgeless) satisfy Euler's polyhedral
formula `V + F = E + 2`. -/
def IsEulerSphereMap {V : Type*} [Finite V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧
  ∃ next : Equiv.Perm G.Dart,
    (∀ d : G.Dart, (next d).fst = d.fst) ∧
    (∀ d e : G.Dart, d.fst = e.fst → ∃ n : ℕ, (next^[n]) d = e) ∧
    Nat.card V +
      Nat.card (Quotient (Relation.EqvGen.setoid fun d e : G.Dart => e = next d.symm) ⊕
        { _u : Unit // IsEmpty G.Dart }) =
      Nat.card G.edgeSet + 2

/-- Unembedded finite planarity via Euler's formula `V + F = E + 2` on each connected component. -/
def IsPlanarEuler {V : Type*} [Finite V] (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, IsEulerSphereMap (G.induce C.supp)

/-- **Four-Color Theorem (Connected Euler Form)**: Every finite connected graph with `V + F = E + 2` is 4-colorable. -/
abbrev FourColorEulerStmt.{u} : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V), IsEulerSphereMap G → G.Colorable 4

/-- **Four-Color Theorem (General Finite Planar Form)**: Every finite graph whose components satisfy `V + F = E + 2` is 4-colorable. -/
abbrev FourColorPlanarStmt.{u} : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V), IsPlanarEuler G → G.Colorable 4

/-- **Five-Color Theorem**: Every finite planar graph is 5-colorable. -/
abbrev FiveColorPlanarStmt.{u} : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V), IsPlanarEuler G → G.Colorable 5

/-- **Positive Non-Vacuity (`K₄`)**: The complete graph `K₄` embeds on the sphere (`4 + 4 = 6 + 2`). -/
abbrev NonvacuousK4Stmt : Prop :=
  IsEulerSphereMap (⊤ : SimpleGraph (Fin 4))

/-- **Negative Non-Vacuity (`K₅`)**: Kuratowski's `K₅` does not embed on the sphere. -/
abbrev NonvacuousK5Stmt : Prop :=
  ¬ IsEulerSphereMap (⊤ : SimpleGraph (Fin 5))

/-- **Negative Non-Vacuity (`K₃,₃`)**: Kuratowski's bipartite `K₃,₃` does not embed on the sphere. -/
abbrev NonvacuousK33Stmt : Prop :=
  ¬ IsEulerSphereMap (completeBipartiteGraph (Fin 3) (Fin 3))

end FourColor.Statements
