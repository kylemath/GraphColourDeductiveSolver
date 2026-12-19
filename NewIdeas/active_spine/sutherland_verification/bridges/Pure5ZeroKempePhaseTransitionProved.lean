import Pure5ZeroKempePhaseTransition
import Pure5PhaseTransition
import EulerHomology

open SimpleGraph SimpleGraph.SphericalMap
open FourColor.PlanarSpanFarkas
open FourColor.ZeroKempe.Pure5PhaseTransition

private theorem faceRel_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    (R : RotationSystem G) (d e : G.Dart) :
    R.FaceRelation d e ↔ Relation.EqvGen (fun a b : G.Dart => b = R.next a.symm) d e := by
  constructor
  · intro h; induction h with
    | refl a => exact .refl a
    | step a => exact .rel a (R.faceNext a) rfl
    | symm _ ih => exact .symm _ _ ih
    | trans _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · intro h; induction h with
    | rel a b hab => rw [hab]; exact .step a
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

private def mkSpherical {n : ℕ} (G : SimpleGraph (Fin n)) (next : Equiv.Perm G.Dart)
    (hE : Pure5ZeroKempePhaseTransition.IsEulerSphereMapWith G next) : SphericalMap n :=
  let R : RotationSystem G := ⟨next, hE.2.1, hE.2.2.1⟩
  let eqv : R.Face ≃ (Quotient (Relation.EqvGen.setoid fun a b : G.Dart => b = next a.symm) ⊕
      { _u : Unit // IsEmpty G.Dart }) :=
    Equiv.sumCongr (Quotient.congr (Equiv.refl G.Dart) (faceRel_iff R)) (Equiv.refl _)
  ⟨G, R, FourColor.Main.fills_of_euler_fin R hE.1 ((Nat.card_congr eqv).symm ▸ hE.2.2.2)⟩

private def mkRing {n r : ℕ} (G : SimpleGraph (Fin n)) (next : Equiv.Perm G.Dart) (ρ : ℕ → Fin n)
    (hE : Pure5ZeroKempePhaseTransition.IsEulerSphereMapWith G next)
    (hR : Pure5ZeroKempePhaseTransition.RingFaceData G next r ρ) :
    RingFace (mkSpherical G next hE) r ρ :=
  ⟨hR.pos, hR.per, hR.adj, hR.step, hR.inj⟩

theorem Pure5ZeroKempePhaseTransitionProved.theoremProved :
    Pure5ZeroKempePhaseTransition.Statement :=
  ⟨fun G next ρ hE hR hcol => s8_reducible_zero_kempe (mkSpherical G next hE) (mkRing G next ρ hE hR) hcol,
   fun G next ρ hE hR hcol => h7_reducible_zero_kempe (mkSpherical G next hE) (mkRing G next ρ hE hR) hcol,
   fun G next ρ hE hR hcol => cf7_reducible_zero_kempe (mkSpherical G next hE) (mkRing G next ρ hE hR) hcol⟩
