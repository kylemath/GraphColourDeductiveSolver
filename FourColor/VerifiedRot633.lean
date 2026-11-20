import FastTangleRegistry633
import K3SynthDict79
import RotSpecs633
import DischargingData633
import EmbWitnessToRotOcc

/-!
# VerifiedRot633: Verified Rotation Registry & Forward Induction Gate for All 633 Configurations

Connects:
- **Workstream A**: `fastTangleRegistry633` (`249 D + 0 C + 333 CF + 51 CM = 633` RSST
  configurations, with all `79` prime tangle tables synthesized from `SingleRuleK3.K3Prog.seedK3`
  in `K3SynthDict79`),
- **Polymorphic Glue**: `VerifiedRotRegistry fastTangleRegistry633` (`checkRotRegistry = true`),
- **Workstream C**: `EmbWitnessToRotOcc.hasRotOcc_of_verifyEmbPure` + `hasRotOcc_of_mirror`,
- **Forward Induction**: `four_color_of_smaller_gate` + `ClaimGlue.internally6_or_colorable`
  + `VerifiedRotRegistry.colorable_of_hasRotOcc` (zero `MinimalCounterexample` or `by_contra`),
- **PlaneMap Lift**: `SimpleGraph.SphericalMap.ofPlaneMap`.

Zero `sorry`, zero custom axioms.
-/

namespace VerifiedRot633

open SimpleGraph SimpleGraph.SphericalMap
open SimpleGraph.SphericalMap.ClaimGlue (Internally6)
open Window2BallRigidity EmbWitnessPure EmbWitnessToRotOcc DischargingExec FastTangleRegistry633

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> cases h <;> rfl

/-- Verified rotation specifications (`rotFullOK`, `coherB`, `foldSafeX`, `chordOrCycB`)
for all `633` entries of `fastTangleRegistry633`. -/
def checkRot633 : Bool :=
  checkRotRegistry fastTangleRegistry633 rotSpecs633

theorem verifiedRot633_checks_ok :
    (checkRot633 &&
      checkActiveCfgsMatch activeCfgs633 fastTangleRegistry633 rotSpecs633) = true := by
  native_decide

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  DischargingExec.rsst633Configs DischargingExec.activeCfgs633
  SimpleGraph.SphericalMap.rotSpecs633 checkActiveCfgsMatch

theorem checkRot633_ok : checkRot633 = true :=
  bool_and_left verifiedRot633_checks_ok

def verifiedRot633 : VerifiedRotRegistry fastTangleRegistry633 :=
  ⟨rotSpecs633, checkRot633_ok⟩

/-- Every active configuration in `activeCfgs633` matches `rotSpecs633` and `fastTangleRegistry633`. -/
theorem activeCfgs633_match_rot633 :
    checkActiveCfgsMatch activeCfgs633 fastTangleRegistry633 verifiedRot633.specs = true :=
  bool_and_right verifiedRot633_checks_ok

/-- Pure 2-ball embedding unavoidability predicate for `activeCfgs633`:
every `SphericalMap T` with `Internally6 T` and `Internally6 T.mirror` admits (on `T' = T` or
`T' = T.mirror`) a center dart `D0` of degree `≤ 100` and a certificate `ec` accepted by
`verifyEmbPure` whose degree requirements `reqs` hold on `T'` via `b2VarDeg`. -/
def EmbWitnessUnavoidable633 : Prop :=
  ∀ (m : ℕ) (T : SphericalMap m), Internally6 T → Internally6 T.mirror →
    (∃ (D0 : T.Dart) (ec : EmbCert) (reqs : List (ℕ × ℕ)),
      T.graph.degree D0.fst ≤ 100 ∧
      verifyEmbPure (T.graph.degree D0.fst)
        ((List.range (T.graph.degree D0.fst)).map fun j => min (T.graph.degree (oneRing T D0 j)) 9)
        activeCfgs633 ec = some reqs ∧
      (∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T D0 vc = gr)) ∨
    (∃ (D0 : T.mirror.Dart) (ec : EmbCert) (reqs : List (ℕ × ℕ)),
      T.mirror.graph.degree D0.fst ≤ 100 ∧
      verifyEmbPure (T.mirror.graph.degree D0.fst)
        ((List.range (T.mirror.graph.degree D0.fst)).map fun j =>
          min (T.mirror.graph.degree (oneRing T.mirror D0 j)) 9)
        activeCfgs633 ec = some reqs ∧
      (∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T.mirror D0 vc = gr))

theorem hasRotOcc633_of_embWitness {m : ℕ} {T : SphericalMap m}
    (hI6 : Internally6 T) (hI6M : Internally6 T.mirror)
    (hU : EmbWitnessUnavoidable633) :
    verifiedRot633.HasRotOcc T := by
  rcases hU m T hI6 hI6M with
    ⟨D0, ec, reqs, hd100, hemb, hreqs⟩ | ⟨D0, ec, reqs, hd100, hemb, hreqs⟩
  · exact hasRotOcc_of_verifyEmbPure verifiedRot633 activeCfgs633_match_rot633
      hI6 D0 hd100 hemb hreqs
  · exact hasRotOcc_of_mirror verifiedRot633
      (hasRotOcc_of_verifyEmbPure verifiedRot633 activeCfgs633_match_rot633
        hI6M D0 hd100 hemb hreqs)

theorem four_color_spherical_of_embWitness633
    (hU : EmbWitnessUnavoidable633) {n : ℕ} (M : SphericalMap n) :
    M.graph.Colorable 4 :=
  verifiedRot633.four_color_of_rot_unavoidable
    (fun _ _ hI6 hI6M => hasRotOcc633_of_embWitness hI6 hI6M hU) M

theorem four_color_planeMap_of_embWitness633
    (hU : EmbWitnessUnavoidable633) {n : ℕ} (M : PlaneMap n) :
    M.graph.Colorable 4 :=
  four_color_spherical_of_embWitness633 hU (SphericalMap.ofPlaneMap M)

end VerifiedRot633
