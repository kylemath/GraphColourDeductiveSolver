import FastTangleRegistry586
import K3SynthDict74
import RotSpecs586
import DischargingData586
import EmbWitnessToRotOcc

/-!
# VerifiedRot586: Verified Rotation Registry & Forward Induction Gate for All 633 Configurations

Connects:
- **Workstream A**: `fastTangleRegistry586` (`249 D + 0 C + 333 CF + 51 CM = 633` RSST
  configurations, with all `79` prime tangle tables synthesized from `SingleRuleK3.K3Prog.seedK3`
  in `K3SynthDict74`),
- **Polymorphic Glue**: `VerifiedRotRegistry fastTangleRegistry586` (`checkRotRegistry = true`),
- **Workstream C**: `EmbWitnessToRotOcc.hasRotOcc_of_verifyEmbPure` + `hasRotOcc_of_mirror`,
- **Forward Induction**: `four_color_of_smaller_gate` + `ClaimGlue.internally6_or_colorable`
  + `VerifiedRotRegistry.colorable_of_hasRotOcc` (zero `MinimalCounterexample` or `by_contra`),
- **PlaneMap Lift**: `SimpleGraph.SphericalMap.ofPlaneMap`.

Zero `sorry`, zero custom axioms.
-/

namespace VerifiedRot586

open SimpleGraph SimpleGraph.SphericalMap
open SimpleGraph.SphericalMap.ClaimGlue (Internally6)
open Window2BallRigidity EmbWitnessPure EmbWitnessToRotOcc DischargingExec FastTangleRegistry586

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> cases h <;> rfl

/-- Verified rotation specifications (`rotFullOK`, `coherB`, `foldSafeX`, `chordOrCycB`)
for all `633` entries of `fastTangleRegistry586`. -/
def checkRot586 : Bool :=
  checkRotRegistry fastTangleRegistry586 rotSpecs586

theorem verifiedRot586_checks_ok :
    (checkRot586 &&
      checkActiveCfgsMatch activeCfgs586 fastTangleRegistry586 rotSpecs586) = true := by
  native_decide

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  DischargingExec.rsst633Configs DischargingExec.activeCfgs586
  SimpleGraph.SphericalMap.rotSpecs586 checkActiveCfgsMatch

theorem checkRot586_ok : checkRot586 = true :=
  bool_and_left verifiedRot586_checks_ok

def verifiedRot586 : VerifiedRotRegistry fastTangleRegistry586 :=
  ⟨rotSpecs586, checkRot586_ok⟩

/-- Every active configuration in `activeCfgs586` matches `rotSpecs586` and `fastTangleRegistry586`. -/
theorem activeCfgs586_match_rot586 :
    checkActiveCfgsMatch activeCfgs586 fastTangleRegistry586 verifiedRot586.specs = true :=
  bool_and_right verifiedRot586_checks_ok

/-- Pure 2-ball embedding unavoidability predicate for `activeCfgs586`:
every `SphericalMap T` with `Internally6 T` and `Internally6 T.mirror` admits (on `T' = T` or
`T' = T.mirror`) a center dart `D0` of degree `≤ 100` and a certificate `ec` accepted by
`verifyEmbPure` whose degree requirements `reqs` hold on `T'` via `b2VarDeg`. -/
def EmbWitnessUnavoidable586 : Prop :=
  ∀ (m : ℕ) (T : SphericalMap m), Internally6 T → Internally6 T.mirror →
    (∃ (D0 : T.Dart) (ec : EmbCert) (reqs : List (ℕ × ℕ)),
      T.graph.degree D0.fst ≤ 100 ∧
      verifyEmbPure (T.graph.degree D0.fst)
        ((List.range (T.graph.degree D0.fst)).map fun j => min (T.graph.degree (oneRing T D0 j)) 9)
        activeCfgs586 ec = some reqs ∧
      (∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T D0 vc = gr)) ∨
    (∃ (D0 : T.mirror.Dart) (ec : EmbCert) (reqs : List (ℕ × ℕ)),
      T.mirror.graph.degree D0.fst ≤ 100 ∧
      verifyEmbPure (T.mirror.graph.degree D0.fst)
        ((List.range (T.mirror.graph.degree D0.fst)).map fun j =>
          min (T.mirror.graph.degree (oneRing T.mirror D0 j)) 9)
        activeCfgs586 ec = some reqs ∧
      (∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T.mirror D0 vc = gr))

theorem hasRotOcc586_of_embWitness {m : ℕ} {T : SphericalMap m}
    (hI6 : Internally6 T) (hI6M : Internally6 T.mirror)
    (hU : EmbWitnessUnavoidable586) :
    verifiedRot586.HasRotOcc T := by
  rcases hU m T hI6 hI6M with
    ⟨D0, ec, reqs, hd100, hemb, hreqs⟩ | ⟨D0, ec, reqs, hd100, hemb, hreqs⟩
  · exact hasRotOcc_of_verifyEmbPure verifiedRot586 activeCfgs586_match_rot586
      hI6 D0 hd100 hemb hreqs
  · exact hasRotOcc_of_mirror verifiedRot586
      (hasRotOcc_of_verifyEmbPure verifiedRot586 activeCfgs586_match_rot586
        hI6M D0 hd100 hemb hreqs)

theorem four_color_spherical_of_embWitness586
    (hU : EmbWitnessUnavoidable586) {n : ℕ} (M : SphericalMap n) :
    M.graph.Colorable 4 :=
  verifiedRot586.four_color_of_rot_unavoidable
    (fun _ _ hI6 hI6M => hasRotOcc586_of_embWitness hI6 hI6M hU) M

theorem four_color_planeMap_of_embWitness586
    (hU : EmbWitnessUnavoidable586) {n : ℕ} (M : PlaneMap n) :
    M.graph.Colorable 4 :=
  four_color_spherical_of_embWitness586 hU (SphericalMap.ofPlaneMap M)

end VerifiedRot586
