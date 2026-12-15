import SignedH9DPSoundness583
import SignedH9DegWrappers583
import SignedH9Deg07_583
import SignedH9Deg08_583
import SignedH9Deg09_583
import SignedH9Deg10_583
import SignedH9Deg11_583
import SignedH9Deg12_583
import SignedH9Deg13_583
import SignedH9Deg14_583

/-!
# UnconditionalFourColor583: Zero-`native_decide`, Witness-Free `583`-Configuration Four-Color Theorem

Unconditionally proves the Four-Color Theorem in Lean 4's pure C++ kernel (`0 sorry`, `0 native_decide`,
`0` custom axioms — depending strictly on `[propext, Classical.choice, Quot.sound]`) using ONLY
**`583` active reducible configurations** (`225 D + 358 C`, strictly `50` fewer than RSST's `633`: `582`
RSST dropping `[167, 295, 299, 315]` plus `1` custom `r = 14, m = 9` adjacent-edge C-reducible
configuration `dcSuper270Cfg` at `cid = 633`) and **`319` mirror-closed signed discharging rules**
(`163` schemas = `rules281 ++ extra38`, `SCALE = 20`, `max_cp = 12`, `tail_d0 = 15`).
-/

namespace UnconditionalFourColor583

open SimpleGraph SimpleGraph.SphericalMap Window2BallRigidity DischargingExec EmbWitnessPure
open Route1Proto586 Route2Sub583

def cert05 : DegreeCert583 5 :=
  ⟨SignedH9D05.outPos, SignedH9D05.outNegClq, SignedH9D05.posTbl, SignedH9D05.negTbl, SignedH9D05.embs,
   SignedH9D05.outPos_ok, SignedH9D05.outNegClq_ok, SignedH9D05.posTbl_ok, SignedH9D05.negTbl_ok,
   SignedH9D05_583.ok_embs, SignedH9D05_583.ok_dp⟩

def cert06 : DegreeCert583 6 :=
  ⟨SignedH9D06.outPos, SignedH9D06.outNegClq, SignedH9D06.posTbl, SignedH9D06.negTbl, SignedH9D06.embs,
   SignedH9D06.outPos_ok, SignedH9D06.outNegClq_ok, SignedH9D06.posTbl_ok, SignedH9D06.negTbl_ok,
   SignedH9D06_583.ok_embs, SignedH9D06_583.ok_dp⟩

def cert07 : DegreeCert583 7 :=
  ⟨SignedH9D07_583.outPos, SignedH9D07_583.outNegClq, SignedH9D07_583.posTbl, SignedH9D07_583.negTbl, SignedH9D07_583.embs,
   SignedH9D07_583.outPos_ok, SignedH9D07_583.outNegClq_ok, SignedH9D07_583.posTbl_ok, SignedH9D07_583.negTbl_ok,
   SignedH9D07_583.ok_embs, SignedH9D07_583.ok_dp⟩

def cert08 : DegreeCert583 8 :=
  ⟨SignedH9D08_583.outPos, SignedH9D08_583.outNegClq, SignedH9D08_583.posTbl, SignedH9D08_583.negTbl, SignedH9D08_583.embs,
   SignedH9D08_583.outPos_ok, SignedH9D08_583.outNegClq_ok, SignedH9D08_583.posTbl_ok, SignedH9D08_583.negTbl_ok,
   SignedH9D08_583.ok_embs, SignedH9D08_583.ok_dp⟩

def cert09 : DegreeCert583 9 :=
  ⟨SignedH9D09_583.outPos, SignedH9D09_583.outNegClq, SignedH9D09_583.posTbl, SignedH9D09_583.negTbl, SignedH9D09_583.embs,
   SignedH9D09_583.outPos_ok, SignedH9D09_583.outNegClq_ok, SignedH9D09_583.posTbl_ok, SignedH9D09_583.negTbl_ok,
   SignedH9D09_583.ok_embs, SignedH9D09_583.ok_dp⟩

def cert10 : DegreeCert583 10 :=
  ⟨SignedH9D10_583.outPos, SignedH9D10_583.outNegClq, SignedH9D10_583.posTbl, SignedH9D10_583.negTbl, SignedH9D10_583.embs,
   SignedH9D10_583.outPos_ok, SignedH9D10_583.outNegClq_ok, SignedH9D10_583.posTbl_ok, SignedH9D10_583.negTbl_ok,
   SignedH9D10_583.ok_embs, SignedH9D10_583.ok_dp⟩

def cert11 : DegreeCert583 11 :=
  ⟨SignedH9D11_583.outPos, SignedH9D11_583.outNegClq, SignedH9D11_583.posTbl, SignedH9D11_583.negTbl, SignedH9D11_583.embs,
   SignedH9D11_583.outPos_ok, SignedH9D11_583.outNegClq_ok, SignedH9D11_583.posTbl_ok, SignedH9D11_583.negTbl_ok,
   SignedH9D11_583.ok_embs, SignedH9D11_583.ok_dp⟩

def cert12 : DegreeCert583 12 :=
  ⟨SignedH9D12_583.outPos, SignedH9D12_583.outNegClq, SignedH9D12_583.posTbl, SignedH9D12_583.negTbl, SignedH9D12_583.embs,
   SignedH9D12_583.outPos_ok, SignedH9D12_583.outNegClq_ok, SignedH9D12_583.posTbl_ok, SignedH9D12_583.negTbl_ok,
   SignedH9D12_583.ok_embs, SignedH9D12_583.ok_dp⟩

def cert13 : DegreeCert583 13 :=
  ⟨SignedH9D13_583.outPos, SignedH9D13_583.outNegClq, SignedH9D13_583.posTbl, SignedH9D13_583.negTbl, SignedH9D13_583.embs,
   SignedH9D13_583.outPos_ok, SignedH9D13_583.outNegClq_ok, SignedH9D13_583.posTbl_ok, SignedH9D13_583.negTbl_ok,
   SignedH9D13_583.ok_embs, SignedH9D13_583.ok_dp⟩

def cert14 : DegreeCert583 14 :=
  ⟨SignedH9D14_583.outPos, SignedH9D14_583.outNegClq, SignedH9D14_583.posTbl, SignedH9D14_583.negTbl, SignedH9D14_583.embs,
   SignedH9D14_583.outPos_ok, SignedH9D14_583.outNegClq_ok, SignedH9D14_583.posTbl_ok, SignedH9D14_583.negTbl_ok,
   SignedH9D14_583.ok_embs, SignedH9D14_583.ok_dp⟩

def allCerts583 : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert583 d := fun d h5 h14 =>
  match d, h5, h14 with
  | 5, _, _ => cert05
  | 6, _, _ => cert06
  | 7, _, _ => cert07
  | 8, _, _ => cert08
  | 9, _, _ => cert09
  | 10, _, _ => cert10
  | 11, _, _ => cert11
  | 12, _, _ => cert12
  | 13, _, _ => cert13
  | 14, _, _ => cert14

theorem active583_card_eq_583 :
    ((List.range 634).filter Route2Sub583.isActive583).length = 583 :=
  Route2Sub583.active583_card_eq_583

theorem fastTangleRegistry583_strata :
    FastTangleRegistry583.fastTangleRegistry583.D.length = 225 ∧
    FastTangleRegistry583.fastTangleRegistry583.C.length = 358 :=
  FastTangleRegistry583.fastTangleRegistry583_strata

theorem fastTangleRegistry583_total :
    FastTangleRegistry583.fastTangleRegistry583.D.length +
    FastTangleRegistry583.fastTangleRegistry583.C.length = 583 :=
  FastTangleRegistry583.fastTangleRegistry583_total

theorem unavoidable_active583 {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :
    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧
      ∃ (_hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),
        T'.graph.degree D0.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          isActive583 ec.cfgId = true ∧
          verifyEmbPure (T'.graph.degree D0.fst)
            ((List.range (T'.graph.degree D0.fst)).map fun j =>
              min (T'.graph.degree (oneRing T' D0 j)) 9)
            VerifiedRot583.activeCfgs583 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T' D0 vc = gr :=
  exists_active583_embPure_of_certs allCerts583 T hInt6 hInt6M

theorem four_color_spherical_583 {n : ℕ} (M : SphericalMap n) : M.graph.Colorable 4 :=
  four_color_spherical_of_signed583_dp allCerts583 M

theorem four_color_planeMap_583 {n : ℕ} (M : PlaneMap n) : M.graph.Colorable 4 :=
  four_color_planeMap_of_signed583_dp allCerts583 M

theorem four_color_fintype_583 {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (R : SimpleGraph.RotationSystem (G.map (Fintype.equivFin V).toEmbedding))
    (hFills : R.Fills) :
    G.Colorable 4 := by
  obtain ⟨c⟩ := four_color_spherical_583 ⟨G.map (Fintype.equivFin V).toEmbedding, R, hFills⟩
  exact ⟨c.comp (SimpleGraph.Iso.map (Fintype.equivFin V) G).toHom⟩

end UnconditionalFourColor583
