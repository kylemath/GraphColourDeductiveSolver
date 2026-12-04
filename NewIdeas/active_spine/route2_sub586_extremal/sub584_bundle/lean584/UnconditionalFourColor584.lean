import SignedH9DPSoundness584
import SignedH9Deg07_584
import SignedH9DegWrappers584

/-!
# UnconditionalFourColor584: Zero-`native_decide`, Witness-Free `584`-Configuration Four-Color Theorem

Unconditionally proves the Four-Color Theorem in Lean 4's pure C++ kernel (`0 sorry`, `0 native_decide`,
`0` custom axioms — depending strictly on `[propext, Classical.choice, Quot.sound]`) using ONLY
**`584` active reducible configurations** (`226 D + 358 C`, `584 ⊂ 585 ⊂ 586 ⊂ 633`, strictly `49` fewer
than RSST's `633`, dropping `cid = 299` / `496.22803` and `cid = 315` / `1328.1032`) and **`293`
mirror-closed signed discharging rules** (`150` schemas = `rules281 ++ extra12_77`, `SCALE = 20`,
`max_cp = 12`, `tail_d0 = 15`).
-/

namespace UnconditionalFourColor584

open SimpleGraph SimpleGraph.SphericalMap Window2BallRigidity DischargingExec EmbWitnessPure
open Route1Proto586 Route2Sub584

def cert05 : DegreeCert584 5 :=
  ⟨SignedH9D05.outPos, SignedH9D05.outNegClq, SignedH9D05.posTbl, SignedH9D05.negTbl, SignedH9D05.embs,
   SignedH9D05.outPos_ok, SignedH9D05.outNegClq_ok, SignedH9D05.posTbl_ok, SignedH9D05.negTbl_ok,
   SignedH9D05_584.ok_embs, SignedH9D05_584.ok_dp⟩

def cert06 : DegreeCert584 6 :=
  ⟨SignedH9D06.outPos, SignedH9D06.outNegClq, SignedH9D06.posTbl, SignedH9D06.negTbl, SignedH9D06.embs,
   SignedH9D06.outPos_ok, SignedH9D06.outNegClq_ok, SignedH9D06.posTbl_ok, SignedH9D06.negTbl_ok,
   SignedH9D06_584.ok_embs, SignedH9D06_584.ok_dp⟩

def cert07 : DegreeCert584 7 :=
  ⟨SignedH9D07_584.outPos, SignedH9D07_584.outNegClq, SignedH9D07_584.posTbl, SignedH9D07_584.negTbl, SignedH9D07_584.embs,
   SignedH9D07_584.outPos_ok, SignedH9D07_584.outNegClq_ok, SignedH9D07_584.posTbl_ok, SignedH9D07_584.negTbl_ok,
   SignedH9D07_584.ok_embs, SignedH9D07_584.ok_dp⟩

def cert08 : DegreeCert584 8 :=
  ⟨SignedH9D08.outPos, SignedH9D08.outNegClq, SignedH9D08.posTbl, SignedH9D08.negTbl, SignedH9D08.embs,
   SignedH9D08.outPos_ok, SignedH9D08.outNegClq_ok, SignedH9D08.posTbl_ok, SignedH9D08.negTbl_ok,
   SignedH9D08_584.ok_embs, SignedH9D08_584.ok_dp⟩

def cert09 : DegreeCert584 9 :=
  ⟨SignedH9D09.outPos, SignedH9D09.outNegClq, SignedH9D09.posTbl, SignedH9D09.negTbl, SignedH9D09.embs,
   SignedH9D09.outPos_ok, SignedH9D09.outNegClq_ok, SignedH9D09.posTbl_ok, SignedH9D09.negTbl_ok,
   SignedH9D09_584.ok_embs, SignedH9D09_584.ok_dp⟩

def cert10 : DegreeCert584 10 :=
  ⟨SignedH9D10.outPos, SignedH9D10.outNegClq, SignedH9D10.posTbl, SignedH9D10.negTbl, SignedH9D10.embs,
   SignedH9D10.outPos_ok, SignedH9D10.outNegClq_ok, SignedH9D10.posTbl_ok, SignedH9D10.negTbl_ok,
   SignedH9D10_584.ok_embs, SignedH9D10_584.ok_dp⟩

def cert11 : DegreeCert584 11 :=
  ⟨SignedH9D11.outPos, SignedH9D11.outNegClq, SignedH9D11.posTbl, SignedH9D11.negTbl, SignedH9D11.embs,
   SignedH9D11.outPos_ok, SignedH9D11.outNegClq_ok, SignedH9D11.posTbl_ok, SignedH9D11.negTbl_ok,
   SignedH9D11_584.ok_embs, SignedH9D11_584.ok_dp⟩

def cert12 : DegreeCert584 12 :=
  ⟨SignedH9D12.outPos, SignedH9D12.outNegClq, SignedH9D12.posTbl, SignedH9D12.negTbl, SignedH9D12.embs,
   SignedH9D12.outPos_ok, SignedH9D12.outNegClq_ok, SignedH9D12.posTbl_ok, SignedH9D12.negTbl_ok,
   SignedH9D12_584.ok_embs, SignedH9D12_584.ok_dp⟩

def cert13 : DegreeCert584 13 :=
  ⟨SignedH9D13.outPos, SignedH9D13.outNegClq, SignedH9D13.posTbl, SignedH9D13.negTbl, SignedH9D13.embs,
   SignedH9D13.outPos_ok, SignedH9D13.outNegClq_ok, SignedH9D13.posTbl_ok, SignedH9D13.negTbl_ok,
   SignedH9D13_584.ok_embs, SignedH9D13_584.ok_dp⟩

def cert14 : DegreeCert584 14 :=
  ⟨SignedH9D14.outPos, SignedH9D14.outNegClq, SignedH9D14.posTbl, SignedH9D14.negTbl, SignedH9D14.embs,
   SignedH9D14.outPos_ok, SignedH9D14.outNegClq_ok, SignedH9D14.posTbl_ok, SignedH9D14.negTbl_ok,
   SignedH9D14_584.ok_embs, SignedH9D14_584.ok_dp⟩

/-- Complete `10 / 10` per-degree certificate family (`5 ≤ d ≤ 14`) for the `584`-configuration set. -/
def allCerts584 : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert584 d := fun d h5 h14 =>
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

/-- Pure-kernel proof (`[]` axioms) that `isActive584` selects strictly `584` of the `633` RSST configs (`49` dropped). -/
theorem active584_card_eq_584 :
    ((List.range 633).filter Route2Sub584.isActive584).length = 584 :=
  Route2Sub584.active584_card_eq_584

/-- **In-Kernel `584`-Configuration Reducibility Strata (`226 D + 358 C`)**. -/
theorem fastTangleRegistry584_strata :
    FastTangleRegistry584.fastTangleRegistry584.D.length = 226 ∧
    FastTangleRegistry584.fastTangleRegistry584.C.length = 358 :=
  FastTangleRegistry584.fastTangleRegistry584_strata

/-- **In-Kernel `584`-Configuration Reducibility Total (`D + C = 584`)**. -/
theorem fastTangleRegistry584_total :
    FastTangleRegistry584.fastTangleRegistry584.D.length +
    FastTangleRegistry584.fastTangleRegistry584.C.length = 584 :=
  FastTangleRegistry584.fastTangleRegistry584_total

/-- **Unconditional `584`-Configuration Unavoidability Theorem**:
Every internally 6-connected spherical triangulation `T` (with `Internally6 T.mirror`) contains an
embedding witness whose configuration ID satisfies `isActive584 ec.cfgId = true` and passes
`verifyEmbPure` strictly against `VerifiedRot584.activeCfgs584` (`49` dropped slots = `none`). -/
theorem unavoidable_active584 {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :
    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧
      ∃ (_hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),
        T'.graph.degree D0.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          isActive584 ec.cfgId = true ∧
          verifyEmbPure (T'.graph.degree D0.fst)
            ((List.range (T'.graph.degree D0.fst)).map fun j =>
              min (T'.graph.degree (oneRing T' D0 j)) 9)
            VerifiedRot584.activeCfgs584 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T' D0 vc = gr :=
  exists_active584_embPure_of_certs allCerts584 T hInt6 hInt6M

/-- **Unconditional Four-Color Theorem (`SphericalMap`, `584` Configurations, `0` `native_decide`)**. -/
theorem four_color_spherical_584 {n : ℕ} (M : SphericalMap n) : M.graph.Colorable 4 :=
  four_color_spherical_of_signed584_dp allCerts584 M

/-- **Unconditional Four-Color Theorem (`PlaneMap`, `584` Configurations, `0` `native_decide`)**. -/
theorem four_color_planeMap_584 {n : ℕ} (M : PlaneMap n) : M.graph.Colorable 4 :=
  four_color_planeMap_of_signed584_dp allCerts584 M

/-- **Universe-Polymorphic `[Fintype V]` Four-Color Theorem (`584` Configurations, `0` `native_decide`)**. -/
theorem four_color_fintype_584 {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (R : SimpleGraph.RotationSystem (G.map (Fintype.equivFin V).toEmbedding))
    (hFills : R.Fills) :
    G.Colorable 4 := by
  obtain ⟨c⟩ := four_color_spherical_584 ⟨G.map (Fintype.equivFin V).toEmbedding, R, hFills⟩
  exact ⟨c.comp (SimpleGraph.Iso.map (Fintype.equivFin V) G).toHom⟩

end UnconditionalFourColor584
