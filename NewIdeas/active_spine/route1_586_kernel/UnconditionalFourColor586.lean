import SignedH9DPSoundness586
import SignedH9Deg05
import SignedH9Deg06
import SignedH9Deg07
import SignedH9Deg08
import SignedH9Deg09
import SignedH9Deg10
import SignedH9Deg11
import SignedH9Deg12
import SignedH9Deg13
import SignedH9Deg14

/-!
# UnconditionalFourColor586: Zero-`native_decide`, Witness-Free `586`-Configuration Four-Color Theorem

Unconditionally proves the Four-Color Theorem in Lean 4's pure C++ kernel (`0 sorry`, `0 native_decide`,
`0` custom axioms — depending strictly on `[propext, Classical.choice, Quot.sound]`) using ONLY
**`586` active reducible configurations** (`227 D + 359 C`, strictly `47` fewer than RSST's `633`)
and **`281` mirror-closed signed discharging rules** (`144` human-readable `RuleSchema`s at `SCALE = 20`,
weights `{-2, -1, +1, +2, +4}`, zero hex witness trees):

- `d ≥ 15` eliminated unconditionally by `KarpPure281` (`cp5Nat281 ≤ 12`, `by decide +kernel`);
- `5 ≤ d ≤ 14` closed `100%` (`39,629 / 39,629` canonical words) by pure-kernel witness-free signed
  Circular FST DP (`SignedH9Deg05`..`SignedH9Deg14`, `1,201` `topoEmbs`, all `by decide +kernel`);
- Strictly `586`-only reducibility registry (`PureCerts586_00..31` -> `FastTangleCerts586` ->
  `FastTangleRegistry586` (`227 D + 359 C = 586`) -> `VerifiedRotPure586` -> `VerifiedRot586`);
- Zero dependency on `633`'s discharging OR reducibility proofs (`UnconditionalDischarging633`,
  `H9Deg*`, `schemas35`, `PureCerts00..31`, `FastTangleCerts633`, `FastTangleRegistry633`,
  `RotSpecs633`, `VerifiedRotPure633`, `VerifiedRot633`).
-/

namespace UnconditionalFourColor586

open SimpleGraph SimpleGraph.SphericalMap Window2BallRigidity DischargingExec EmbWitnessPure Route1Proto586

def cert05 : DegreeCert586 5 :=
  ⟨SignedH9D05.outPos, SignedH9D05.outNegClq, SignedH9D05.posTbl, SignedH9D05.negTbl, SignedH9D05.embs,
   SignedH9D05.outPos_ok, SignedH9D05.outNegClq_ok, SignedH9D05.posTbl_ok, SignedH9D05.negTbl_ok,
   SignedH9D05.ok_embs, SignedH9D05.ok_dp⟩

def cert06 : DegreeCert586 6 :=
  ⟨SignedH9D06.outPos, SignedH9D06.outNegClq, SignedH9D06.posTbl, SignedH9D06.negTbl, SignedH9D06.embs,
   SignedH9D06.outPos_ok, SignedH9D06.outNegClq_ok, SignedH9D06.posTbl_ok, SignedH9D06.negTbl_ok,
   SignedH9D06.ok_embs, SignedH9D06.ok_dp⟩

def cert07 : DegreeCert586 7 :=
  ⟨SignedH9D07.outPos, SignedH9D07.outNegClq, SignedH9D07.posTbl, SignedH9D07.negTbl, SignedH9D07.embs,
   SignedH9D07.outPos_ok, SignedH9D07.outNegClq_ok, SignedH9D07.posTbl_ok, SignedH9D07.negTbl_ok,
   SignedH9D07.ok_embs, SignedH9D07.ok_dp⟩

def cert08 : DegreeCert586 8 :=
  ⟨SignedH9D08.outPos, SignedH9D08.outNegClq, SignedH9D08.posTbl, SignedH9D08.negTbl, SignedH9D08.embs,
   SignedH9D08.outPos_ok, SignedH9D08.outNegClq_ok, SignedH9D08.posTbl_ok, SignedH9D08.negTbl_ok,
   SignedH9D08.ok_embs, SignedH9D08.ok_dp⟩

def cert09 : DegreeCert586 9 :=
  ⟨SignedH9D09.outPos, SignedH9D09.outNegClq, SignedH9D09.posTbl, SignedH9D09.negTbl, SignedH9D09.embs,
   SignedH9D09.outPos_ok, SignedH9D09.outNegClq_ok, SignedH9D09.posTbl_ok, SignedH9D09.negTbl_ok,
   SignedH9D09.ok_embs, SignedH9D09.ok_dp⟩

def cert10 : DegreeCert586 10 :=
  ⟨SignedH9D10.outPos, SignedH9D10.outNegClq, SignedH9D10.posTbl, SignedH9D10.negTbl, SignedH9D10.embs,
   SignedH9D10.outPos_ok, SignedH9D10.outNegClq_ok, SignedH9D10.posTbl_ok, SignedH9D10.negTbl_ok,
   SignedH9D10.ok_embs, SignedH9D10.ok_dp⟩

def cert11 : DegreeCert586 11 :=
  ⟨SignedH9D11.outPos, SignedH9D11.outNegClq, SignedH9D11.posTbl, SignedH9D11.negTbl, SignedH9D11.embs,
   SignedH9D11.outPos_ok, SignedH9D11.outNegClq_ok, SignedH9D11.posTbl_ok, SignedH9D11.negTbl_ok,
   SignedH9D11.ok_embs, SignedH9D11.ok_dp⟩

def cert12 : DegreeCert586 12 :=
  ⟨SignedH9D12.outPos, SignedH9D12.outNegClq, SignedH9D12.posTbl, SignedH9D12.negTbl, SignedH9D12.embs,
   SignedH9D12.outPos_ok, SignedH9D12.outNegClq_ok, SignedH9D12.posTbl_ok, SignedH9D12.negTbl_ok,
   SignedH9D12.ok_embs, SignedH9D12.ok_dp⟩

def cert13 : DegreeCert586 13 :=
  ⟨SignedH9D13.outPos, SignedH9D13.outNegClq, SignedH9D13.posTbl, SignedH9D13.negTbl, SignedH9D13.embs,
   SignedH9D13.outPos_ok, SignedH9D13.outNegClq_ok, SignedH9D13.posTbl_ok, SignedH9D13.negTbl_ok,
   SignedH9D13.ok_embs, SignedH9D13.ok_dp⟩

def cert14 : DegreeCert586 14 :=
  ⟨SignedH9D14.outPos, SignedH9D14.outNegClq, SignedH9D14.posTbl, SignedH9D14.negTbl, SignedH9D14.embs,
   SignedH9D14.outPos_ok, SignedH9D14.outNegClq_ok, SignedH9D14.posTbl_ok, SignedH9D14.negTbl_ok,
   SignedH9D14.ok_embs, SignedH9D14.ok_dp⟩

/-- Complete `10 / 10` per-degree certificate family (`5 ≤ d ≤ 14`) for the `586`-configuration set. -/
def allCerts586 : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert586 d := fun d h5 h14 =>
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

set_option maxHeartbeats 2000000 in
/-- Pure-kernel proof that `isActive586` selects strictly `586` of the `633` RSST configurations (`47` dropped). -/
theorem active586_card_eq_586 :
    ((List.range 633).filter Route1Proto586.isActive586).length = 586 := by
  decide +kernel

/-- **In-Kernel `586`-Configuration Reducibility Strata (`227 D + 359 C`)**:
Strictly excludes the `47` dropped RSST configurations from `fastTangleRegistry586`. -/
theorem fastTangleRegistry586_strata :
    FastTangleRegistry586.fastTangleRegistry586.D.length = 227 ∧
    FastTangleRegistry586.fastTangleRegistry586.C.length = 359 :=
  FastTangleRegistry586.fastTangleRegistry586_strata

/-- **In-Kernel `586`-Configuration Reducibility Total (`D + C = 586`)**. -/
theorem fastTangleRegistry586_total :
    FastTangleRegistry586.fastTangleRegistry586.D.length +
    FastTangleRegistry586.fastTangleRegistry586.C.length = 586 :=
  FastTangleRegistry586.fastTangleRegistry586_total

/-- **Unconditional `586`-Configuration Unavoidability Theorem**:
Every internally 6-connected spherical triangulation `T` (with `Internally6 T.mirror`) contains an
embedding witness whose configuration ID satisfies `isActive586 ec.cfgId = true` and passes
`verifyEmbPure` strictly against `VerifiedRot586.activeCfgs586` (`47` dropped slots = `none`). -/
theorem unavoidable_active586 {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :
    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧
      ∃ (_hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),
        T'.graph.degree D0.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          isActive586 ec.cfgId = true ∧
          verifyEmbPure (T'.graph.degree D0.fst)
            ((List.range (T'.graph.degree D0.fst)).map fun j =>
              min (T'.graph.degree (oneRing T' D0 j)) 9)
            VerifiedRot586.activeCfgs586 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T' D0 vc = gr :=
  exists_active586_embPure_of_certs allCerts586 T hInt6 hInt6M

/-- **Unconditional Four-Color Theorem (`SphericalMap`, `586` Configurations, `0` `native_decide`)**. -/
theorem four_color_spherical_586 {n : ℕ} (M : SphericalMap n) : M.graph.Colorable 4 :=
  four_color_spherical_of_signed586_dp allCerts586 M

/-- **Unconditional Four-Color Theorem (`PlaneMap`, `586` Configurations, `0` `native_decide`)**. -/
theorem four_color_planeMap_586 {n : ℕ} (M : PlaneMap n) : M.graph.Colorable 4 :=
  four_color_planeMap_of_signed586_dp allCerts586 M

/-- **Universe-Polymorphic `[Fintype V]` Four-Color Theorem (`586` Configurations, `0` `native_decide`)**. -/
theorem four_color_fintype_586 {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (R : SimpleGraph.RotationSystem (G.map (Fintype.equivFin V).toEmbedding))
    (hFills : R.Fills) :
    G.Colorable 4 := by
  obtain ⟨c⟩ := four_color_spherical_586 ⟨G.map (Fintype.equivFin V).toEmbedding, R, hFills⟩
  exact ⟨c.comp (SimpleGraph.Iso.map (Fintype.equivFin V) G).toHom⟩

#print axioms active586_card_eq_586
#print axioms fastTangleRegistry586_strata
#print axioms fastTangleRegistry586_total
#print axioms unavoidable_active586
#print axioms four_color_spherical_586
#print axioms four_color_planeMap_586
#print axioms four_color_fintype_586

end UnconditionalFourColor586
