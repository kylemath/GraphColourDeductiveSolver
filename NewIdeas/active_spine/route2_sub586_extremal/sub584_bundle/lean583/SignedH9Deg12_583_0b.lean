import SignedH9Deg12_583Base
import SignedH9Deg12_0

namespace SignedH9D12_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

private abbrev w5_12 : List Nat := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]

private theorem getNatD_w5_12 : ∀ j : Nat, getNatD w5_12 j 5 = 5
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  | _ + 12 => rfl

private theorem pos555_eq : getPosSub posTbl 5 5 5 = getPosSub SignedH9D12.posTbl 5 5 5 := rfl
private theorem neg555_eq : getNegSub negTbl 5 5 5 = getNegSub SignedH9D12.negTbl 5 5 5 := rfl

private theorem buildLargeSecs_w5_eq :
    ∀ (rem : Nat) (accS : List SSecT) (accOff : Nat),
      checkWordSignedDP.buildLargeSecs 12 posTbl negTbl w5_12 rem accS accOff =
      checkWordSignedDP.buildLargeSecs 12 SignedH9D12.posTbl SignedH9D12.negTbl w5_12 rem accS accOff
  | 0, _, _ => rfl
  | rem + 1, accS, accOff => by
      simp only [checkWordSignedDP.buildLargeSecs, getNatD_w5_12, pos555_eq, neg555_eq]
      exact buildLargeSecs_w5_eq rem _ _

private theorem checkWord_w5_eq :
    checkWordSignedDP 12 outPos outNegClq posTbl negTbl embEntries w5_12 =
    checkWordSignedDP 12 SignedH9D12.outPos SignedH9D12.outNegClq SignedH9D12.posTbl SignedH9D12.negTbl SignedH9D12.embEntries w5_12 := by
  unfold checkWordSignedDP
  dsimp only [embEntries]
  cases collectForbidsLoop 12 (w5_12.map fun v => (v, v)) w5_12 (degCountsLinkAux w5_12 0 0 0 0 0) SignedH9D12.embEntries [] with
  | none => rfl
  | some fbs =>
      dsimp only
      rw [buildLargeSecs_w5_eq 12 [] 0]

private theorem try_w5_step (cont : List Nat → Nat → Bool) :
    enumTryValSigned 12 120 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 108 5 cont =
    cont w5_12 120 := rfl

private theorem aux0_w5_step (oP : List OutRule) (oN : List InClique)
    (pT : PosSubTable) (nT : NegSubTable) (eE : List EmbEntry) :
    enumDegSignedDPAux 12 oP oN pT nT eE 120 0 w5_12 120 =
    checkWordSignedDP 12 oP oN pT nT eE w5_12 := by
  have hc : isCanonLinkFast 12 w5_12 = true := by decide +kernel
  unfold enumDegSignedDPAux
  rw [hc]

theorem ok_555555555555 :
    enumTryValSigned 12 120 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 108 5
      (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 0) = true := by
  have h586 := SignedH9D12.ok_555555555555
  rw [try_w5_step, aux0_w5_step] at h586 ⊢
  rw [checkWord_w5_eq]
  exact h586

end SignedH9D12_583
