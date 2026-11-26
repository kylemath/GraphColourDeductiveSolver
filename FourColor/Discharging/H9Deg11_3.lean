import H9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D11
open DampedB2Core H9CircularDP

private theorem p_556555 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_5565565 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 5, 6] 21 5 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565566 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 5, 6] 21 6 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565567 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 5, 6] 21 7 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565568 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 5, 6] 21 8 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565569 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 5, 6] 21 9 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem aux_556556 :
    enumDegDPAux 11 outR inB embReqs 50 5 [5, 5, 6, 5, 5, 6] 21 = true :=
  enumDegDPAux_of_vals p_5565565 p_5565566 p_5565567 p_5565568 p_5565569

private theorem p_556557 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 7 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_556558 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 8 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_556559 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 9 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem aux_55655 :
    enumDegDPAux 11 outR inB embReqs 50 6 [5, 5, 6, 5, 5] 16 = true :=
  enumDegDPAux_of_vals p_556555 (enumTryVal_of_cont aux_556556) p_556557 p_556558 p_556559

private theorem p_5565655 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 5] 21 5 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565656 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 5] 21 6 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565657 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 5] 21 7 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565658 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 5] 21 8 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5565659 :
    enumTryVal 11 50 4 [5, 5, 6, 5, 6, 5] 21 9 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem aux_556565 :
    enumDegDPAux 11 outR inB embReqs 50 5 [5, 5, 6, 5, 6, 5] 21 = true :=
  enumDegDPAux_of_vals p_5565655 p_5565656 p_5565657 p_5565658 p_5565659

private theorem p_556566 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 6 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_556567 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 7 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_556568 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 8 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_556569 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 9 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem aux_55656 :
    enumDegDPAux 11 outR inB embReqs 50 6 [5, 5, 6, 5, 6] 15 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556565) p_556566 p_556567 p_556568 p_556569

private theorem p_55657 :
    enumTryVal 11 50 6 [5, 5, 6, 5] 11 7 (enumDegDPAux 11 outR inB embReqs 50 6) = true := by
  decide +kernel

private theorem p_55658 :
    enumTryVal 11 50 6 [5, 5, 6, 5] 11 8 (enumDegDPAux 11 outR inB embReqs 50 6) = true := by
  decide +kernel

private theorem p_55659 :
    enumTryVal 11 50 6 [5, 5, 6, 5] 11 9 (enumDegDPAux 11 outR inB embReqs 50 6) = true := by
  decide +kernel

private theorem aux_5565 :
    enumDegDPAux 11 outR inB embReqs 50 7 [5, 5, 6, 5] 11 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55655) (enumTryVal_of_cont aux_55656) p_55657 p_55658 p_55659

private theorem p_5566 :
    enumTryVal 11 50 7 [5, 5, 6] 5 6 (enumDegDPAux 11 outR inB embReqs 50 7) = true := by
  decide +kernel

private theorem p_5567 :
    enumTryVal 11 50 7 [5, 5, 6] 5 7 (enumDegDPAux 11 outR inB embReqs 50 7) = true := by
  decide +kernel

private theorem p_5568 :
    enumTryVal 11 50 7 [5, 5, 6] 5 8 (enumDegDPAux 11 outR inB embReqs 50 7) = true := by
  decide +kernel

private theorem p_5569 :
    enumTryVal 11 50 7 [5, 5, 6] 5 9 (enumDegDPAux 11 outR inB embReqs 50 7) = true := by
  decide +kernel

private theorem aux_556 :
    enumDegDPAux 11 outR inB embReqs 50 8 [5, 5, 6] 5 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5565) p_5566 p_5567 p_5568 p_5569

theorem ok_55_6 :
    enumTryVal 11 50 8 [5, 5] 0 6 (enumDegDPAux 11 outR inB embReqs 50 8) = true :=
  (enumTryVal_of_cont aux_556)

private theorem p_557 :
    enumTryVal 11 50 8 [5, 5] 0 7 (enumDegDPAux 11 outR inB embReqs 50 8) = true := by
  decide +kernel

private theorem p_558 :
    enumTryVal 11 50 8 [5, 5] 0 8 (enumDegDPAux 11 outR inB embReqs 50 8) = true := by
  decide +kernel

private theorem p_559 :
    enumTryVal 11 50 8 [5, 5] 0 9 (enumDegDPAux 11 outR inB embReqs 50 8) = true := by
  decide +kernel

theorem ok_55_789 :
    enumTryVal 11 50 8 [5, 5] 0 7 (enumDegDPAux 11 outR inB embReqs 50 8) = true ∧
    enumTryVal 11 50 8 [5, 5] 0 8 (enumDegDPAux 11 outR inB embReqs 50 8) = true ∧
    enumTryVal 11 50 8 [5, 5] 0 9 (enumDegDPAux 11 outR inB embReqs 50 8) = true :=
  ⟨p_557, ⟨p_558, p_559⟩⟩

private theorem p_56 :
    enumTryVal 11 50 9 [5] 0 6 (enumDegDPAux 11 outR inB embReqs 50 9) = true := by
  decide +kernel

private theorem p_57 :
    enumTryVal 11 50 9 [5] 0 7 (enumDegDPAux 11 outR inB embReqs 50 9) = true := by
  decide +kernel

private theorem p_58 :
    enumTryVal 11 50 9 [5] 0 8 (enumDegDPAux 11 outR inB embReqs 50 9) = true := by
  decide +kernel

private theorem p_59 :
    enumTryVal 11 50 9 [5] 0 9 (enumDegDPAux 11 outR inB embReqs 50 9) = true := by
  decide +kernel

theorem ok_5_6789 :
    enumTryVal 11 50 9 [5] 0 6 (enumDegDPAux 11 outR inB embReqs 50 9) = true ∧
    enumTryVal 11 50 9 [5] 0 7 (enumDegDPAux 11 outR inB embReqs 50 9) = true ∧
    enumTryVal 11 50 9 [5] 0 8 (enumDegDPAux 11 outR inB embReqs 50 9) = true ∧
    enumTryVal 11 50 9 [5] 0 9 (enumDegDPAux 11 outR inB embReqs 50 9) = true :=
  ⟨p_56, ⟨p_57, ⟨p_58, p_59⟩⟩⟩

private theorem p_6 :
    enumTryVal 11 50 10 [] 0 6 (enumDegDPAux 11 outR inB embReqs 50 10) = true := by
  decide +kernel

private theorem p_7 :
    enumTryVal 11 50 10 [] 0 7 (enumDegDPAux 11 outR inB embReqs 50 10) = true := by
  decide +kernel

private theorem p_8 :
    enumTryVal 11 50 10 [] 0 8 (enumDegDPAux 11 outR inB embReqs 50 10) = true := by
  decide +kernel

private theorem p_9 :
    enumTryVal 11 50 10 [] 0 9 (enumDegDPAux 11 outR inB embReqs 50 10) = true := by
  decide +kernel

theorem ok_top_6789 :
    enumTryVal 11 50 10 [] 0 6 (enumDegDPAux 11 outR inB embReqs 50 10) = true ∧
    enumTryVal 11 50 10 [] 0 7 (enumDegDPAux 11 outR inB embReqs 50 10) = true ∧
    enumTryVal 11 50 10 [] 0 8 (enumDegDPAux 11 outR inB embReqs 50 10) = true ∧
    enumTryVal 11 50 10 [] 0 9 (enumDegDPAux 11 outR inB embReqs 50 10) = true :=
  ⟨p_6, ⟨p_7, ⟨p_8, p_9⟩⟩⟩

end H9D11
