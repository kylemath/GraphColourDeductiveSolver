import H9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D11
open DampedB2Core H9CircularDP

private theorem p_5556555 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 5] 22 5 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_55565565 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 5, 6] 27 5 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565566 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 5, 6] 27 6 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565567 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 5, 6] 27 7 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565568 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 5, 6] 27 8 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565569 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 5, 6] 27 9 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5556556 :
    enumDegDPAux 11 outR inB embReqs 50 4 [5, 5, 5, 6, 5, 5, 6] 27 = true :=
  enumDegDPAux_of_vals p_55565565 p_55565566 p_55565567 p_55565568 p_55565569

private theorem p_5556557 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 5] 22 7 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556558 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 5] 22 8 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556559 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 5] 22 9 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem aux_555655 :
    enumDegDPAux 11 outR inB embReqs 50 5 [5, 5, 5, 6, 5, 5] 22 = true :=
  enumDegDPAux_of_vals p_5556555 (enumTryVal_of_cont aux_5556556) p_5556557 p_5556558 p_5556559

private theorem p_55565655 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 6, 5] 27 5 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565656 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 6, 5] 27 6 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565657 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 6, 5] 27 7 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565658 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 6, 5] 27 8 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565659 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 6, 5] 27 9 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5556565 :
    enumDegDPAux 11 outR inB embReqs 50 4 [5, 5, 5, 6, 5, 6, 5] 27 = true :=
  enumDegDPAux_of_vals p_55565655 p_55565656 p_55565657 p_55565658 p_55565659

private theorem p_5556566 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 6] 21 6 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556567 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 6] 21 7 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556568 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 6] 21 8 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556569 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 6] 21 9 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem aux_555656 :
    enumDegDPAux 11 outR inB embReqs 50 5 [5, 5, 5, 6, 5, 6] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5556565) p_5556566 p_5556567 p_5556568 p_5556569

private theorem p_555657 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 5] 17 7 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_555658 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 5] 17 8 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_555659 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 5] 17 9 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem aux_55565 :
    enumDegDPAux 11 outR inB embReqs 50 6 [5, 5, 5, 6, 5] 17 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555655) (enumTryVal_of_cont aux_555656) p_555657 p_555658 p_555659

private theorem p_5556655 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 6, 5] 21 5 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556656 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 6, 5] 21 6 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556657 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 6, 5] 21 7 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556658 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 6, 5] 21 8 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556659 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 6, 5] 21 9 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem aux_555665 :
    enumDegDPAux 11 outR inB embReqs 50 5 [5, 5, 5, 6, 6, 5] 21 = true :=
  enumDegDPAux_of_vals p_5556655 p_5556656 p_5556657 p_5556658 p_5556659

private theorem p_555666 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 6 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_555667 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 7 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_555668 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 8 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_555669 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 9 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem aux_55566 :
    enumDegDPAux 11 outR inB embReqs 50 6 [5, 5, 5, 6, 6] 16 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555665) p_555666 p_555667 p_555668 p_555669

private theorem p_55567 :
    enumTryVal 11 50 6 [5, 5, 5, 6] 11 7 (enumDegDPAux 11 outR inB embReqs 50 6) = true := by
  decide +kernel

private theorem p_55568 :
    enumTryVal 11 50 6 [5, 5, 5, 6] 11 8 (enumDegDPAux 11 outR inB embReqs 50 6) = true := by
  decide +kernel

private theorem p_55569 :
    enumTryVal 11 50 6 [5, 5, 5, 6] 11 9 (enumDegDPAux 11 outR inB embReqs 50 6) = true := by
  decide +kernel

private theorem aux_5556 :
    enumDegDPAux 11 outR inB embReqs 50 7 [5, 5, 5, 6] 11 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55565) (enumTryVal_of_cont aux_55566) p_55567 p_55568 p_55569

theorem ok_555_6 :
    enumTryVal 11 50 7 [5, 5, 5] 6 6 (enumDegDPAux 11 outR inB embReqs 50 7) = true :=
  (enumTryVal_of_cont aux_5556)

private theorem p_5557 :
    enumTryVal 11 50 7 [5, 5, 5] 6 7 (enumDegDPAux 11 outR inB embReqs 50 7) = true := by
  decide +kernel

private theorem p_5558 :
    enumTryVal 11 50 7 [5, 5, 5] 6 8 (enumDegDPAux 11 outR inB embReqs 50 7) = true := by
  decide +kernel

private theorem p_5559 :
    enumTryVal 11 50 7 [5, 5, 5] 6 9 (enumDegDPAux 11 outR inB embReqs 50 7) = true := by
  decide +kernel

theorem ok_555_789 :
    enumTryVal 11 50 7 [5, 5, 5] 6 7 (enumDegDPAux 11 outR inB embReqs 50 7) = true ∧
    enumTryVal 11 50 7 [5, 5, 5] 6 8 (enumDegDPAux 11 outR inB embReqs 50 7) = true ∧
    enumTryVal 11 50 7 [5, 5, 5] 6 9 (enumDegDPAux 11 outR inB embReqs 50 7) = true :=
  ⟨p_5557, ⟨p_5558, p_5559⟩⟩

end H9D11
