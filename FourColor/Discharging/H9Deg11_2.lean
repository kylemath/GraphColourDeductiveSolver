import H9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D11
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 11 50 7 [5, 5, 6] 5 7 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true ∧
    enumTryVal 11 50 8 [5, 5] 0 9 (enumDegDPAux 11 outR inBClq embReqs 50 8) = true ∧
    enumTryVal 11 50 10 [] 0 6 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true := by
  decide +kernel

theorem ok_5567 :
    enumTryVal 11 50 7 [5, 5, 6] 5 7 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true :=
  pruned_ok.1

theorem ok_559 :
    enumTryVal 11 50 8 [5, 5] 0 9 (enumDegDPAux 11 outR inBClq embReqs 50 8) = true :=
  pruned_ok.2.1

theorem ok_6 :
    enumTryVal 11 50 10 [] 0 6 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true :=
  pruned_ok.2.2

theorem ok_55555656 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 5] 29 6 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

theorem ok_55555657 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 5] 29 7 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556565 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 6] 27 5 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556566 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 6] 27 6 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556567 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 6] 27 7 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556568 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 6] 27 8 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556569 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 5, 6] 27 9 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5555656 :
    enumDegDPAux 11 outR inBClq embReqs 50 4 [5, 5, 5, 5, 6, 5, 6] 27 = true :=
  enumDegDPAux_of_vals p_55556565 p_55556566 p_55556567 p_55556568 p_55556569

theorem ok_5555656 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 5] 23 6 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true :=
  (enumTryVal_of_cont aux_5555656)

theorem ok_5555657 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 5] 23 7 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

theorem ok_5555658 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 5] 23 8 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_55556655 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 6, 5] 27 5 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556656 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 6, 5] 27 6 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556657 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 6, 5] 27 7 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556658 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 6, 5] 27 8 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55556659 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 6, 6, 5] 27 9 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5555665 :
    enumDegDPAux 11 outR inBClq embReqs 50 4 [5, 5, 5, 5, 6, 6, 5] 27 = true :=
  enumDegDPAux_of_vals p_55556655 p_55556656 p_55556657 p_55556658 p_55556659

private theorem p_5555666 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 6] 22 6 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555667 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 6] 22 7 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555668 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 6] 22 8 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555669 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 6, 6] 22 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem aux_555566 :
    enumDegDPAux 11 outR inBClq embReqs 50 5 [5, 5, 5, 5, 6, 6] 22 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5555665) p_5555666 p_5555667 p_5555668 p_5555669

theorem ok_555566 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 6 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true :=
  (enumTryVal_of_cont aux_555566)

private theorem p_55565655 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 6, 5] 27 5 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565656 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 6, 5] 27 6 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565657 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 6, 5] 27 7 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565658 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 6, 5] 27 8 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem p_55565659 :
    enumTryVal 11 50 3 [5, 5, 5, 6, 5, 6, 5] 27 9 (enumDegDPAux 11 outR inBClq embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5556565 :
    enumDegDPAux 11 outR inBClq embReqs 50 4 [5, 5, 5, 6, 5, 6, 5] 27 = true :=
  enumDegDPAux_of_vals p_55565655 p_55565656 p_55565657 p_55565658 p_55565659

private theorem p_5556566 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 6] 21 6 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556567 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 6] 21 7 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556568 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 6] 21 8 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556569 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 6] 21 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem aux_555656 :
    enumDegDPAux 11 outR inBClq embReqs 50 5 [5, 5, 5, 6, 5, 6] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5556565) p_5556566 p_5556567 p_5556568 p_5556569

theorem ok_555656 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 5] 17 6 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true :=
  (enumTryVal_of_cont aux_555656)

private theorem p_5556575 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 7] 20 5 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556576 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 7] 20 6 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556577 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 7] 20 7 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556578 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 7] 20 8 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem p_5556579 :
    enumTryVal 11 50 4 [5, 5, 5, 6, 5, 7] 20 9 (enumDegDPAux 11 outR inBClq embReqs 50 4) = true := by
  decide +kernel

private theorem aux_555657 :
    enumDegDPAux 11 outR inBClq embReqs 50 5 [5, 5, 5, 6, 5, 7] 20 = true :=
  enumDegDPAux_of_vals p_5556575 p_5556576 p_5556577 p_5556578 p_5556579

theorem ok_555657 :
    enumTryVal 11 50 5 [5, 5, 5, 6, 5] 17 7 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true :=
  (enumTryVal_of_cont aux_555657)

theorem ok_556567 :
    enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 7 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by
  decide +kernel

end H9D11
