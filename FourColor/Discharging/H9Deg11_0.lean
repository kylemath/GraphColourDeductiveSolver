import H9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D11
open DampedB2Core H9CircularDP

private theorem p_55555555 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 5] 30 5 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555556 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 5] 30 6 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555557 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 5] 30 7 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555558 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 5] 30 8 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555559 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 5] 30 9 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5555555 :
    enumDegDPAux 11 outR inB embReqs 50 4 [5, 5, 5, 5, 5, 5, 5] 30 = true :=
  enumDegDPAux_of_vals p_55555555 p_55555556 p_55555557 p_55555558 p_55555559

private theorem p_55555565 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 6] 29 5 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555566 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 6] 29 6 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555567 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 6] 29 7 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555568 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 6] 29 8 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555569 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 5, 6] 29 9 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5555556 :
    enumDegDPAux 11 outR inB embReqs 50 4 [5, 5, 5, 5, 5, 5, 6] 29 = true :=
  enumDegDPAux_of_vals p_55555565 p_55555566 p_55555567 p_55555568 p_55555569

private theorem p_5555557 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 5] 24 7 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555558 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 5] 24 8 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555559 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 5] 24 9 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem aux_555555 :
    enumDegDPAux 11 outR inB embReqs 50 5 [5, 5, 5, 5, 5, 5] 24 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5555555) (enumTryVal_of_cont aux_5555556) p_5555557 p_5555558 p_5555559

private theorem p_55555655 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 5] 29 5 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555656 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 5] 29 6 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555657 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 5] 29 7 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555658 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 5] 29 8 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem p_55555659 :
    enumTryVal 11 50 3 [5, 5, 5, 5, 5, 6, 5] 29 9 (enumDegDPAux 11 outR inB embReqs 50 3) = true := by
  decide +kernel

private theorem aux_5555565 :
    enumDegDPAux 11 outR inB embReqs 50 4 [5, 5, 5, 5, 5, 6, 5] 29 = true :=
  enumDegDPAux_of_vals p_55555655 p_55555656 p_55555657 p_55555658 p_55555659

private theorem p_5555566 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 6] 23 6 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555567 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 6] 23 7 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555568 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 6] 23 8 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem p_5555569 :
    enumTryVal 11 50 4 [5, 5, 5, 5, 5, 6] 23 9 (enumDegDPAux 11 outR inB embReqs 50 4) = true := by
  decide +kernel

private theorem aux_555556 :
    enumDegDPAux 11 outR inB embReqs 50 5 [5, 5, 5, 5, 5, 6] 23 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5555565) p_5555566 p_5555567 p_5555568 p_5555569

private theorem p_555557 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 5] 18 7 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_555558 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 5] 18 8 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem p_555559 :
    enumTryVal 11 50 5 [5, 5, 5, 5, 5] 18 9 (enumDegDPAux 11 outR inB embReqs 50 5) = true := by
  decide +kernel

private theorem aux_55555 :
    enumDegDPAux 11 outR inB embReqs 50 6 [5, 5, 5, 5, 5] 18 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555555) (enumTryVal_of_cont aux_555556) p_555557 p_555558 p_555559

theorem ok_5555_5 :
    enumTryVal 11 50 6 [5, 5, 5, 5] 12 5 (enumDegDPAux 11 outR inB embReqs 50 6) = true :=
  (enumTryVal_of_cont aux_55555)

end H9D11
