import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

private theorem p_5556555 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 5] 22 5 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_55565565 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 6] 27 5 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565566 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 6] 27 6 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565567 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 6] 27 7 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565568 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 6] 27 8 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565569 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 5, 6] 27 9 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556556 :
    enumDegDPAux 10 outR inB embReqs 40 3 [5, 5, 5, 6, 5, 5, 6] 27 = true :=
  enumDegDPAux_of_vals p_55565565 p_55565566 p_55565567 p_55565568 p_55565569

private theorem p_5556557 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 5] 22 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556558 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 5] 22 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556559 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 5] 22 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555655 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 5, 6, 5, 5] 22 = true :=
  enumDegDPAux_of_vals p_5556555 (enumTryVal_of_cont aux_5556556) p_5556557 p_5556558 p_5556559

private theorem p_55565655 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 5] 27 5 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565656 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 5] 27 6 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565657 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 5] 27 7 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565658 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 5] 27 8 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565659 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 5] 27 9 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556565 :
    enumDegDPAux 10 outR inB embReqs 40 3 [5, 5, 5, 6, 5, 6, 5] 27 = true :=
  enumDegDPAux_of_vals p_55565655 p_55565656 p_55565657 p_55565658 p_55565659

private theorem p_55565665 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 6] 26 5 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565666 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 6] 26 6 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565667 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 6] 26 7 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565668 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 6] 26 8 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565669 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 6, 6] 26 9 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556566 :
    enumDegDPAux 10 outR inB embReqs 40 3 [5, 5, 5, 6, 5, 6, 6] 26 = true :=
  enumDegDPAux_of_vals p_55565665 p_55565666 p_55565667 p_55565668 p_55565669

private theorem p_5556567 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 6] 21 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556568 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 6] 21 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556569 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 6] 21 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555656 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 5, 6, 5, 6] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5556565) (enumTryVal_of_cont aux_5556566) p_5556567 p_5556568 p_5556569

private theorem p_55565755 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 7, 5] 26 5 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565756 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 7, 5] 26 6 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565757 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 7, 5] 26 7 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565758 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 7, 5] 26 8 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem p_55565759 :
    enumTryVal 10 40 2 [5, 5, 5, 6, 5, 7, 5] 26 9 (enumDegDPAux 10 outR inB embReqs 40 2) = true := by
  decide +kernel

private theorem aux_5556575 :
    enumDegDPAux 10 outR inB embReqs 40 3 [5, 5, 5, 6, 5, 7, 5] 26 = true :=
  enumDegDPAux_of_vals p_55565755 p_55565756 p_55565757 p_55565758 p_55565759

private theorem p_5556576 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 7] 20 6 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556577 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 7] 20 7 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556578 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 7] 20 8 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem p_5556579 :
    enumTryVal 10 40 3 [5, 5, 5, 6, 5, 7] 20 9 (enumDegDPAux 10 outR inB embReqs 40 3) = true := by
  decide +kernel

private theorem aux_555657 :
    enumDegDPAux 10 outR inB embReqs 40 4 [5, 5, 5, 6, 5, 7] 20 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5556575) p_5556576 p_5556577 p_5556578 p_5556579

private theorem p_555658 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 5] 17 8 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem p_555659 :
    enumTryVal 10 40 4 [5, 5, 5, 6, 5] 17 9 (enumDegDPAux 10 outR inB embReqs 40 4) = true := by
  decide +kernel

private theorem aux_55565 :
    enumDegDPAux 10 outR inB embReqs 40 5 [5, 5, 5, 6, 5] 17 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555655) (enumTryVal_of_cont aux_555656) (enumTryVal_of_cont aux_555657) p_555658 p_555659

theorem ok_5556_5 :
    enumTryVal 10 40 5 [5, 5, 5, 6] 11 5 (enumDegDPAux 10 outR inB embReqs 40 5) = true :=
  (enumTryVal_of_cont aux_55565)

end H9D10
