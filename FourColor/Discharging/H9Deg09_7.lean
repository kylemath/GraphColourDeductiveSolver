import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_5555679 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 7] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5556565 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 6] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55565765 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 7, 6] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_555657665 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 5, 7, 6, 6] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555657666 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 5, 7, 6, 6] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555657667 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 5, 7, 6, 6] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555657668 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 5, 7, 6, 6] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555657669 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 5, 7, 6, 6] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55565766 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 5, 6, 5, 7, 6, 6] 27 = true :=
  enumDegDPAux_of_vals p_555657665 p_555657666 p_555657667 p_555657668 p_555657669

private theorem p_55565767 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 7, 6] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565768 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 7, 6] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565769 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 7, 6] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5556576 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 6, 5, 7, 6] 25 = true :=
  enumDegDPAux_of_vals p_55565765 (enumTryVal_of_cont aux_55565766) p_55565767 p_55565768 p_55565769

theorem ok_5556576 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 7] 20 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5556576)

theorem ok_5556579 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 7] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_555666667 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 6] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_55575755 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 7, 5] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575756 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 7, 5] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575757 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 7, 5] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575758 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 7, 5] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575759 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 7, 5] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5557575 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 7, 5, 7, 5] 24 = true :=
  enumDegDPAux_of_vals p_55575755 p_55575756 p_55575757 p_55575758 p_55575759

private theorem p_5557576 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 5, 7] 18 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5557577 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 5, 7] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5557578 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 5, 7] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5557579 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 5, 7] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_555757 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 7, 5, 7] 18 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5557575) p_5557576 p_5557577 p_5557578 p_5557579

theorem ok_555757 :
    enumTryVal 9 30 3 [5, 5, 5, 7, 5] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_555757)

theorem ok_555769 :
    enumTryVal 9 30 3 [5, 5, 5, 7, 6] 15 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_55579 :
    enumTryVal 9 30 4 [5, 5, 5, 7] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

theorem ok_5565658 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 6, 5] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5565758 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 5] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_55665669 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 6, 6] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_565666655 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 6, 5] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666656 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 6, 5] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666657 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 6, 5] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666658 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 6, 5] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666659 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 6, 5] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56566665 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 5, 6, 6, 6, 6, 5] 28 = true :=
  enumDegDPAux_of_vals p_565666655 p_565666656 p_565666657 p_565666658 p_565666659

theorem ok_56566665 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 6] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_56566665)

private theorem p_5666755 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 7, 5] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5666756 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 7, 5] 16 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5666757 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 7, 5] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5666758 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 7, 5] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5666759 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 7, 5] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_566675 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 6, 6, 7, 5] 16 = true :=
  enumDegDPAux_of_vals p_5666755 p_5666756 p_5666757 p_5666758 p_5666759

private theorem p_566676 :
    enumTryVal 9 30 3 [5, 6, 6, 6, 7] 11 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_566677 :
    enumTryVal 9 30 3 [5, 6, 6, 6, 7] 11 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_566678 :
    enumTryVal 9 30 3 [5, 6, 6, 6, 7] 11 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_566679 :
    enumTryVal 9 30 3 [5, 6, 6, 6, 7] 11 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem aux_56667 :
    enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 6, 6, 7] 11 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_566675) p_566676 p_566677 p_566678 p_566679

theorem ok_56667 :
    enumTryVal 9 30 4 [5, 6, 6, 6] 9 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  (enumTryVal_of_cont aux_56667)

end H9D09
