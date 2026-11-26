import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_5555758 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 7, 5] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5556556 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 5] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5556595 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 9] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5556596 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 9] 20 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5556597 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 9] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5556598 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 9] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5556599 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 9] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_555659 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 6, 5, 9] 20 = true :=
  enumDegDPAux_of_vals p_5556595 p_5556596 p_5556597 p_5556598 p_5556599

theorem ok_555659 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 5] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_555659)

private theorem p_555855 :
    enumTryVal 9 30 3 [5, 5, 5, 8, 5] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555856 :
    enumTryVal 9 30 3 [5, 5, 5, 8, 5] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555857 :
    enumTryVal 9 30 3 [5, 5, 5, 8, 5] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555858 :
    enumTryVal 9 30 3 [5, 5, 5, 8, 5] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555859 :
    enumTryVal 9 30 3 [5, 5, 5, 8, 5] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem aux_55585 :
    enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 8, 5] 14 = true :=
  enumDegDPAux_of_vals p_555855 p_555856 p_555857 p_555858 p_555859

private theorem p_55586 :
    enumTryVal 9 30 4 [5, 5, 5, 8] 10 6 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55587 :
    enumTryVal 9 30 4 [5, 5, 5, 8] 10 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55588 :
    enumTryVal 9 30 4 [5, 5, 5, 8] 10 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55589 :
    enumTryVal 9 30 4 [5, 5, 5, 8] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem aux_5558 :
    enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 5, 8] 10 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55585) p_55586 p_55587 p_55588 p_55589

theorem ok_5558 :
    enumTryVal 9 30 5 [5, 5, 5] 6 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true :=
  (enumTryVal_of_cont aux_5558)

theorem ok_5566565 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 6] 19 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5566668 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 6, 6] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575655 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 6, 5] 19 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55756565 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 6, 5, 6] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55756566 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 6, 5, 6] 23 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55756567 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 6, 5, 6] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55756568 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 6, 5, 6] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55756569 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 6, 5, 6] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5575656 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 7, 5, 6, 5, 6] 23 = true :=
  enumDegDPAux_of_vals p_55756565 p_55756566 p_55756567 p_55756568 p_55756569

private theorem p_5575657 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 6, 5] 19 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575658 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 6, 5] 19 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575659 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 6, 5] 19 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_557565 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 7, 5, 6, 5] 19 = true :=
  enumDegDPAux_of_vals p_5575655 (enumTryVal_of_cont aux_5575656) p_5575657 p_5575658 p_5575659

theorem ok_557565 :
    enumTryVal 9 30 3 [5, 5, 7, 5, 6] 13 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_557565)

theorem ok_55767 :
    enumTryVal 9 30 4 [5, 5, 7, 6] 9 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_565666665 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 6, 6] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666666 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 6, 6] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666667 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 6, 6] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666668 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 6, 6] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565666669 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 6, 6, 6] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56566666 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 5, 6, 6, 6, 6, 6] 27 = true :=
  enumDegDPAux_of_vals p_565666665 p_565666666 p_565666667 p_565666668 p_565666669

theorem ok_56566666 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 6] 23 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_56566666)

theorem ok_5656668 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 6, 6] 19 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5658 :
    enumTryVal 9 30 5 [5, 6, 5] 6 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by
  decide +kernel

theorem ok_56656669 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 6] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_566665755 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 7, 5] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566665756 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 7, 5] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566665757 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 7, 5] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566665758 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 7, 5] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566665759 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 7, 5] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56666575 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 6, 6, 5, 7, 5] 27 = true :=
  enumDegDPAux_of_vals p_566665755 p_566665756 p_566665757 p_566665758 p_566665759

private theorem p_56666576 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 6, 5, 7] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56666577 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 6, 5, 7] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56666578 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 6, 5, 7] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56666579 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 6, 5, 7] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5666657 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 6, 6, 6, 5, 7] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_56666575) p_56666576 p_56666577 p_56666578 p_56666579

theorem ok_5666657 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 5] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5666657)

end H9D09
