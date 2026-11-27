import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_5555755 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 7, 5] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5555759 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 7, 5] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5556655 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 6, 5] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5557569 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 5, 6] 19 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5565669 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 6, 6] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55665575 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 5, 7] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665576 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 5, 7] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665577 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 5, 7] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665578 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 5, 7] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665579 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 5, 7] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5566557 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 6, 5, 5, 7] 24 = true :=
  enumDegDPAux_of_vals p_55665575 p_55665576 p_55665577 p_55665578 p_55665579

theorem ok_5566557 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 5] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5566557)

private theorem p_55667555 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 7, 5, 5] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55667556 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 7, 5, 5] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55667557 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 7, 5, 5] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55667558 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 7, 5, 5] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55667559 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 7, 5, 5] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5566755 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 6, 7, 5, 5] 21 = true :=
  enumDegDPAux_of_vals p_55667555 p_55667556 p_55667557 p_55667558 p_55667559

private theorem p_55667565 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 7, 5, 6] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55667566 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 7, 5, 6] 20 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55667567 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 7, 5, 6] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55667568 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 7, 5, 6] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55667569 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 7, 5, 6] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5566756 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 6, 7, 5, 6] 20 = true :=
  enumDegDPAux_of_vals p_55667565 p_55667566 p_55667567 p_55667568 p_55667569

private theorem p_5566757 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 7, 5] 17 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5566758 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 7, 5] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5566759 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 7, 5] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_556675 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 6, 7, 5] 17 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5566755) (enumTryVal_of_cont aux_5566756) p_5566757 p_5566758 p_5566759

theorem ok_556675 :
    enumTryVal 9 30 3 [5, 5, 6, 6, 7] 12 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_556675)

private theorem p_55675755 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 7, 5] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55675756 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 7, 5] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55675757 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 7, 5] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55675758 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 7, 5] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55675759 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 7, 5] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5567575 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 7, 5, 7, 5] 21 = true :=
  enumDegDPAux_of_vals p_55675755 p_55675756 p_55675757 p_55675758 p_55675759

private theorem p_5567576 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 5, 7] 15 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5567577 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 5, 7] 15 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5567578 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 5, 7] 15 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5567579 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 5, 7] 15 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_556757 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 7, 5, 7] 15 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5567575) p_5567576 p_5567577 p_5567578 p_5567579

theorem ok_556757 :
    enumTryVal 9 30 3 [5, 5, 6, 7, 5] 13 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_556757)

private theorem p_56565755 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 7, 5] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_565657565 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 5, 7, 5, 6] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565657566 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 5, 7, 5, 6] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565657567 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 5, 7, 5, 6] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565657568 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 5, 7, 5, 6] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565657569 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 5, 7, 5, 6] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56565756 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 5, 6, 5, 7, 5, 6] 28 = true :=
  enumDegDPAux_of_vals p_565657565 p_565657566 p_565657567 p_565657568 p_565657569

private theorem p_56565757 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 7, 5] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56565758 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 7, 5] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56565759 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 7, 5] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5656575 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 5, 6, 5, 7, 5] 25 = true :=
  enumDegDPAux_of_vals p_56565755 (enumTryVal_of_cont aux_56565756) p_56565757 p_56565758 p_56565759

private theorem p_56565765 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 7, 6] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56565766 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 7, 6] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56565767 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 7, 6] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56565768 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 7, 6] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56565769 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 7, 6] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5656576 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 5, 6, 5, 7, 6] 24 = true :=
  enumDegDPAux_of_vals p_56565765 p_56565766 p_56565767 p_56565768 p_56565769

private theorem p_5656577 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 5, 7] 19 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5656578 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 5, 7] 19 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5656579 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 5, 7] 19 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_565657 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 5, 6, 5, 7] 19 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5656575) (enumTryVal_of_cont aux_5656576) p_5656577 p_5656578 p_5656579

theorem ok_565657 :
    enumTryVal 9 30 3 [5, 6, 5, 6, 5] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_565657)

private theorem p_56566675 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 7] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56566676 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 7] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56566677 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 7] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56566678 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 7] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56566679 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 7] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5656667 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 5, 6, 6, 6, 7] 21 = true :=
  enumDegDPAux_of_vals p_56566675 p_56566676 p_56566677 p_56566678 p_56566679

theorem ok_5656667 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 6, 6] 19 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5656667)

theorem ok_56569 :
    enumTryVal 9 30 4 [5, 6, 5, 6] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

theorem ok_565759 :
    enumTryVal 9 30 3 [5, 6, 5, 7, 5] 15 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_566656669 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 6, 6] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

end H9D09
