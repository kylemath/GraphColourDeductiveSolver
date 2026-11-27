import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_555559 :
    enumTryVal 9 30 3 [5, 5, 5, 5, 5] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_5555658 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 5] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5556656 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 6, 5] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55566755 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 7, 5] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55566756 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 7, 5] 23 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55566757 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 7, 5] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55566758 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 7, 5] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55566759 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 7, 5] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5556675 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 6, 6, 7, 5] 23 = true :=
  enumDegDPAux_of_vals p_55566755 p_55566756 p_55566757 p_55566758 p_55566759

private theorem p_5556676 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 6, 7] 18 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5556677 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 6, 7] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5556678 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 6, 7] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5556679 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 6, 7] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_555667 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 6, 6, 7] 18 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5556675) p_5556676 p_5556677 p_5556678 p_5556679

theorem ok_555667 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 6] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_555667)

theorem ok_55577 :
    enumTryVal 9 30 4 [5, 5, 5, 7] 10 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

theorem ok_5565569 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 5, 6] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_556586 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 8] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_556679 :
    enumTryVal 9 30 3 [5, 5, 6, 6, 7] 12 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_5656755 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 7, 5] 18 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_565675655 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 7, 5, 6, 5] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565675656 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 7, 5, 6, 5] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565675657 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 7, 5, 6, 5] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565675658 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 7, 5, 6, 5] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565675659 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 7, 5, 6, 5] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56567565 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 5, 6, 7, 5, 6, 5] 27 = true :=
  enumDegDPAux_of_vals p_565675655 p_565675656 p_565675657 p_565675658 p_565675659

private theorem p_56567566 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 7, 5, 6] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56567567 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 7, 5, 6] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56567568 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 7, 5, 6] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56567569 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 7, 5, 6] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5656756 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 5, 6, 7, 5, 6] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_56567565) p_56567566 p_56567567 p_56567568 p_56567569

private theorem p_56567575 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 7, 5, 7] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56567576 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 7, 5, 7] 20 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56567577 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 7, 5, 7] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56567578 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 7, 5, 7] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56567579 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 7, 5, 7] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5656757 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 5, 6, 7, 5, 7] 20 = true :=
  enumDegDPAux_of_vals p_56567575 p_56567576 p_56567577 p_56567578 p_56567579

private theorem p_5656758 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 7, 5] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5656759 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 7, 5] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_565675 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 5, 6, 7, 5] 18 = true :=
  enumDegDPAux_of_vals p_5656755 (enumTryVal_of_cont aux_5656756) (enumTryVal_of_cont aux_5656757) p_5656758 p_5656759

theorem ok_565675 :
    enumTryVal 9 30 3 [5, 6, 5, 6, 7] 13 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_565675)

private theorem p_5656765 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 7, 6] 17 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_56567665 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 7, 6, 6] 19 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56567666 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 7, 6, 6] 19 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56567667 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 7, 6, 6] 19 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56567668 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 7, 6, 6] 19 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56567669 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 7, 6, 6] 19 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5656766 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 5, 6, 7, 6, 6] 19 = true :=
  enumDegDPAux_of_vals p_56567665 p_56567666 p_56567667 p_56567668 p_56567669

private theorem p_5656767 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 7, 6] 17 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5656768 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 7, 6] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5656769 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 7, 6] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_565676 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 5, 6, 7, 6] 17 = true :=
  enumDegDPAux_of_vals p_5656765 (enumTryVal_of_cont aux_5656766) p_5656767 p_5656768 p_5656769

theorem ok_565676 :
    enumTryVal 9 30 3 [5, 6, 5, 6, 7] 13 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_565676)

theorem ok_5665669 :
    enumTryVal 9 30 2 [5, 6, 6, 5, 6, 6] 19 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_566656667 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 6, 6] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566755 :
    enumTryVal 9 30 3 [5, 6, 6, 7, 5] 12 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_566756 :
    enumTryVal 9 30 3 [5, 6, 6, 7, 5] 12 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_566757 :
    enumTryVal 9 30 3 [5, 6, 6, 7, 5] 12 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_566758 :
    enumTryVal 9 30 3 [5, 6, 6, 7, 5] 12 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_566759 :
    enumTryVal 9 30 3 [5, 6, 6, 7, 5] 12 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem aux_56675 :
    enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 6, 7, 5] 12 = true :=
  enumDegDPAux_of_vals p_566755 p_566756 p_566757 p_566758 p_566759

private theorem p_56676 :
    enumTryVal 9 30 4 [5, 6, 6, 7] 7 6 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_56677 :
    enumTryVal 9 30 4 [5, 6, 6, 7] 7 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_56678 :
    enumTryVal 9 30 4 [5, 6, 6, 7] 7 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_56679 :
    enumTryVal 9 30 4 [5, 6, 6, 7] 7 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem aux_5667 :
    enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 6, 6, 7] 7 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_56675) p_56676 p_56677 p_56678 p_56679

theorem ok_5667 :
    enumTryVal 9 30 5 [5, 6, 6] 5 7 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true :=
  (enumTryVal_of_cont aux_5667)

end H9D09
