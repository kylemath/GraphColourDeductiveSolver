import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_5555659 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 5] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5556557 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 5] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_555666668 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 6] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

theorem ok_555677 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 7] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_556656655 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 6, 6, 5] 29 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556656656 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 6, 6, 5] 29 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556656657 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 6, 6, 5] 29 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556656658 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 6, 6, 5] 29 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556656659 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 6, 6, 5] 29 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55665665 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 5, 6, 6, 5] 29 = true :=
  enumDegDPAux_of_vals p_556656655 p_556656656 p_556656657 p_556656658 p_556656659

theorem ok_55665665 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 6, 6] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_55665665)

theorem ok_5566667 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 6, 6] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55675655 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 6, 5] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55675656 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 6, 5] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55675657 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 6, 5] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55675658 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 6, 5] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55675659 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 6, 5] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5567565 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 7, 5, 6, 5] 22 = true :=
  enumDegDPAux_of_vals p_55675655 p_55675656 p_55675657 p_55675658 p_55675659

private theorem p_556756655 :
    enumTryVal 9 30 0 [5, 5, 6, 7, 5, 6, 6, 5] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556756656 :
    enumTryVal 9 30 0 [5, 5, 6, 7, 5, 6, 6, 5] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556756657 :
    enumTryVal 9 30 0 [5, 5, 6, 7, 5, 6, 6, 5] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556756658 :
    enumTryVal 9 30 0 [5, 5, 6, 7, 5, 6, 6, 5] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556756659 :
    enumTryVal 9 30 0 [5, 5, 6, 7, 5, 6, 6, 5] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55675665 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 7, 5, 6, 6, 5] 26 = true :=
  enumDegDPAux_of_vals p_556756655 p_556756656 p_556756657 p_556756658 p_556756659

private theorem p_55675666 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 6, 6] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55675667 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 6, 6] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55675668 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 6, 6] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55675669 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 6, 6] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5567566 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 7, 5, 6, 6] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55675665) p_55675666 p_55675667 p_55675668 p_55675669

private theorem p_5567567 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 5, 6] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5567568 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 5, 6] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5567569 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 5, 6] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_556756 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 7, 5, 6] 16 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5567565) (enumTryVal_of_cont aux_5567566) p_5567567 p_5567568 p_5567569

theorem ok_556756 :
    enumTryVal 9 30 3 [5, 5, 6, 7, 5] 13 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_556756)

theorem ok_56566658 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 5] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

theorem ok_56566669 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 6] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

theorem ok_565677 :
    enumTryVal 9 30 3 [5, 6, 5, 6, 7] 13 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_5657575 :
    enumTryVal 9 30 2 [5, 6, 5, 7, 5, 7] 17 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5657576 :
    enumTryVal 9 30 2 [5, 6, 5, 7, 5, 7] 17 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5657577 :
    enumTryVal 9 30 2 [5, 6, 5, 7, 5, 7] 17 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5657578 :
    enumTryVal 9 30 2 [5, 6, 5, 7, 5, 7] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5657579 :
    enumTryVal 9 30 2 [5, 6, 5, 7, 5, 7] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_565757 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 5, 7, 5, 7] 17 = true :=
  enumDegDPAux_of_vals p_5657575 p_5657576 p_5657577 p_5657578 p_5657579

theorem ok_565757 :
    enumTryVal 9 30 3 [5, 6, 5, 7, 5] 15 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_565757)

private theorem p_56656675 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 7] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56656676 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 7] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56656677 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 7] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56656678 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 7] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56656679 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 7] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5665667 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 6, 5, 6, 6, 7] 21 = true :=
  enumDegDPAux_of_vals p_56656675 p_56656676 p_56656677 p_56656678 p_56656679

theorem ok_5665667 :
    enumTryVal 9 30 2 [5, 6, 6, 5, 6, 6] 19 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5665667)

private theorem p_56665755 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 5, 7, 5] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_566657565 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 7, 5, 6] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566657566 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 7, 5, 6] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566657567 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 7, 5, 6] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566657568 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 7, 5, 6] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566657569 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 7, 5, 6] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56665756 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 6, 5, 7, 5, 6] 26 = true :=
  enumDegDPAux_of_vals p_566657565 p_566657566 p_566657567 p_566657568 p_566657569

private theorem p_56665757 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 5, 7, 5] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56665758 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 5, 7, 5] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56665759 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 5, 7, 5] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5666575 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 6, 6, 5, 7, 5] 23 = true :=
  enumDegDPAux_of_vals p_56665755 (enumTryVal_of_cont aux_56665756) p_56665757 p_56665758 p_56665759

private theorem p_5666576 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 5, 7] 17 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5666577 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 5, 7] 17 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5666578 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 5, 7] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5666579 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 5, 7] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_566657 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 6, 6, 5, 7] 17 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5666575) p_5666576 p_5666577 p_5666578 p_5666579

theorem ok_566657 :
    enumTryVal 9 30 3 [5, 6, 6, 6, 5] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_566657)

end H9D09
