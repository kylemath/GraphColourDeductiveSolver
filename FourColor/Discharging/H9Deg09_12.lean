import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_5555568 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 5, 6] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5555657 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 5] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55565675 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 6, 7] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565676 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 6, 7] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565677 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 6, 7] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565678 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 6, 7] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565679 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 6, 7] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5556567 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 6, 5, 6, 7] 24 = true :=
  enumDegDPAux_of_vals p_55565675 p_55565676 p_55565677 p_55565678 p_55565679

theorem ok_5556567 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 6] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5556567)

theorem ok_5557557 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 5, 5] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_555759 :
    enumTryVal 9 30 3 [5, 5, 5, 7, 5] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_55578 :
    enumTryVal 9 30 4 [5, 5, 5, 7] 10 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

theorem ok_55665668 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 6, 6] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

theorem ok_5566659 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 6, 5] 19 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5567655 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 6, 5] 15 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55676565 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 6, 5, 6] 19 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55676566 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 6, 5, 6] 19 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55676567 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 6, 5, 6] 19 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55676568 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 6, 5, 6] 19 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55676569 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 6, 5, 6] 19 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5567656 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 7, 6, 5, 6] 19 = true :=
  enumDegDPAux_of_vals p_55676565 p_55676566 p_55676567 p_55676568 p_55676569

private theorem p_5567657 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 6, 5] 15 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5567658 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 6, 5] 15 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5567659 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 6, 5] 15 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_556765 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 7, 6, 5] 15 = true :=
  enumDegDPAux_of_vals p_5567655 (enumTryVal_of_cont aux_5567656) p_5567657 p_5567658 p_5567659

private theorem p_5567665 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 6, 6] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55676665 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 6, 6, 6] 18 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55676666 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 6, 6, 6] 18 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55676667 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 6, 6, 6] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55676668 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 6, 6, 6] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55676669 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 6, 6, 6] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5567666 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 7, 6, 6, 6] 18 = true :=
  enumDegDPAux_of_vals p_55676665 p_55676666 p_55676667 p_55676668 p_55676669

private theorem p_5567667 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 6, 6] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5567668 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 6, 6] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5567669 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 6, 6] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_556766 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 7, 6, 6] 14 = true :=
  enumDegDPAux_of_vals p_5567665 (enumTryVal_of_cont aux_5567666) p_5567667 p_5567668 p_5567669

private theorem p_556767 :
    enumTryVal 9 30 3 [5, 5, 6, 7, 6] 12 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_556768 :
    enumTryVal 9 30 3 [5, 5, 6, 7, 6] 12 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_556769 :
    enumTryVal 9 30 3 [5, 5, 6, 7, 6] 12 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem aux_55676 :
    enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 7, 6] 12 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_556765) (enumTryVal_of_cont aux_556766) p_556767 p_556768 p_556769

theorem ok_55676 :
    enumTryVal 9 30 4 [5, 5, 6, 7] 8 6 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  (enumTryVal_of_cont aux_55676)

theorem ok_5575668 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 6, 6] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5656655 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 6, 5] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_56566565 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 5, 6] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_565665665 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 5, 6, 6] 29 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565665666 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 5, 6, 6] 29 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565665667 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 5, 6, 6] 29 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565665668 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 5, 6, 6] 29 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565665669 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 6, 5, 6, 6] 29 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56566566 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 5, 6, 6, 5, 6, 6] 29 = true :=
  enumDegDPAux_of_vals p_565665665 p_565665666 p_565665667 p_565665668 p_565665669

private theorem p_56566567 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 5, 6] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56566568 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 5, 6] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56566569 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 5, 6] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5656656 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 5, 6, 6, 5, 6] 24 = true :=
  enumDegDPAux_of_vals p_56566565 (enumTryVal_of_cont aux_56566566) p_56566567 p_56566568 p_56566569

private theorem p_5656657 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 6, 5] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5656658 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 6, 5] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5656659 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 6, 5] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_565665 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 5, 6, 6, 5] 20 = true :=
  enumDegDPAux_of_vals p_5656655 (enumTryVal_of_cont aux_5656656) p_5656657 p_5656658 p_5656659

theorem ok_565665 :
    enumTryVal 9 30 3 [5, 6, 5, 6, 6] 15 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_565665)

private theorem p_56566755 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 7, 5] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56566756 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 7, 5] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56566757 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 7, 5] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56566758 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 7, 5] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56566759 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 7, 5] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5656675 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 5, 6, 6, 7, 5] 22 = true :=
  enumDegDPAux_of_vals p_56566755 p_56566756 p_56566757 p_56566758 p_56566759

private theorem p_5656676 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 6, 7] 17 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5656677 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 6, 7] 17 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5656678 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 6, 7] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5656679 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 6, 7] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_565667 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 5, 6, 6, 7] 17 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5656675) p_5656676 p_5656677 p_5656678 p_5656679

theorem ok_565667 :
    enumTryVal 9 30 3 [5, 6, 5, 6, 6] 15 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_565667)

private theorem p_565765 :
    enumTryVal 9 30 3 [5, 6, 5, 7, 6] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_565766 :
    enumTryVal 9 30 3 [5, 6, 5, 7, 6] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_565767 :
    enumTryVal 9 30 3 [5, 6, 5, 7, 6] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_565768 :
    enumTryVal 9 30 3 [5, 6, 5, 7, 6] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_565769 :
    enumTryVal 9 30 3 [5, 6, 5, 7, 6] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem aux_56576 :
    enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 5, 7, 6] 14 = true :=
  enumDegDPAux_of_vals p_565765 p_565766 p_565767 p_565768 p_565769

theorem ok_56576 :
    enumTryVal 9 30 4 [5, 6, 5, 7] 9 6 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  (enumTryVal_of_cont aux_56576)

end H9D09
