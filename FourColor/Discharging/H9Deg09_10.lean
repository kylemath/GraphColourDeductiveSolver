import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

private theorem p_55565665 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 6, 6] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_555656665 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 5, 6, 6, 6] 30 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555656666 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 5, 6, 6, 6] 30 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555656667 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 5, 6, 6, 6] 30 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555656668 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 5, 6, 6, 6] 30 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555656669 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 5, 6, 6, 6] 30 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55565666 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 5, 6, 5, 6, 6, 6] 30 = true :=
  enumDegDPAux_of_vals p_555656665 p_555656666 p_555656667 p_555656668 p_555656669

private theorem p_55565667 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 6, 6] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565668 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 6, 6] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55565669 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 5, 6, 6] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5556566 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 6, 5, 6, 6] 26 = true :=
  enumDegDPAux_of_vals p_55565665 (enumTryVal_of_cont aux_55565666) p_55565667 p_55565668 p_55565669

theorem ok_5556566 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 6] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5556566)

theorem ok_5556658 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 6, 5] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5565659 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 6, 5] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55656675 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 7] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656676 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 7] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656677 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 7] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656678 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 7] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656679 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 7] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565667 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 6, 6, 7] 22 = true :=
  enumDegDPAux_of_vals p_55656675 p_55656676 p_55656677 p_55656678 p_55656679

theorem ok_5565667 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 6, 6] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5565667)

theorem ok_5566569 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 6] 19 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_556659 :
    enumTryVal 9 30 3 [5, 5, 6, 6, 5] 15 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_55666667 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 6, 6] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_5567555 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 5, 5] 17 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5567556 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 5, 5] 17 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_556755755 :
    enumTryVal 9 30 0 [5, 5, 6, 7, 5, 5, 7, 5] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556755756 :
    enumTryVal 9 30 0 [5, 5, 6, 7, 5, 5, 7, 5] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556755757 :
    enumTryVal 9 30 0 [5, 5, 6, 7, 5, 5, 7, 5] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556755758 :
    enumTryVal 9 30 0 [5, 5, 6, 7, 5, 5, 7, 5] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556755759 :
    enumTryVal 9 30 0 [5, 5, 6, 7, 5, 5, 7, 5] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55675575 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 7, 5, 5, 7, 5] 27 = true :=
  enumDegDPAux_of_vals p_556755755 p_556755756 p_556755757 p_556755758 p_556755759

private theorem p_55675576 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 5, 7] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55675577 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 5, 7] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55675578 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 5, 7] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55675579 :
    enumTryVal 9 30 1 [5, 5, 6, 7, 5, 5, 7] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5567557 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 7, 5, 5, 7] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55675575) p_55675576 p_55675577 p_55675578 p_55675579

private theorem p_5567558 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 5, 5] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5567559 :
    enumTryVal 9 30 2 [5, 5, 6, 7, 5, 5] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_556755 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 7, 5, 5] 17 = true :=
  enumDegDPAux_of_vals p_5567555 p_5567556 (enumTryVal_of_cont aux_5567557) p_5567558 p_5567559

theorem ok_556755 :
    enumTryVal 9 30 3 [5, 5, 6, 7, 5] 13 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_556755)

theorem ok_55679 :
    enumTryVal 9 30 4 [5, 5, 6, 7] 8 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

theorem ok_56566668 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 6] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_566566575 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 5, 7] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566566576 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 5, 7] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566566577 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 5, 7] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566566578 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 5, 7] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566566579 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 5, 7] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56656657 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 5, 6, 6, 5, 7] 27 = true :=
  enumDegDPAux_of_vals p_566566575 p_566566576 p_566566577 p_566566578 p_566566579

theorem ok_56656657 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 5] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_56656657)

theorem ok_5666658 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 5] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_566666655 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 6, 5] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566666656 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 6, 5] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566666657 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 6, 5] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566666658 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 6, 5] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566666659 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 6, 5] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56666665 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 6, 6, 6, 6, 5] 26 = true :=
  enumDegDPAux_of_vals p_566666655 p_566666656 p_566666657 p_566666658 p_566666659

private theorem p_566666665 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 6, 6] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566666666 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 6, 6] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566666667 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 6, 6] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566666668 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 6, 6] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566666669 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 6, 6, 6] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56666666 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 6, 6, 6, 6, 6] 25 = true :=
  enumDegDPAux_of_vals p_566666665 p_566666666 p_566666667 p_566666668 p_566666669

private theorem p_56666667 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 6, 6, 6] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56666668 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 6, 6, 6] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56666669 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 6, 6, 6] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5666666 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 6, 6, 6, 6, 6] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_56666665) (enumTryVal_of_cont aux_56666666) p_56666667 p_56666668 p_56666669

theorem ok_5666666 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 6] 17 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5666666)

end H9D09
