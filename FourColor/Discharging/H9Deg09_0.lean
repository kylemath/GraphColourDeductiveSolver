import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_5555559 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 5, 5] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5555565 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 5, 6] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_556566655 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 6, 6, 6, 5] 29 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556566656 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 6, 6, 6, 5] 29 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556566657 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 6, 6, 6, 5] 29 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556566658 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 6, 6, 6, 5] 29 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556566659 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 6, 6, 6, 5] 29 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55656665 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 5, 6, 6, 6, 5] 29 = true :=
  enumDegDPAux_of_vals p_556566655 p_556566656 p_556566657 p_556566658 p_556566659

theorem ok_55656665 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 6] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_55656665)

private theorem p_55665675 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 6, 7] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665676 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 6, 7] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665677 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 6, 7] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665678 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 6, 7] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665679 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 6, 7] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5566567 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 6, 5, 6, 7] 22 = true :=
  enumDegDPAux_of_vals p_55665675 p_55665676 p_55665677 p_55665678 p_55665679

theorem ok_5566567 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 6] 19 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5566567)

private theorem p_556665655 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 6, 5] 29 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665656 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 6, 5] 29 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665657 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 6, 5] 29 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665658 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 6, 5] 29 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665659 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 6, 5] 29 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55666565 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 6, 5, 6, 5] 29 = true :=
  enumDegDPAux_of_vals p_556665655 p_556665656 p_556665657 p_556665658 p_556665659

theorem ok_55666565 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 5, 6] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_55666565)

private theorem p_556665665 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 6, 6] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665666 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 6, 6] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665667 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 6, 6] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665668 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 6, 6] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556665669 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 5, 6, 6] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55666566 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 6, 5, 6, 6] 28 = true :=
  enumDegDPAux_of_vals p_556665665 p_556665666 p_556665667 p_556665668 p_556665669

theorem ok_55666566 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 5, 6] 23 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_55666566)

theorem ok_55666669 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 6, 6] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

theorem ok_556677 :
    enumTryVal 9 30 3 [5, 5, 6, 6, 7] 12 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_55668 :
    enumTryVal 9 30 4 [5, 5, 6, 6] 10 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_5656565 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 5, 6] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_56565665 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 6, 6] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_565656665 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 5, 6, 6, 6] 29 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565656666 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 5, 6, 6, 6] 29 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565656667 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 5, 6, 6, 6] 29 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565656668 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 5, 6, 6, 6] 29 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565656669 :
    enumTryVal 9 30 0 [5, 6, 5, 6, 5, 6, 6, 6] 29 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56565666 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 5, 6, 5, 6, 6, 6] 29 = true :=
  enumDegDPAux_of_vals p_565656665 p_565656666 p_565656667 p_565656668 p_565656669

private theorem p_56565667 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 6, 6] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56565668 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 6, 6] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56565669 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 6, 6] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5656566 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 5, 6, 5, 6, 6] 25 = true :=
  enumDegDPAux_of_vals p_56565665 (enumTryVal_of_cont aux_56565666) p_56565667 p_56565668 p_56565669

private theorem p_56565675 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 6, 7] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56565676 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 6, 7] 23 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56565677 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 6, 7] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56565678 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 6, 7] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56565679 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 5, 6, 7] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5656567 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 5, 6, 5, 6, 7] 23 = true :=
  enumDegDPAux_of_vals p_56565675 p_56565676 p_56565677 p_56565678 p_56565679

private theorem p_5656568 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 5, 6] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5656569 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 5, 6] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_565656 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 5, 6, 5, 6] 20 = true :=
  enumDegDPAux_of_vals p_5656565 (enumTryVal_of_cont aux_5656566) (enumTryVal_of_cont aux_5656567) p_5656568 p_5656569

theorem ok_565656 :
    enumTryVal 9 30 3 [5, 6, 5, 6, 5] 16 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_565656)

theorem ok_56566667 :
    enumTryVal 9 30 1 [5, 6, 5, 6, 6, 6, 6] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

theorem ok_566566569 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 5, 6] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

theorem ok_566569 :
    enumTryVal 9 30 3 [5, 6, 6, 5, 6] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

end H9D09
