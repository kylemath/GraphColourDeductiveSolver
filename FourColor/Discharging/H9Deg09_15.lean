import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_5555665 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 6] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55556675 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 6, 7] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556676 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 6, 7] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556677 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 6, 7] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556678 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 6, 7] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556679 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 6, 7] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5555667 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 5, 6, 6, 7] 24 = true :=
  enumDegDPAux_of_vals p_55556675 p_55556676 p_55556677 p_55556678 p_55556679

theorem ok_5555667 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 6] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5555667)

theorem ok_5555757 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 7, 5] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_555577 :
    enumTryVal 9 30 3 [5, 5, 5, 5, 7] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_55559 :
    enumTryVal 9 30 4 [5, 5, 5, 5] 12 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

theorem ok_5556555 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 5] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_555756755 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 7, 5] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555756756 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 7, 5] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555756757 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 7, 5] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555756758 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 7, 5] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555756759 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 7, 5] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55575675 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 5, 7, 5, 6, 7, 5] 27 = true :=
  enumDegDPAux_of_vals p_555756755 p_555756756 p_555756757 p_555756758 p_555756759

private theorem p_55575676 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 6, 7] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575677 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 6, 7] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575678 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 6, 7] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575679 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 6, 7] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5557567 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 7, 5, 6, 7] 22 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55575675) p_55575676 p_55575677 p_55575678 p_55575679

theorem ok_5557567 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 5, 6] 19 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5557567)

private theorem p_5557665 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 6, 6] 17 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55576665 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 6, 6, 6] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55576666 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 6, 6, 6] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55576667 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 6, 6, 6] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55576668 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 6, 6, 6] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55576669 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 6, 6, 6] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5557666 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 7, 6, 6, 6] 21 = true :=
  enumDegDPAux_of_vals p_55576665 p_55576666 p_55576667 p_55576668 p_55576669

private theorem p_5557667 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 6, 6] 17 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5557668 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 6, 6] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5557669 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 6, 6] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_555766 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 7, 6, 6] 17 = true :=
  enumDegDPAux_of_vals p_5557665 (enumTryVal_of_cont aux_5557666) p_5557667 p_5557668 p_5557669

theorem ok_555766 :
    enumTryVal 9 30 3 [5, 5, 5, 7, 6] 15 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_555766)

theorem ok_5559 :
    enumTryVal 9 30 5 [5, 5, 5] 6 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := by
  decide +kernel

theorem ok_5565668 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 6, 6] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_556656665 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 6, 6, 6] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556656666 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 6, 6, 6] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556656667 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 6, 6, 6] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556656668 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 6, 6, 6] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556656669 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 6, 6, 6] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55665666 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 5, 6, 6, 6] 28 = true :=
  enumDegDPAux_of_vals p_556656665 p_556656666 p_556656667 p_556656668 p_556656669

theorem ok_55665666 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 6, 6] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_55665666)

theorem ok_557569 :
    enumTryVal 9 30 3 [5, 5, 7, 5, 6] 13 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_56666565 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 6, 5, 6] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_566665665 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 6, 6] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566665666 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 6, 6] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566665667 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 6, 6] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566665668 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 6, 6] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566665669 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 6, 6] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56666566 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 6, 6, 5, 6, 6] 27 = true :=
  enumDegDPAux_of_vals p_566665665 p_566665666 p_566665667 p_566665668 p_566665669

private theorem p_566665675 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 6, 7] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566665676 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 6, 7] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566665677 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 6, 7] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566665678 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 6, 7] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566665679 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 6, 5, 6, 7] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56666567 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 6, 6, 5, 6, 7] 25 = true :=
  enumDegDPAux_of_vals p_566665675 p_566665676 p_566665677 p_566665678 p_566665679

private theorem p_56666568 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 6, 5, 6] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56666569 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 6, 5, 6] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5666656 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 6, 6, 6, 5, 6] 22 = true :=
  enumDegDPAux_of_vals p_56666565 (enumTryVal_of_cont aux_56666566) (enumTryVal_of_cont aux_56666567) p_56666568 p_56666569

theorem ok_5666656 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 5] 18 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5666656)

end H9D09
