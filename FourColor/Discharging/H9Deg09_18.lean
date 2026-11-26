import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_555579 :
    enumTryVal 9 30 3 [5, 5, 5, 5, 7] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_555668 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 6] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_55567555 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 5, 5] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55567556 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 5, 5] 23 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55567557 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 5, 5] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55567558 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 5, 5] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55567559 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 5, 5] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5556755 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 6, 7, 5, 5] 23 = true :=
  enumDegDPAux_of_vals p_55567555 p_55567556 p_55567557 p_55567558 p_55567559

theorem ok_5556755 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 7, 5] 19 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5556755)

private theorem p_5556765 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 7, 6] 18 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55567665 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 6, 6] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55567666 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 6, 6] 20 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55567667 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 6, 6] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55567668 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 6, 6] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55567669 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 7, 6, 6] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5556766 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 6, 7, 6, 6] 20 = true :=
  enumDegDPAux_of_vals p_55567665 p_55567666 p_55567667 p_55567668 p_55567669

private theorem p_5556767 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 7, 6] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5556768 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 7, 6] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5556769 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 7, 6] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_555676 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 6, 7, 6] 18 = true :=
  enumDegDPAux_of_vals p_5556765 (enumTryVal_of_cont aux_5556766) p_5556767 p_5556768 p_5556769

theorem ok_555676 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 7] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_555676)

theorem ok_555678 :
    enumTryVal 9 30 3 [5, 5, 5, 6, 7] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_556566665 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 6, 6, 6, 6] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556566666 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 6, 6, 6, 6] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556566667 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 6, 6, 6, 6] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556566668 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 6, 6, 6, 6] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556566669 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 6, 6, 6, 6] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55656666 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 5, 6, 6, 6, 6] 28 = true :=
  enumDegDPAux_of_vals p_556566665 p_556566666 p_556566667 p_556566668 p_556566669

theorem ok_55656666 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 6] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_55656666)

private theorem p_55657555 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 5, 5] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657556 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 5, 5] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657557 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 5, 5] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657558 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 5, 5] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657559 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 5, 5] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565755 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 7, 5, 5] 24 = true :=
  enumDegDPAux_of_vals p_55657555 p_55657556 p_55657557 p_55657558 p_55657559

theorem ok_5565755 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 5] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5565755)

theorem ok_556588 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 8] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_5566568 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 6] 19 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_55666658 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 6, 5] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

theorem ok_556758 :
    enumTryVal 9 30 3 [5, 5, 6, 7, 5] 13 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_5657565 :
    enumTryVal 9 30 2 [5, 6, 5, 7, 5, 6] 18 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_565756655 :
    enumTryVal 9 30 0 [5, 6, 5, 7, 5, 6, 6, 5] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565756656 :
    enumTryVal 9 30 0 [5, 6, 5, 7, 5, 6, 6, 5] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565756657 :
    enumTryVal 9 30 0 [5, 6, 5, 7, 5, 6, 6, 5] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565756658 :
    enumTryVal 9 30 0 [5, 6, 5, 7, 5, 6, 6, 5] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565756659 :
    enumTryVal 9 30 0 [5, 6, 5, 7, 5, 6, 6, 5] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56575665 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 5, 7, 5, 6, 6, 5] 28 = true :=
  enumDegDPAux_of_vals p_565756655 p_565756656 p_565756657 p_565756658 p_565756659

private theorem p_565756665 :
    enumTryVal 9 30 0 [5, 6, 5, 7, 5, 6, 6, 6] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565756666 :
    enumTryVal 9 30 0 [5, 6, 5, 7, 5, 6, 6, 6] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565756667 :
    enumTryVal 9 30 0 [5, 6, 5, 7, 5, 6, 6, 6] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565756668 :
    enumTryVal 9 30 0 [5, 6, 5, 7, 5, 6, 6, 6] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_565756669 :
    enumTryVal 9 30 0 [5, 6, 5, 7, 5, 6, 6, 6] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56575666 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 5, 7, 5, 6, 6, 6] 27 = true :=
  enumDegDPAux_of_vals p_565756665 p_565756666 p_565756667 p_565756668 p_565756669

private theorem p_56575667 :
    enumTryVal 9 30 1 [5, 6, 5, 7, 5, 6, 6] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56575668 :
    enumTryVal 9 30 1 [5, 6, 5, 7, 5, 6, 6] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56575669 :
    enumTryVal 9 30 1 [5, 6, 5, 7, 5, 6, 6] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5657566 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 5, 7, 5, 6, 6] 23 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_56575665) (enumTryVal_of_cont aux_56575666) p_56575667 p_56575668 p_56575669

private theorem p_5657567 :
    enumTryVal 9 30 2 [5, 6, 5, 7, 5, 6] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5657568 :
    enumTryVal 9 30 2 [5, 6, 5, 7, 5, 6] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5657569 :
    enumTryVal 9 30 2 [5, 6, 5, 7, 5, 6] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_565756 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 5, 7, 5, 6] 18 = true :=
  enumDegDPAux_of_vals p_5657565 (enumTryVal_of_cont aux_5657566) p_5657567 p_5657568 p_5657569

theorem ok_565756 :
    enumTryVal 9 30 3 [5, 6, 5, 7, 5] 15 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_565756)

theorem ok_56656667 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 6, 6] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

end H9D09
