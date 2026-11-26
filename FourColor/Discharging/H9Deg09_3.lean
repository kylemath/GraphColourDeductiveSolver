import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_5556569 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 6] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5556578 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 7] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55566655 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 6, 5] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55566656 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 6, 5] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55566657 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 6, 5] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55566658 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 6, 5] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55566659 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 6, 5] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5556665 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 6, 6, 6, 5] 25 = true :=
  enumDegDPAux_of_vals p_55566655 p_55566656 p_55566657 p_55566658 p_55566659

theorem ok_5556665 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 6, 6] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5556665)

theorem ok_556559 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 5] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_556569 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 6] 15 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_556595 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 9] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_556596 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 9] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_556597 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 9] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_556598 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 9] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_556599 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 9] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem aux_55659 :
    enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 5, 9] 14 = true :=
  enumDegDPAux_of_vals p_556595 p_556596 p_556597 p_556598 p_556599

theorem ok_55659 :
    enumTryVal 9 30 4 [5, 5, 6, 5] 11 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  (enumTryVal_of_cont aux_55659)

private theorem p_556666555 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 5] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666556 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 5] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666557 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 5] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666558 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 5] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666559 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 5] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55666655 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 6, 6, 5, 5] 28 = true :=
  enumDegDPAux_of_vals p_556666555 p_556666556 p_556666557 p_556666558 p_556666559

theorem ok_55666655 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 6, 5] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_55666655)

theorem ok_5575667 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 6, 6] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_565658 :
    enumTryVal 9 30 3 [5, 6, 5, 6, 5] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_565758 :
    enumTryVal 9 30 3 [5, 6, 5, 7, 5] 15 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_566656666 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 6, 6] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

theorem ok_566656668 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 6, 6] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566656675 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 6, 7] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566656676 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 6, 7] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566656677 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 6, 7] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566656678 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 6, 7] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566656679 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 6, 7] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56665667 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 6, 5, 6, 6, 7] 25 = true :=
  enumDegDPAux_of_vals p_566656675 p_566656676 p_566656677 p_566656678 p_566656679

theorem ok_56665667 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 5, 6, 6] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_56665667)

end H9D09
