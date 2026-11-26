import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_5555656 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 5] 23 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_555568 :
    enumTryVal 9 30 3 [5, 5, 5, 5, 6] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_5556559 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 5, 5] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5556668 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 6, 6] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55575655 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 6, 5] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575656 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 6, 5] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575657 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 6, 5] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575658 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 6, 5] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575659 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 6, 5] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5557565 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 7, 5, 6, 5] 25 = true :=
  enumDegDPAux_of_vals p_55575655 p_55575656 p_55575657 p_55575658 p_55575659

theorem ok_5557565 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 5, 6] 19 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5557565)

private theorem p_55655665 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 6, 6] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_556556665 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 5, 6, 6, 6] 30 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556556666 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 5, 6, 6, 6] 30 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556556667 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 5, 6, 6, 6] 30 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556556668 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 5, 6, 6, 6] 30 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556556669 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 5, 6, 6, 6] 30 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55655666 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 5, 5, 6, 6, 6] 30 = true :=
  enumDegDPAux_of_vals p_556556665 p_556556666 p_556556667 p_556556668 p_556556669

private theorem p_55655667 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 6, 6] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55655668 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 6, 6] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55655669 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 6, 6] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565566 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 5, 6, 6] 26 = true :=
  enumDegDPAux_of_vals p_55655665 (enumTryVal_of_cont aux_55655666) p_55655667 p_55655668 p_55655669

theorem ok_5565566 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 5, 6] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5565566)

theorem ok_55656669 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 6] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665855 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 8, 5] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_556658565 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 8, 5, 6] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556658566 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 8, 5, 6] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556658567 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 8, 5, 6] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556658568 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 8, 5, 6] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556658569 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 8, 5, 6] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55665856 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 5, 8, 5, 6] 25 = true :=
  enumDegDPAux_of_vals p_556658565 p_556658566 p_556658567 p_556658568 p_556658569

private theorem p_55665857 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 8, 5] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665858 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 8, 5] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665859 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 8, 5] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5566585 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 6, 5, 8, 5] 22 = true :=
  enumDegDPAux_of_vals p_55665855 (enumTryVal_of_cont aux_55665856) p_55665857 p_55665858 p_55665859

private theorem p_5566586 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 8] 18 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5566587 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 8] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5566588 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 8] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5566589 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 8] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_556658 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 6, 5, 8] 18 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5566585) p_5566586 p_5566587 p_5566588 p_5566589

theorem ok_556658 :
    enumTryVal 9 30 3 [5, 5, 6, 6, 5] 15 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_556658)

theorem ok_55666668 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 6, 6] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

theorem ok_5566669 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 6, 6] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_566566567 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 5, 6] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566656755 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 7, 5] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566656756 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 7, 5] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566656757 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 7, 5] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566656758 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 7, 5] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566656759 :
    enumTryVal 9 30 0 [5, 6, 6, 6, 5, 6, 7, 5] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56665675 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 6, 5, 6, 7, 5] 26 = true :=
  enumDegDPAux_of_vals p_566656755 p_566656756 p_566656757 p_566656758 p_566656759

private theorem p_56665676 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 5, 6, 7] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56665677 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 5, 6, 7] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56665678 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 5, 6, 7] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56665679 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 5, 6, 7] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5666567 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 6, 6, 5, 6, 7] 21 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_56665675) p_56665676 p_56665677 p_56665678 p_56665679

theorem ok_5666567 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 5, 6] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5666567)

theorem ok_5666667 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 6] 17 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

end H9D09
