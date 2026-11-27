import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_5555556 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 5, 5] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55556755 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 7, 5] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556756 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 7, 5] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556757 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 7, 5] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556758 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 7, 5] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556759 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 7, 5] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5555675 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 5, 6, 7, 5] 25 = true :=
  enumDegDPAux_of_vals p_55556755 p_55556756 p_55556757 p_55556758 p_55556759

theorem ok_5555675 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 7] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5555675)

theorem ok_5556659 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 6, 5] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_555756655 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 6, 5] 29 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555756656 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 6, 5] 29 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555756657 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 6, 5] 29 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555756658 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 6, 5] 29 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555756659 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 6, 5] 29 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55575665 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 5, 7, 5, 6, 6, 5] 29 = true :=
  enumDegDPAux_of_vals p_555756655 p_555756656 p_555756657 p_555756658 p_555756659

private theorem p_555756665 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 6, 6] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555756666 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 6, 6] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555756667 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 6, 6] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555756668 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 6, 6] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555756669 :
    enumTryVal 9 30 0 [5, 5, 5, 7, 5, 6, 6, 6] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55575666 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 5, 7, 5, 6, 6, 6] 28 = true :=
  enumDegDPAux_of_vals p_555756665 p_555756666 p_555756667 p_555756668 p_555756669

private theorem p_55575667 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 6, 6] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575668 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 6, 6] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55575669 :
    enumTryVal 9 30 1 [5, 5, 5, 7, 5, 6, 6] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5557566 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 7, 5, 6, 6] 24 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55575665) (enumTryVal_of_cont aux_55575666) p_55575667 p_55575668 p_55575669

theorem ok_5557566 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 5, 6] 19 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5557566)

theorem ok_5565568 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 5, 6] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55656755 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 7, 5] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656756 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 7, 5] 23 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656757 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 7, 5] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656758 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 7, 5] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656759 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 7, 5] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565675 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 6, 7, 5] 23 = true :=
  enumDegDPAux_of_vals p_55656755 p_55656756 p_55656757 p_55656758 p_55656759

private theorem p_55656765 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 7, 6] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656766 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 7, 6] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656767 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 7, 6] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656768 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 7, 6] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656769 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 7, 6] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565676 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 6, 7, 6] 22 = true :=
  enumDegDPAux_of_vals p_55656765 p_55656766 p_55656767 p_55656768 p_55656769

private theorem p_5565677 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 6, 7] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5565678 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 6, 7] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5565679 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 6, 7] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_556567 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 5, 6, 7] 18 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5565675) (enumTryVal_of_cont aux_5565676) p_5565677 p_5565678 p_5565679

theorem ok_556567 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 6] 15 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_556567)

theorem ok_556568 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 6] 15 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_5566578 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 7] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5566658 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 6, 5] 19 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575675 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 6, 7] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575676 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 6, 7] 16 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575677 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 6, 7] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575678 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 6, 7] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575679 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 6, 7] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_557567 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 7, 5, 6, 7] 16 = true :=
  enumDegDPAux_of_vals p_5575675 p_5575676 p_5575677 p_5575678 p_5575679

theorem ok_557567 :
    enumTryVal 9 30 3 [5, 5, 7, 5, 6] 13 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_557567)

theorem ok_565668 :
    enumTryVal 9 30 3 [5, 6, 5, 6, 6] 15 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_5665755 :
    enumTryVal 9 30 2 [5, 6, 6, 5, 7, 5] 19 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5665756 :
    enumTryVal 9 30 2 [5, 6, 6, 5, 7, 5] 19 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5665757 :
    enumTryVal 9 30 2 [5, 6, 6, 5, 7, 5] 19 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5665758 :
    enumTryVal 9 30 2 [5, 6, 6, 5, 7, 5] 19 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5665759 :
    enumTryVal 9 30 2 [5, 6, 6, 5, 7, 5] 19 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_566575 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 6, 5, 7, 5] 19 = true :=
  enumDegDPAux_of_vals p_5665755 p_5665756 p_5665757 p_5665758 p_5665759

private theorem p_56657655 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 7, 6, 5] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_566576565 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 7, 6, 5, 6] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566576566 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 7, 6, 5, 6] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566576567 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 7, 6, 5, 6] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566576568 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 7, 6, 5, 6] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566576569 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 7, 6, 5, 6] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56657656 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 5, 7, 6, 5, 6] 25 = true :=
  enumDegDPAux_of_vals p_566576565 p_566576566 p_566576567 p_566576568 p_566576569

private theorem p_56657657 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 7, 6, 5] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56657658 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 7, 6, 5] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56657659 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 7, 6, 5] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5665765 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 6, 5, 7, 6, 5] 21 = true :=
  enumDegDPAux_of_vals p_56657655 (enumTryVal_of_cont aux_56657656) p_56657657 p_56657658 p_56657659

private theorem p_56657665 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 7, 6, 6] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56657666 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 7, 6, 6] 20 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56657667 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 7, 6, 6] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56657668 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 7, 6, 6] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56657669 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 7, 6, 6] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5665766 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 6, 5, 7, 6, 6] 20 = true :=
  enumDegDPAux_of_vals p_56657665 p_56657666 p_56657667 p_56657668 p_56657669

private theorem p_5665767 :
    enumTryVal 9 30 2 [5, 6, 6, 5, 7, 6] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5665768 :
    enumTryVal 9 30 2 [5, 6, 6, 5, 7, 6] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5665769 :
    enumTryVal 9 30 2 [5, 6, 6, 5, 7, 6] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_566576 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 6, 5, 7, 6] 18 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5665765) (enumTryVal_of_cont aux_5665766) p_5665767 p_5665768 p_5665769

private theorem p_566577 :
    enumTryVal 9 30 3 [5, 6, 6, 5, 7] 13 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_566578 :
    enumTryVal 9 30 3 [5, 6, 6, 5, 7] 13 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_566579 :
    enumTryVal 9 30 3 [5, 6, 6, 5, 7] 13 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem aux_56657 :
    enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 6, 5, 7] 13 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_566575) (enumTryVal_of_cont aux_566576) p_566577 p_566578 p_566579

theorem ok_56657 :
    enumTryVal 9 30 4 [5, 6, 6, 5] 10 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  (enumTryVal_of_cont aux_56657)

theorem ok_56665669 :
    enumTryVal 9 30 1 [5, 6, 6, 6, 5, 6, 6] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

end H9D09
