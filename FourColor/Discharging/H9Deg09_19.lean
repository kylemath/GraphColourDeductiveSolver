import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

private theorem p_55556665 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 6, 6] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556666 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 6, 6] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556667 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 6, 6] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556668 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 6, 6] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55556669 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 6, 6, 6] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5555666 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 5, 6, 6, 6] 26 = true :=
  enumDegDPAux_of_vals p_55556665 p_55556666 p_55556667 p_55556668 p_55556669

theorem ok_5555666 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 6] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5555666)

theorem ok_5555669 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 6] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5557558 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 5, 5] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55656575 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 5, 7] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656576 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 5, 7] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656577 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 5, 7] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656578 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 5, 7] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656579 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 5, 7] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565657 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 6, 5, 7] 24 = true :=
  enumDegDPAux_of_vals p_55656575 p_55656576 p_55656577 p_55656578 p_55656579

theorem ok_5565657 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 6, 5] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5565657)

private theorem p_5565775 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 7] 17 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5565776 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 7] 17 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5565777 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 7] 17 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5565778 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 7] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5565779 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 7] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_556577 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 5, 7, 7] 17 = true :=
  enumDegDPAux_of_vals p_5565775 p_5565776 p_5565777 p_5565778 p_5565779

theorem ok_556577 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 7] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_556577)

theorem ok_556589 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 8] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_55666659 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 6, 5] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

theorem ok_556669 :
    enumTryVal 9 30 3 [5, 5, 6, 6, 6] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_55678 :
    enumTryVal 9 30 4 [5, 5, 6, 7] 8 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55685 :
    enumTryVal 9 30 4 [5, 5, 6, 8] 8 5 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55686 :
    enumTryVal 9 30 4 [5, 5, 6, 8] 8 6 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55687 :
    enumTryVal 9 30 4 [5, 5, 6, 8] 8 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55688 :
    enumTryVal 9 30 4 [5, 5, 6, 8] 8 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_55689 :
    enumTryVal 9 30 4 [5, 5, 6, 8] 8 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem aux_5568 :
    enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 6, 8] 8 = true :=
  enumDegDPAux_of_vals p_55685 p_55686 p_55687 p_55688 p_55689

theorem ok_5568 :
    enumTryVal 9 30 5 [5, 5, 6] 5 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true :=
  (enumTryVal_of_cont aux_5568)

private theorem p_5575755 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 7, 5] 18 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_55757565 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 7, 5, 6] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55757566 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 7, 5, 6] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55757567 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 7, 5, 6] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55757568 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 7, 5, 6] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55757569 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 7, 5, 6] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5575756 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 7, 5, 7, 5, 6] 21 = true :=
  enumDegDPAux_of_vals p_55757565 p_55757566 p_55757567 p_55757568 p_55757569

private theorem p_5575757 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 7, 5] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575758 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 7, 5] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575759 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 7, 5] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_557575 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 7, 5, 7, 5] 18 = true :=
  enumDegDPAux_of_vals p_5575755 (enumTryVal_of_cont aux_5575756) p_5575757 p_5575758 p_5575759

private theorem p_5575765 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 7, 6] 17 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575766 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 7, 6] 17 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575767 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 7, 6] 17 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575768 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 7, 6] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575769 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 7, 6] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_557576 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 7, 5, 7, 6] 17 = true :=
  enumDegDPAux_of_vals p_5575765 p_5575766 p_5575767 p_5575768 p_5575769

private theorem p_557577 :
    enumTryVal 9 30 3 [5, 5, 7, 5, 7] 12 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_557578 :
    enumTryVal 9 30 3 [5, 5, 7, 5, 7] 12 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_557579 :
    enumTryVal 9 30 3 [5, 5, 7, 5, 7] 12 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem aux_55757 :
    enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 7, 5, 7] 12 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_557575) (enumTryVal_of_cont aux_557576) p_557577 p_557578 p_557579

theorem ok_55757 :
    enumTryVal 9 30 4 [5, 5, 7, 5] 10 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  (enumTryVal_of_cont aux_55757)

theorem ok_565669 :
    enumTryVal 9 30 3 [5, 6, 5, 6, 6] 15 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_56656755 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 7, 5] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_566567565 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 7, 5, 6] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566567566 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 7, 5, 6] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566567567 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 7, 5, 6] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566567568 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 7, 5, 6] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_566567569 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 7, 5, 6] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_56656756 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 6, 6, 5, 6, 7, 5, 6] 25 = true :=
  enumDegDPAux_of_vals p_566567565 p_566567566 p_566567567 p_566567568 p_566567569

private theorem p_56656757 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 7, 5] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56656758 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 7, 5] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56656759 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 7, 5] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5665675 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 6, 5, 6, 7, 5] 22 = true :=
  enumDegDPAux_of_vals p_56656755 (enumTryVal_of_cont aux_56656756) p_56656757 p_56656758 p_56656759

private theorem p_56656765 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 7, 6] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56656766 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 7, 6] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56656767 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 7, 6] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56656768 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 7, 6] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_56656769 :
    enumTryVal 9 30 1 [5, 6, 6, 5, 6, 7, 6] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5665676 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 6, 6, 5, 6, 7, 6] 21 = true :=
  enumDegDPAux_of_vals p_56656765 p_56656766 p_56656767 p_56656768 p_56656769

private theorem p_5665677 :
    enumTryVal 9 30 2 [5, 6, 6, 5, 6, 7] 17 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5665678 :
    enumTryVal 9 30 2 [5, 6, 6, 5, 6, 7] 17 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5665679 :
    enumTryVal 9 30 2 [5, 6, 6, 5, 6, 7] 17 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_566567 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 6, 5, 6, 7] 17 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5665675) (enumTryVal_of_cont aux_5665676) p_5665677 p_5665678 p_5665679

theorem ok_566567 :
    enumTryVal 9 30 3 [5, 6, 6, 5, 6] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_566567)

end H9D09
