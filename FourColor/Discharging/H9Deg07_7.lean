import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 7 10 2 [5, 7, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 2 [6, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 5 [7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true := by
  decide +kernel

theorem ok_57665 :
    enumTryVal 7 10 2 [5, 7, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  pruned_ok.1

theorem ok_66675 :
    enumTryVal 7 10 2 [6, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  pruned_ok.2.1

theorem ok_75 :
    enumTryVal 7 10 5 [7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true :=
  pruned_ok.2.2

private theorem p_555695 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555696 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555697 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555698 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555699 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55569 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 5, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_555695 p_555696 p_555697 p_555698 p_555699

theorem ok_55569 :
    enumTryVal 7 10 2 [5, 5, 5, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55569)

private theorem p_556765 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5567665 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567666 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567667 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567668 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567669 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_556766 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5567665 p_5567666 p_5567667 p_5567668 p_5567669

private theorem p_5567675 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567676 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567677 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567678 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5567679 :
    enumTryVal 7 10 0 [5, 5, 6, 7, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_556767 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 6, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5567675 p_5567676 p_5567677 p_5567678 p_5567679

private theorem p_556768 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556769 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55676 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_556765 (enumTryVal_of_cont aux_556766) (enumTryVal_of_cont aux_556767) p_556768 p_556769

theorem ok_55676 :
    enumTryVal 7 10 2 [5, 5, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55676)

private theorem p_557675 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5576765 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5576766 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5576767 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5576768 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5576769 :
    enumTryVal 7 10 0 [5, 5, 7, 6, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_557676 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 7, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5576765 p_5576766 p_5576767 p_5576768 p_5576769

private theorem p_557677 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557678 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557679 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55767 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_557675 (enumTryVal_of_cont aux_557676) p_557677 p_557678 p_557679

theorem ok_55767 :
    enumTryVal 7 10 2 [5, 5, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55767)

private theorem p_557755 :
    enumTryVal 7 10 1 [5, 5, 7, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557756 :
    enumTryVal 7 10 1 [5, 5, 7, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5577575 :
    enumTryVal 7 10 0 [5, 5, 7, 7, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5577576 :
    enumTryVal 7 10 0 [5, 5, 7, 7, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5577577 :
    enumTryVal 7 10 0 [5, 5, 7, 7, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5577578 :
    enumTryVal 7 10 0 [5, 5, 7, 7, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5577579 :
    enumTryVal 7 10 0 [5, 5, 7, 7, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_557757 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 7, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5577575 p_5577576 p_5577577 p_5577578 p_5577579

private theorem p_557758 :
    enumTryVal 7 10 1 [5, 5, 7, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557759 :
    enumTryVal 7 10 1 [5, 5, 7, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55775 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_557755 p_557756 (enumTryVal_of_cont aux_557757) p_557758 p_557759

theorem ok_55775 :
    enumTryVal 7 10 2 [5, 5, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55775)

private theorem p_566995 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566996 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566997 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566998 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566999 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56699 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_566995 p_566996 p_566997 p_566998 p_566999

theorem ok_56699 :
    enumTryVal 7 10 2 [5, 6, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56699)

private theorem p_567785 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567786 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567787 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567788 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567789 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56778 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_567785 p_567786 p_567787 p_567788 p_567789

theorem ok_56778 :
    enumTryVal 7 10 2 [5, 6, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56778)

private theorem p_666765 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_6667665 :
    enumTryVal 7 10 0 [6, 6, 6, 7, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6667666 :
    enumTryVal 7 10 0 [6, 6, 6, 7, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6667667 :
    enumTryVal 7 10 0 [6, 6, 6, 7, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6667668 :
    enumTryVal 7 10 0 [6, 6, 6, 7, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6667669 :
    enumTryVal 7 10 0 [6, 6, 6, 7, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_666766 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [6, 6, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_6667665 p_6667666 p_6667667 p_6667668 p_6667669

private theorem p_6667675 :
    enumTryVal 7 10 0 [6, 6, 6, 7, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6667676 :
    enumTryVal 7 10 0 [6, 6, 6, 7, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6667677 :
    enumTryVal 7 10 0 [6, 6, 6, 7, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6667678 :
    enumTryVal 7 10 0 [6, 6, 6, 7, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_6667679 :
    enumTryVal 7 10 0 [6, 6, 6, 7, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_666767 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [6, 6, 6, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_6667675 p_6667676 p_6667677 p_6667678 p_6667679

private theorem p_666768 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666769 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_66676 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [6, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_666765 (enumTryVal_of_cont aux_666766) (enumTryVal_of_cont aux_666767) p_666768 p_666769

theorem ok_66676 :
    enumTryVal 7 10 2 [6, 6, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_66676)

private theorem p_666775 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666776 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666777 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666778 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_666779 :
    enumTryVal 7 10 1 [6, 6, 6, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_66677 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [6, 6, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_666775 p_666776 p_666777 p_666778 p_666779

theorem ok_66677 :
    enumTryVal 7 10 2 [6, 6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_66677)

private theorem p_66785 :
    enumTryVal 7 10 2 [6, 6, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66786 :
    enumTryVal 7 10 2 [6, 6, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66787 :
    enumTryVal 7 10 2 [6, 6, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66788 :
    enumTryVal 7 10 2 [6, 6, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66789 :
    enumTryVal 7 10 2 [6, 6, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6678 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_66785 p_66786 p_66787 p_66788 p_66789

theorem ok_6678 :
    enumTryVal 7 10 3 [6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_6678)

private theorem p_6895 :
    enumTryVal 7 10 3 [6, 8, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6896 :
    enumTryVal 7 10 3 [6, 8, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6897 :
    enumTryVal 7 10 3 [6, 8, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6898 :
    enumTryVal 7 10 3 [6, 8, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6899 :
    enumTryVal 7 10 3 [6, 8, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_689 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [6, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_6895 p_6896 p_6897 p_6898 p_6899

theorem ok_689 :
    enumTryVal 7 10 4 [6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  (enumTryVal_of_cont aux_689)

private theorem p_775 :
    enumTryVal 7 10 4 [7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

private theorem p_776 :
    enumTryVal 7 10 4 [7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

private theorem p_7775 :
    enumTryVal 7 10 3 [7, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_7776 :
    enumTryVal 7 10 3 [7, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_7777 :
    enumTryVal 7 10 3 [7, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_7778 :
    enumTryVal 7 10 3 [7, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_7779 :
    enumTryVal 7 10 3 [7, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_777 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [7, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_7775 p_7776 p_7777 p_7778 p_7779

private theorem p_7785 :
    enumTryVal 7 10 3 [7, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_7786 :
    enumTryVal 7 10 3 [7, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_7787 :
    enumTryVal 7 10 3 [7, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_7788 :
    enumTryVal 7 10 3 [7, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_7789 :
    enumTryVal 7 10 3 [7, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_778 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [7, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_7785 p_7786 p_7787 p_7788 p_7789

private theorem p_779 :
    enumTryVal 7 10 4 [7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

private theorem aux_77 :
    enumDegDPAux 7 outR inBClq embReqs 10 5 [7, 7] 0 = true :=
  enumDegDPAux_of_vals p_775 p_776 (enumTryVal_of_cont aux_777) (enumTryVal_of_cont aux_778) p_779

theorem ok_77 :
    enumTryVal 7 10 5 [7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true :=
  (enumTryVal_of_cont aux_77)

end H9D07
