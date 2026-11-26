import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 7 10 2 [5, 6, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 3 [5, 8, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 2 [6, 6, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

theorem ok_56755 :
    enumTryVal 7 10 2 [5, 6, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  pruned_ok.1

theorem ok_5875 :
    enumTryVal 7 10 3 [5, 8, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  pruned_ok.2.1

theorem ok_66765 :
    enumTryVal 7 10 2 [6, 6, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  pruned_ok.2.2

private theorem p_557595 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557596 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557597 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557598 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557599 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55759 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_557595 p_557596 p_557597 p_557598 p_557599

theorem ok_55759 :
    enumTryVal 7 10 2 [5, 5, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55759)

private theorem p_557695 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557696 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557697 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557698 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557699 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55769 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_557695 p_557696 p_557697 p_557698 p_557699

theorem ok_55769 :
    enumTryVal 7 10 2 [5, 5, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55769)

private theorem p_566955 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566956 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5669575 :
    enumTryVal 7 10 0 [5, 6, 6, 9, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5669576 :
    enumTryVal 7 10 0 [5, 6, 6, 9, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5669577 :
    enumTryVal 7 10 0 [5, 6, 6, 9, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5669578 :
    enumTryVal 7 10 0 [5, 6, 6, 9, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5669579 :
    enumTryVal 7 10 0 [5, 6, 6, 9, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566957 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 9, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5669575 p_5669576 p_5669577 p_5669578 p_5669579

private theorem p_566958 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566959 :
    enumTryVal 7 10 1 [5, 6, 6, 9, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56695 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_566955 p_566956 (enumTryVal_of_cont aux_566957) p_566958 p_566959

theorem ok_56695 :
    enumTryVal 7 10 2 [5, 6, 6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56695)

private theorem p_5676755 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676756 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676757 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676758 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676759 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567675 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5676755 p_5676756 p_5676757 p_5676758 p_5676759

private theorem p_5676765 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676766 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676767 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676768 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676769 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567676 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5676765 p_5676766 p_5676767 p_5676768 p_5676769

private theorem p_5676775 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676776 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676777 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676778 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676779 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567677 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5676775 p_5676776 p_5676777 p_5676778 p_5676779

private theorem p_567678 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567679 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56767 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_567675) (enumTryVal_of_cont aux_567676) (enumTryVal_of_cont aux_567677) p_567678 p_567679

theorem ok_56767 :
    enumTryVal 7 10 2 [5, 6, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56767)

private theorem p_56965 :
    enumTryVal 7 10 2 [5, 6, 9, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_569665 :
    enumTryVal 7 10 1 [5, 6, 9, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_569666 :
    enumTryVal 7 10 1 [5, 6, 9, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_569667 :
    enumTryVal 7 10 1 [5, 6, 9, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_569668 :
    enumTryVal 7 10 1 [5, 6, 9, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_569669 :
    enumTryVal 7 10 1 [5, 6, 9, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56966 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 9, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_569665 p_569666 p_569667 p_569668 p_569669

private theorem p_56967 :
    enumTryVal 7 10 2 [5, 6, 9, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56968 :
    enumTryVal 7 10 2 [5, 6, 9, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56969 :
    enumTryVal 7 10 2 [5, 6, 9, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5696 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_56965 (enumTryVal_of_cont aux_56966) p_56967 p_56968 p_56969

theorem ok_5696 :
    enumTryVal 7 10 3 [5, 6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5696)

private theorem p_575755 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575756 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5757575 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757576 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757577 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757578 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5757579 :
    enumTryVal 7 10 0 [5, 7, 5, 7, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_575757 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 5, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5757575 p_5757576 p_5757577 p_5757578 p_5757579

private theorem p_575758 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_575759 :
    enumTryVal 7 10 1 [5, 7, 5, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57575 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_575755 p_575756 (enumTryVal_of_cont aux_575757) p_575758 p_575759

theorem ok_57575 :
    enumTryVal 7 10 2 [5, 7, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_57575)

private theorem p_5767755 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767756 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767757 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 7, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767758 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767759 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_576775 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 6, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5767755 p_5767756 p_5767757 p_5767758 p_5767759

private theorem p_576776 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576777 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576778 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576779 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57677 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_576775) p_576776 p_576777 p_576778 p_576779

theorem ok_57677 :
    enumTryVal 7 10 2 [5, 7, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_57677)

private theorem p_57795 :
    enumTryVal 7 10 2 [5, 7, 7, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57796 :
    enumTryVal 7 10 2 [5, 7, 7, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57797 :
    enumTryVal 7 10 2 [5, 7, 7, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57798 :
    enumTryVal 7 10 2 [5, 7, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57799 :
    enumTryVal 7 10 2 [5, 7, 7, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5779 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_57795 p_57796 p_57797 p_57798 p_57799

theorem ok_5779 :
    enumTryVal 7 10 3 [5, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5779)

private theorem p_57875 :
    enumTryVal 7 10 2 [5, 7, 8, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57876 :
    enumTryVal 7 10 2 [5, 7, 8, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57877 :
    enumTryVal 7 10 2 [5, 7, 8, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57878 :
    enumTryVal 7 10 2 [5, 7, 8, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57879 :
    enumTryVal 7 10 2 [5, 7, 8, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5787 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_57875 p_57876 p_57877 p_57878 p_57879

theorem ok_5787 :
    enumTryVal 7 10 3 [5, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5787)

private theorem p_58675 :
    enumTryVal 7 10 2 [5, 8, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58676 :
    enumTryVal 7 10 2 [5, 8, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58677 :
    enumTryVal 7 10 2 [5, 8, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58678 :
    enumTryVal 7 10 2 [5, 8, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58679 :
    enumTryVal 7 10 2 [5, 8, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5867 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 8, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_58675 p_58676 p_58677 p_58678 p_58679

theorem ok_5867 :
    enumTryVal 7 10 3 [5, 8, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5867)

private theorem p_67785 :
    enumTryVal 7 10 2 [6, 7, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67786 :
    enumTryVal 7 10 2 [6, 7, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67787 :
    enumTryVal 7 10 2 [6, 7, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67788 :
    enumTryVal 7 10 2 [6, 7, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67789 :
    enumTryVal 7 10 2 [6, 7, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6778 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 7, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_67785 p_67786 p_67787 p_67788 p_67789

theorem ok_6778 :
    enumTryVal 7 10 3 [6, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_6778)

end H9D07
