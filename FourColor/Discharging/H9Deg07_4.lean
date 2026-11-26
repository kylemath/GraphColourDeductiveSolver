import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 7 10 3 [5, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 2 [6, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true ∧
    enumTryVal 7 10 4 [6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

theorem ok_5765 :
    enumTryVal 7 10 3 [5, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  pruned_ok.1

theorem ok_66665 :
    enumTryVal 7 10 2 [6, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  pruned_ok.2.1

theorem ok_685 :
    enumTryVal 7 10 4 [6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  pruned_ok.2.2

private theorem p_557565 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557566 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557567 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557568 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557569 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55756 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_557565 p_557566 p_557567 p_557568 p_557569

theorem ok_55756 :
    enumTryVal 7 10 2 [5, 5, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55756)

private theorem p_557765 :
    enumTryVal 7 10 1 [5, 5, 7, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557766 :
    enumTryVal 7 10 1 [5, 5, 7, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5577675 :
    enumTryVal 7 10 0 [5, 5, 7, 7, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5577676 :
    enumTryVal 7 10 0 [5, 5, 7, 7, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5577677 :
    enumTryVal 7 10 0 [5, 5, 7, 7, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5577678 :
    enumTryVal 7 10 0 [5, 5, 7, 7, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5577679 :
    enumTryVal 7 10 0 [5, 5, 7, 7, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_557767 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 7, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5577675 p_5577676 p_5577677 p_5577678 p_5577679

private theorem p_557768 :
    enumTryVal 7 10 1 [5, 5, 7, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557769 :
    enumTryVal 7 10 1 [5, 5, 7, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55776 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_557765 p_557766 (enumTryVal_of_cont aux_557767) p_557768 p_557769

theorem ok_55776 :
    enumTryVal 7 10 2 [5, 5, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55776)

private theorem p_557855 :
    enumTryVal 7 10 1 [5, 5, 7, 8, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557856 :
    enumTryVal 7 10 1 [5, 5, 7, 8, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557857 :
    enumTryVal 7 10 1 [5, 5, 7, 8, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557858 :
    enumTryVal 7 10 1 [5, 5, 7, 8, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557859 :
    enumTryVal 7 10 1 [5, 5, 7, 8, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55785 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_557855 p_557856 p_557857 p_557858 p_557859

private theorem p_557865 :
    enumTryVal 7 10 1 [5, 5, 7, 8, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557866 :
    enumTryVal 7 10 1 [5, 5, 7, 8, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557867 :
    enumTryVal 7 10 1 [5, 5, 7, 8, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557868 :
    enumTryVal 7 10 1 [5, 5, 7, 8, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557869 :
    enumTryVal 7 10 1 [5, 5, 7, 8, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55786 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_557865 p_557866 p_557867 p_557868 p_557869

private theorem p_55787 :
    enumTryVal 7 10 2 [5, 5, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55788 :
    enumTryVal 7 10 2 [5, 5, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55789 :
    enumTryVal 7 10 2 [5, 5, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5578 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 7, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55785) (enumTryVal_of_cont aux_55786) p_55787 p_55788 p_55789

theorem ok_5578 :
    enumTryVal 7 10 3 [5, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5578)

private theorem p_56595 :
    enumTryVal 7 10 2 [5, 6, 5, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56596 :
    enumTryVal 7 10 2 [5, 6, 5, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56597 :
    enumTryVal 7 10 2 [5, 6, 5, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56598 :
    enumTryVal 7 10 2 [5, 6, 5, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56599 :
    enumTryVal 7 10 2 [5, 6, 5, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5659 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_56595 p_56596 p_56597 p_56598 p_56599

theorem ok_5659 :
    enumTryVal 7 10 3 [5, 6, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5659)

private theorem p_5675855 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 8, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675856 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 8, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675857 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 8, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675858 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 8, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675859 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 8, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567585 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_5675855 p_5675856 p_5675857 p_5675858 p_5675859

private theorem p_567586 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567587 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567588 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567589 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56758 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_567585) p_567586 p_567587 p_567588 p_567589

theorem ok_56758 :
    enumTryVal 7 10 2 [5, 6, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56758)

private theorem p_56895 :
    enumTryVal 7 10 2 [5, 6, 8, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56896 :
    enumTryVal 7 10 2 [5, 6, 8, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56897 :
    enumTryVal 7 10 2 [5, 6, 8, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56898 :
    enumTryVal 7 10 2 [5, 6, 8, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56899 :
    enumTryVal 7 10 2 [5, 6, 8, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5689 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_56895 p_56896 p_56897 p_56898 p_56899

theorem ok_5689 :
    enumTryVal 7 10 3 [5, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5689)

private theorem p_576665 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5766665 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766666 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766667 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766668 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766669 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_576666 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5766665 p_5766666 p_5766667 p_5766668 p_5766669

private theorem p_5766675 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766676 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766677 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766678 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5766679 :
    enumTryVal 7 10 0 [5, 7, 6, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_576667 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5766675 p_5766676 p_5766677 p_5766678 p_5766679

private theorem p_576668 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576669 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57666 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_576665 (enumTryVal_of_cont aux_576666) (enumTryVal_of_cont aux_576667) p_576668 p_576669

theorem ok_57666 :
    enumTryVal 7 10 2 [5, 7, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_57666)

private theorem p_58765 :
    enumTryVal 7 10 2 [5, 8, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58766 :
    enumTryVal 7 10 2 [5, 8, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58767 :
    enumTryVal 7 10 2 [5, 8, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58768 :
    enumTryVal 7 10 2 [5, 8, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58769 :
    enumTryVal 7 10 2 [5, 8, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5876 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 8, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_58765 p_58766 p_58767 p_58768 p_58769

theorem ok_5876 :
    enumTryVal 7 10 3 [5, 8, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5876)

theorem ok_5886 :
    enumTryVal 7 10 3 [5, 8, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_667695 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667696 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667697 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667698 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_667699 :
    enumTryVal 7 10 1 [6, 6, 7, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_66769 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [6, 6, 7, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_667695 p_667696 p_667697 p_667698 p_667699

theorem ok_66769 :
    enumTryVal 7 10 2 [6, 6, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_66769)

private theorem p_67795 :
    enumTryVal 7 10 2 [6, 7, 7, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67796 :
    enumTryVal 7 10 2 [6, 7, 7, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67797 :
    enumTryVal 7 10 2 [6, 7, 7, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67798 :
    enumTryVal 7 10 2 [6, 7, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67799 :
    enumTryVal 7 10 2 [6, 7, 7, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6779 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 7, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_67795 p_67796 p_67797 p_67798 p_67799

theorem ok_6779 :
    enumTryVal 7 10 3 [6, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_6779)

end H9D07
