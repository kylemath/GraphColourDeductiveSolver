import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5557665 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_55576665 :
    enumTryVal 8 20 0 [5, 5, 5, 7, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55576666 :
    enumTryVal 8 20 0 [5, 5, 5, 7, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55576667 :
    enumTryVal 8 20 0 [5, 5, 5, 7, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55576668 :
    enumTryVal 8 20 0 [5, 5, 5, 7, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55576669 :
    enumTryVal 8 20 0 [5, 5, 5, 7, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5557666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 5, 7, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_55576665 p_55576666 p_55576667 p_55576668 p_55576669

private theorem p_5557667 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557668 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557669 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555766 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5557665 (enumTryVal_of_cont aux_5557666) p_5557667 p_5557668 p_5557669

theorem ok_555766 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555766)

private theorem p_5565655 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565656 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565657 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565658 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565659 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556565 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5565655 p_5565656 p_5565657 p_5565658 p_5565659

theorem ok_556565 :
    enumTryVal 8 20 2 [5, 5, 6, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556565)

private theorem p_5565685 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565686 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565687 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565688 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565689 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556568 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_5565685 p_5565686 p_5565687 p_5565688 p_5565689

theorem ok_556568 :
    enumTryVal 8 20 2 [5, 5, 6, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556568)

private theorem p_55675755 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675756 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675757 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675758 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675759 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5567575 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 7, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_55675755 p_55675756 p_55675757 p_55675758 p_55675759

private theorem p_55675765 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675766 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675767 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675768 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55675769 :
    enumTryVal 8 20 0 [5, 5, 6, 7, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5567576 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 7, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_55675765 p_55675766 p_55675767 p_55675768 p_55675769

private theorem p_5567577 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567578 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5567579 :
    enumTryVal 8 20 1 [5, 5, 6, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556757 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5567575) (enumTryVal_of_cont aux_5567576) p_5567577 p_5567578 p_5567579

theorem ok_556757 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556757)

private theorem p_556985 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556986 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556987 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556988 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_556989 :
    enumTryVal 8 20 2 [5, 5, 6, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55698 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_556985 p_556986 p_556987 p_556988 p_556989

theorem ok_55698 :
    enumTryVal 8 20 3 [5, 5, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55698)

private theorem p_5665685 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665686 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665687 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665688 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665689 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566568 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 5, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_5665685 p_5665686 p_5665687 p_5665688 p_5665689

theorem ok_566568 :
    enumTryVal 8 20 2 [5, 6, 6, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566568)

private theorem p_5675855 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5675856 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5675857 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5675858 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5675859 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_567585 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 7, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_5675855 p_5675856 p_5675857 p_5675858 p_5675859

private theorem p_567586 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567587 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567588 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567589 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56758 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_567585) p_567586 p_567587 p_567588 p_567589

theorem ok_56758 :
    enumTryVal 8 20 3 [5, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56758)

private theorem p_56766755 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766756 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766757 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766758 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766759 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5676675 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 6, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_56766755 p_56766756 p_56766757 p_56766758 p_56766759

private theorem p_56766765 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766766 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766767 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766768 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56766769 :
    enumTryVal 8 20 0 [5, 6, 7, 6, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5676676 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 7, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_56766765 p_56766766 p_56766767 p_56766768 p_56766769

private theorem p_5676677 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676678 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5676679 :
    enumTryVal 8 20 1 [5, 6, 7, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_567667 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 7, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5676675) (enumTryVal_of_cont aux_5676676) p_5676677 p_5676678 p_5676679

theorem ok_567667 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_567667)

private theorem p_568875 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568876 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568877 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568878 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568879 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56887 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_568875 p_568876 p_568877 p_568878 p_568879

theorem ok_56887 :
    enumTryVal 8 20 3 [5, 6, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56887)

private theorem p_569795 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569796 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569797 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569798 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569799 :
    enumTryVal 8 20 2 [5, 6, 9, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56979 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_569795 p_569796 p_569797 p_569798 p_569799

theorem ok_56979 :
    enumTryVal 8 20 3 [5, 6, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56979)

private theorem p_576685 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576686 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576687 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576688 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576689 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57668 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_576685 p_576686 p_576687 p_576688 p_576689

theorem ok_57668 :
    enumTryVal 8 20 3 [5, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_57668)

private theorem p_58695 :
    enumTryVal 8 20 3 [5, 8, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58696 :
    enumTryVal 8 20 3 [5, 8, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58697 :
    enumTryVal 8 20 3 [5, 8, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58698 :
    enumTryVal 8 20 3 [5, 8, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58699 :
    enumTryVal 8 20 3 [5, 8, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5869 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_58695 p_58696 p_58697 p_58698 p_58699

theorem ok_5869 :
    enumTryVal 8 20 4 [5, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5869)

private theorem p_67895 :
    enumTryVal 8 20 3 [6, 7, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67896 :
    enumTryVal 8 20 3 [6, 7, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67897 :
    enumTryVal 8 20 3 [6, 7, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67898 :
    enumTryVal 8 20 3 [6, 7, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67899 :
    enumTryVal 8 20 3 [6, 7, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6789 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 7, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_67895 p_67896 p_67897 p_67898 p_67899

theorem ok_6789 :
    enumTryVal 8 20 4 [6, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6789)

private theorem p_6875 :
    enumTryVal 8 20 4 [6, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6876 :
    enumTryVal 8 20 4 [6, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_68775 :
    enumTryVal 8 20 3 [6, 8, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68776 :
    enumTryVal 8 20 3 [6, 8, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68777 :
    enumTryVal 8 20 3 [6, 8, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68778 :
    enumTryVal 8 20 3 [6, 8, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68779 :
    enumTryVal 8 20 3 [6, 8, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6877 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 8, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_68775 p_68776 p_68777 p_68778 p_68779

private theorem p_68785 :
    enumTryVal 8 20 3 [6, 8, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68786 :
    enumTryVal 8 20 3 [6, 8, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68787 :
    enumTryVal 8 20 3 [6, 8, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68788 :
    enumTryVal 8 20 3 [6, 8, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68789 :
    enumTryVal 8 20 3 [6, 8, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6878 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 8, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_68785 p_68786 p_68787 p_68788 p_68789

private theorem p_68795 :
    enumTryVal 8 20 3 [6, 8, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68796 :
    enumTryVal 8 20 3 [6, 8, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68797 :
    enumTryVal 8 20 3 [6, 8, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68798 :
    enumTryVal 8 20 3 [6, 8, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68799 :
    enumTryVal 8 20 3 [6, 8, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6879 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 8, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_68795 p_68796 p_68797 p_68798 p_68799

private theorem aux_687 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_6875 p_6876 (enumTryVal_of_cont aux_6877) (enumTryVal_of_cont aux_6878) (enumTryVal_of_cont aux_6879)

theorem ok_687 :
    enumTryVal 8 20 5 [6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  (enumTryVal_of_cont aux_687)

end H9D08
