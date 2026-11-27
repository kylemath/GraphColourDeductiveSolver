import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5555785 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555786 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555787 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555788 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555789 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555578 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 5, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_5555785 p_5555786 p_5555787 p_5555788 p_5555789

theorem ok_555578 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555578)

private theorem p_5565665 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_55656665 :
    enumTryVal 8 20 0 [5, 5, 6, 5, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55656666 :
    enumTryVal 8 20 0 [5, 5, 6, 5, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55656667 :
    enumTryVal 8 20 0 [5, 5, 6, 5, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55656668 :
    enumTryVal 8 20 0 [5, 5, 6, 5, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55656669 :
    enumTryVal 8 20 0 [5, 5, 6, 5, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5565666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 5, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_55656665 p_55656666 p_55656667 p_55656668 p_55656669

private theorem p_5565667 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565668 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565669 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556566 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5565665 (enumTryVal_of_cont aux_5565666) p_5565667 p_5565668 p_5565669

theorem ok_556566 :
    enumTryVal 8 20 2 [5, 5, 6, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556566)

private theorem p_5565775 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565776 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565777 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565778 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565779 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556577 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5565775 p_5565776 p_5565777 p_5565778 p_5565779

theorem ok_556577 :
    enumTryVal 8 20 2 [5, 5, 6, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556577)

private theorem p_5565785 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565786 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565787 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565788 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565789 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556578 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_5565785 p_5565786 p_5565787 p_5565788 p_5565789

theorem ok_556578 :
    enumTryVal 8 20 2 [5, 5, 6, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556578)

private theorem p_55895 :
    enumTryVal 8 20 3 [5, 5, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55896 :
    enumTryVal 8 20 3 [5, 5, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55897 :
    enumTryVal 8 20 3 [5, 5, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55898 :
    enumTryVal 8 20 3 [5, 5, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_55899 :
    enumTryVal 8 20 3 [5, 5, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5589 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_55895 p_55896 p_55897 p_55898 p_55899

theorem ok_5589 :
    enumTryVal 8 20 4 [5, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5589)

private theorem p_5656695 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656696 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656697 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656698 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656699 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565669 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 6, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_5656695 p_5656696 p_5656697 p_5656698 p_5656699

theorem ok_565669 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_565669)

private theorem p_5666655 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_56666565 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666566 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666567 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666568 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666569 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5666656 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 6, 6, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_56666565 p_56666566 p_56666567 p_56666568 p_56666569

private theorem p_56666575 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666576 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666577 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666578 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56666579 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5666657 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 6, 6, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_56666575 p_56666576 p_56666577 p_56666578 p_56666579

private theorem p_5666658 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666659 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566665 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5666655 (enumTryVal_of_cont aux_5666656) (enumTryVal_of_cont aux_5666657) p_5666658 p_5666659

theorem ok_566665 :
    enumTryVal 8 20 2 [5, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566665)

theorem ok_567579 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575755 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575756 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_57575755 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57575756 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57575757 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 5, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57575758 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57575759 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5757575 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 7, 5, 7, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_57575755 p_57575756 p_57575757 p_57575758 p_57575759

private theorem p_57575765 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57575766 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 5, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57575767 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57575768 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57575769 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5757576 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 7, 5, 7, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_57575765 p_57575766 p_57575767 p_57575768 p_57575769

private theorem p_5757577 :
    enumTryVal 8 20 1 [5, 7, 5, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5757578 :
    enumTryVal 8 20 1 [5, 7, 5, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5757579 :
    enumTryVal 8 20 1 [5, 7, 5, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_575757 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 7, 5, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5757575) (enumTryVal_of_cont aux_5757576) p_5757577 p_5757578 p_5757579

private theorem p_575758 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_575759 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57575 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_575755 p_575756 (enumTryVal_of_cont aux_575757) p_575758 p_575759

theorem ok_57575 :
    enumTryVal 8 20 3 [5, 7, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_57575)

theorem ok_576668 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_58785 :
    enumTryVal 8 20 3 [5, 8, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58786 :
    enumTryVal 8 20 3 [5, 8, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58787 :
    enumTryVal 8 20 3 [5, 8, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58788 :
    enumTryVal 8 20 3 [5, 8, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58789 :
    enumTryVal 8 20 3 [5, 8, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5878 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_58785 p_58786 p_58787 p_58788 p_58789

theorem ok_5878 :
    enumTryVal 8 20 4 [5, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5878)

theorem ok_5895 :
    enumTryVal 8 20 4 [5, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_58995 :
    enumTryVal 8 20 3 [5, 8, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58996 :
    enumTryVal 8 20 3 [5, 8, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58997 :
    enumTryVal 8 20 3 [5, 8, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58998 :
    enumTryVal 8 20 3 [5, 8, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58999 :
    enumTryVal 8 20 3 [5, 8, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5899 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_58995 p_58996 p_58997 p_58998 p_58999

theorem ok_5899 :
    enumTryVal 8 20 4 [5, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5899)

private theorem p_6765 :
    enumTryVal 8 20 4 [6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6766 :
    enumTryVal 8 20 4 [6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_67675 :
    enumTryVal 8 20 3 [6, 7, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67676 :
    enumTryVal 8 20 3 [6, 7, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_676775 :
    enumTryVal 8 20 2 [6, 7, 6, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_676776 :
    enumTryVal 8 20 2 [6, 7, 6, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_676777 :
    enumTryVal 8 20 2 [6, 7, 6, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_676778 :
    enumTryVal 8 20 2 [6, 7, 6, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_676779 :
    enumTryVal 8 20 2 [6, 7, 6, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_67677 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [6, 7, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_676775 p_676776 p_676777 p_676778 p_676779

private theorem p_67678 :
    enumTryVal 8 20 3 [6, 7, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67679 :
    enumTryVal 8 20 3 [6, 7, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6767 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_67675 p_67676 (enumTryVal_of_cont aux_67677) p_67678 p_67679

private theorem p_67685 :
    enumTryVal 8 20 3 [6, 7, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67686 :
    enumTryVal 8 20 3 [6, 7, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67687 :
    enumTryVal 8 20 3 [6, 7, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67688 :
    enumTryVal 8 20 3 [6, 7, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67689 :
    enumTryVal 8 20 3 [6, 7, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6768 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 7, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_67685 p_67686 p_67687 p_67688 p_67689

private theorem p_6769 :
    enumTryVal 8 20 4 [6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem aux_676 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_6765 p_6766 (enumTryVal_of_cont aux_6767) (enumTryVal_of_cont aux_6768) p_6769

theorem ok_676 :
    enumTryVal 8 20 5 [6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  (enumTryVal_of_cont aux_676)

end H9D08
