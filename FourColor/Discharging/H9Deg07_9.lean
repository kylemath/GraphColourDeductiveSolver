import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem p_5666755 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666756 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666757 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666758 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666759 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566675 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5666755 p_5666756 p_5666757 p_5666758 p_5666759

private theorem p_5666765 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666766 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666767 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666768 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666769 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566676 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5666765 p_5666766 p_5666767 p_5666768 p_5666769

private theorem p_5666775 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666776 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666777 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666778 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666779 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566677 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5666775 p_5666776 p_5666777 p_5666778 p_5666779

private theorem p_5666785 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666786 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666787 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666788 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666789 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566678 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_5666785 p_5666786 p_5666787 p_5666788 p_5666789

private theorem p_566679 :
    enumTryVal 7 10 1 [5, 6, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56667 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_566675) (enumTryVal_of_cont aux_566676) (enumTryVal_of_cont aux_566677) (enumTryVal_of_cont aux_566678) p_566679

theorem ok_56667 :
    enumTryVal 7 10 2 [5, 6, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56667)

private theorem p_566885 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566886 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566887 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566888 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566889 :
    enumTryVal 7 10 1 [5, 6, 6, 8, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56688 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_566885 p_566886 p_566887 p_566888 p_566889

theorem ok_56688 :
    enumTryVal 7 10 2 [5, 6, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56688)

private theorem p_567565 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567566 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5675675 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675676 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675677 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675678 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675679 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567567 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 5, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5675675 p_5675676 p_5675677 p_5675678 p_5675679

private theorem p_567568 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567569 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56756 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_567565 p_567566 (enumTryVal_of_cont aux_567567) p_567568 p_567569

theorem ok_56756 :
    enumTryVal 7 10 2 [5, 6, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56756)

private theorem p_567795 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567796 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567797 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567798 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567799 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56779 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_567795 p_567796 p_567797 p_567798 p_567799

theorem ok_56779 :
    enumTryVal 7 10 2 [5, 6, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56779)

private theorem p_56865 :
    enumTryVal 7 10 2 [5, 6, 8, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_568665 :
    enumTryVal 7 10 1 [5, 6, 8, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568666 :
    enumTryVal 7 10 1 [5, 6, 8, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568667 :
    enumTryVal 7 10 1 [5, 6, 8, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568668 :
    enumTryVal 7 10 1 [5, 6, 8, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568669 :
    enumTryVal 7 10 1 [5, 6, 8, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56866 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 8, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_568665 p_568666 p_568667 p_568668 p_568669

private theorem p_568675 :
    enumTryVal 7 10 1 [5, 6, 8, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568676 :
    enumTryVal 7 10 1 [5, 6, 8, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568677 :
    enumTryVal 7 10 1 [5, 6, 8, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568678 :
    enumTryVal 7 10 1 [5, 6, 8, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_568679 :
    enumTryVal 7 10 1 [5, 6, 8, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56867 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 8, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_568675 p_568676 p_568677 p_568678 p_568679

private theorem p_56868 :
    enumTryVal 7 10 2 [5, 6, 8, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56869 :
    enumTryVal 7 10 2 [5, 6, 8, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5686 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_56865 (enumTryVal_of_cont aux_56866) (enumTryVal_of_cont aux_56867) p_56868 p_56869

theorem ok_5686 :
    enumTryVal 7 10 3 [5, 6, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5686)

private theorem p_56955 :
    enumTryVal 7 10 2 [5, 6, 9, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56956 :
    enumTryVal 7 10 2 [5, 6, 9, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_569575 :
    enumTryVal 7 10 1 [5, 6, 9, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_569576 :
    enumTryVal 7 10 1 [5, 6, 9, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_569577 :
    enumTryVal 7 10 1 [5, 6, 9, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_569578 :
    enumTryVal 7 10 1 [5, 6, 9, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_569579 :
    enumTryVal 7 10 1 [5, 6, 9, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56957 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 9, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_569575 p_569576 p_569577 p_569578 p_569579

private theorem p_56958 :
    enumTryVal 7 10 2 [5, 6, 9, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56959 :
    enumTryVal 7 10 2 [5, 6, 9, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5695 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_56955 p_56956 (enumTryVal_of_cont aux_56957) p_56958 p_56959

theorem ok_5695 :
    enumTryVal 7 10 3 [5, 6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5695)

private theorem p_576765 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5767665 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767666 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767667 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767668 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767669 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_576766 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5767665 p_5767666 p_5767667 p_5767668 p_5767669

private theorem p_5767675 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767676 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767677 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767678 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767679 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_576767 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 6, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5767675 p_5767676 p_5767677 p_5767678 p_5767679

private theorem p_576768 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576769 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57676 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_576765 (enumTryVal_of_cont aux_576766) (enumTryVal_of_cont aux_576767) p_576768 p_576769

theorem ok_57676 :
    enumTryVal 7 10 2 [5, 7, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_57676)

private theorem p_58665 :
    enumTryVal 7 10 2 [5, 8, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_586665 :
    enumTryVal 7 10 1 [5, 8, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_586666 :
    enumTryVal 7 10 1 [5, 8, 6, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_586667 :
    enumTryVal 7 10 1 [5, 8, 6, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_586668 :
    enumTryVal 7 10 1 [5, 8, 6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_586669 :
    enumTryVal 7 10 1 [5, 8, 6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_58666 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 8, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_586665 p_586666 p_586667 p_586668 p_586669

private theorem p_58667 :
    enumTryVal 7 10 2 [5, 8, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58668 :
    enumTryVal 7 10 2 [5, 8, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58669 :
    enumTryVal 7 10 2 [5, 8, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5866 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 8, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_58665 (enumTryVal_of_cont aux_58666) p_58667 p_58668 p_58669

theorem ok_5866 :
    enumTryVal 7 10 3 [5, 8, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5866)

private theorem p_58685 :
    enumTryVal 7 10 2 [5, 8, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58686 :
    enumTryVal 7 10 2 [5, 8, 6, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58687 :
    enumTryVal 7 10 2 [5, 8, 6, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58688 :
    enumTryVal 7 10 2 [5, 8, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58689 :
    enumTryVal 7 10 2 [5, 8, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5868 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 8, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_58685 p_58686 p_58687 p_58688 p_58689

theorem ok_5868 :
    enumTryVal 7 10 3 [5, 8, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5868)

private theorem p_66795 :
    enumTryVal 7 10 2 [6, 6, 7, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66796 :
    enumTryVal 7 10 2 [6, 6, 7, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66797 :
    enumTryVal 7 10 2 [6, 6, 7, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66798 :
    enumTryVal 7 10 2 [6, 6, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66799 :
    enumTryVal 7 10 2 [6, 6, 7, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6679 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 6, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_66795 p_66796 p_66797 p_66798 p_66799

theorem ok_6679 :
    enumTryVal 7 10 3 [6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_6679)

theorem ok_6776 :
    enumTryVal 7 10 3 [6, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6795 :
    enumTryVal 7 10 3 [6, 7, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6796 :
    enumTryVal 7 10 3 [6, 7, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_67975 :
    enumTryVal 7 10 2 [6, 7, 9, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67976 :
    enumTryVal 7 10 2 [6, 7, 9, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67977 :
    enumTryVal 7 10 2 [6, 7, 9, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67978 :
    enumTryVal 7 10 2 [6, 7, 9, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67979 :
    enumTryVal 7 10 2 [6, 7, 9, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6797 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 7, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_67975 p_67976 p_67977 p_67978 p_67979

private theorem p_67985 :
    enumTryVal 7 10 2 [6, 7, 9, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67986 :
    enumTryVal 7 10 2 [6, 7, 9, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67987 :
    enumTryVal 7 10 2 [6, 7, 9, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67988 :
    enumTryVal 7 10 2 [6, 7, 9, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67989 :
    enumTryVal 7 10 2 [6, 7, 9, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6798 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 7, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_67985 p_67986 p_67987 p_67988 p_67989

private theorem p_67995 :
    enumTryVal 7 10 2 [6, 7, 9, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67996 :
    enumTryVal 7 10 2 [6, 7, 9, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67997 :
    enumTryVal 7 10 2 [6, 7, 9, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67998 :
    enumTryVal 7 10 2 [6, 7, 9, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67999 :
    enumTryVal 7 10 2 [6, 7, 9, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6799 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 7, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_67995 p_67996 p_67997 p_67998 p_67999

private theorem aux_679 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [6, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_6795 p_6796 (enumTryVal_of_cont aux_6797) (enumTryVal_of_cont aux_6798) (enumTryVal_of_cont aux_6799)

theorem ok_679 :
    enumTryVal 7 10 4 [6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  (enumTryVal_of_cont aux_679)

end H9D07
