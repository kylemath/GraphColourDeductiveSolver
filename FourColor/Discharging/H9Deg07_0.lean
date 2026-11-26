import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 7 10 3 [5, 6, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 3 [5, 8, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 3 [6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 5 [7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true := by
  decide +kernel

theorem ok_5655 :
    enumTryVal 7 10 3 [5, 6, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  pruned_ok.1

theorem ok_5865 :
    enumTryVal 7 10 3 [5, 8, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  pruned_ok.2.1

theorem ok_6675 :
    enumTryVal 7 10 3 [6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  pruned_ok.2.2.1

theorem ok_76 :
    enumTryVal 7 10 5 [7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true :=
  pruned_ok.2.2.2

private theorem p_555765 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555766 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555767 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555768 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555769 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55576 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_555765 p_555766 p_555767 p_555768 p_555769

theorem ok_55576 :
    enumTryVal 7 10 2 [5, 5, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55576)

private theorem p_556655 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556656 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556657 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556658 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556659 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55665 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_556655 p_556656 p_556657 p_556658 p_556659

theorem ok_55665 :
    enumTryVal 7 10 2 [5, 5, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55665)

private theorem p_556695 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556696 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556697 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556698 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556699 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55669 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_556695 p_556696 p_556697 p_556698 p_556699

theorem ok_55669 :
    enumTryVal 7 10 2 [5, 5, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55669)

private theorem p_557655 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557656 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557657 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557658 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557659 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55765 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_557655 p_557656 p_557657 p_557658 p_557659

theorem ok_55765 :
    enumTryVal 7 10 2 [5, 5, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55765)

private theorem p_557685 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557686 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557687 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557688 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557689 :
    enumTryVal 7 10 1 [5, 5, 7, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55768 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_557685 p_557686 p_557687 p_557688 p_557689

theorem ok_55768 :
    enumTryVal 7 10 2 [5, 5, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55768)

private theorem p_557775 :
    enumTryVal 7 10 1 [5, 5, 7, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557776 :
    enumTryVal 7 10 1 [5, 5, 7, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557777 :
    enumTryVal 7 10 1 [5, 5, 7, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557778 :
    enumTryVal 7 10 1 [5, 5, 7, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557779 :
    enumTryVal 7 10 1 [5, 5, 7, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55777 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_557775 p_557776 p_557777 p_557778 p_557779

theorem ok_55777 :
    enumTryVal 7 10 2 [5, 5, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55777)

private theorem p_567665 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5676665 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676666 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676667 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676668 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676669 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567666 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5676665 p_5676666 p_5676667 p_5676668 p_5676669

private theorem p_5676675 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676676 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676677 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676678 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676679 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567667 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5676675 p_5676676 p_5676677 p_5676678 p_5676679

private theorem p_5676685 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676686 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676687 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676688 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676689 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567668 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_5676685 p_5676686 p_5676687 p_5676688 p_5676689

private theorem p_5676695 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676696 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676697 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676698 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676699 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567669 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 6, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_5676695 p_5676696 p_5676697 p_5676698 p_5676699

private theorem aux_56766 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_567665 (enumTryVal_of_cont aux_567666) (enumTryVal_of_cont aux_567667) (enumTryVal_of_cont aux_567668) (enumTryVal_of_cont aux_567669)

theorem ok_56766 :
    enumTryVal 7 10 2 [5, 6, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56766)

private theorem p_567755 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567756 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5677575 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677576 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677577 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677578 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5677579 :
    enumTryVal 7 10 0 [5, 6, 7, 7, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567757 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5677575 p_5677576 p_5677577 p_5677578 p_5677579

private theorem p_567758 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567759 :
    enumTryVal 7 10 1 [5, 6, 7, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56775 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_567755 p_567756 (enumTryVal_of_cont aux_567757) p_567758 p_567759

theorem ok_56775 :
    enumTryVal 7 10 2 [5, 6, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56775)

private theorem p_57855 :
    enumTryVal 7 10 2 [5, 7, 8, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57856 :
    enumTryVal 7 10 2 [5, 7, 8, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57857 :
    enumTryVal 7 10 2 [5, 7, 8, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57858 :
    enumTryVal 7 10 2 [5, 7, 8, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57859 :
    enumTryVal 7 10 2 [5, 7, 8, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5785 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_57855 p_57856 p_57857 p_57858 p_57859

theorem ok_5785 :
    enumTryVal 7 10 3 [5, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5785)

private theorem p_67895 :
    enumTryVal 7 10 2 [6, 7, 8, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67896 :
    enumTryVal 7 10 2 [6, 7, 8, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67897 :
    enumTryVal 7 10 2 [6, 7, 8, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67898 :
    enumTryVal 7 10 2 [6, 7, 8, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67899 :
    enumTryVal 7 10 2 [6, 7, 8, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6789 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 7, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_67895 p_67896 p_67897 p_67898 p_67899

theorem ok_6789 :
    enumTryVal 7 10 3 [6, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_6789)

theorem ok_9 :
    enumTryVal 7 10 6 [] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 6) = true := by
  decide +kernel

end H9D07
