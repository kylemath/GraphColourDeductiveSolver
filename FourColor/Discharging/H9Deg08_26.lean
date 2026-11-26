import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5556855 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556856 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556857 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556858 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556859 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555685 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_5556855 p_5556856 p_5556857 p_5556858 p_5556859

private theorem p_5556865 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556866 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556867 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556868 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556869 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555686 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_5556865 p_5556866 p_5556867 p_5556868 p_5556869

private theorem p_5556875 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556876 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556877 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556878 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556879 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555687 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_5556875 p_5556876 p_5556877 p_5556878 p_5556879

private theorem p_555688 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555689 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55568 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 6, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555685) (enumTryVal_of_cont aux_555686) (enumTryVal_of_cont aux_555687) p_555688 p_555689

theorem ok_55568 :
    enumTryVal 8 20 3 [5, 5, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55568)

private theorem p_5565675 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565676 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565677 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565678 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565679 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556567 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5565675 p_5565676 p_5565677 p_5565678 p_5565679

theorem ok_556567 :
    enumTryVal 8 20 2 [5, 5, 6, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556567)

private theorem p_5566795 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566796 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566797 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566798 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566799 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556679 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_5566795 p_5566796 p_5566797 p_5566798 p_5566799

theorem ok_556679 :
    enumTryVal 8 20 2 [5, 5, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556679)

private theorem p_5576575 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_55765765 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55765766 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 5, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55765767 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55765768 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55765769 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5576576 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 6, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_55765765 p_55765766 p_55765767 p_55765768 p_55765769

private theorem p_5576577 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576578 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576579 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557657 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 6, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5576575 (enumTryVal_of_cont aux_5576576) p_5576577 p_5576578 p_5576579

theorem ok_557657 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_557657)

private theorem p_557885 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557886 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557887 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557888 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557889 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55788 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_557885 p_557886 p_557887 p_557888 p_557889

theorem ok_55788 :
    enumTryVal 8 20 3 [5, 5, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55788)

private theorem p_5656685 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656686 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656687 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656688 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5656689 :
    enumTryVal 8 20 1 [5, 6, 5, 6, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565668 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_5656685 p_5656686 p_5656687 p_5656688 p_5656689

theorem ok_565668 :
    enumTryVal 8 20 2 [5, 6, 5, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_565668)

private theorem p_566655 :
    enumTryVal 8 20 2 [5, 6, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5666565 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666566 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666567 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666568 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666569 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566656 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5666565 p_5666566 p_5666567 p_5666568 p_5666569

private theorem p_5666575 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666576 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666577 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666578 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666579 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566657 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5666575 p_5666576 p_5666577 p_5666578 p_5666579

private theorem p_5666585 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666586 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666587 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666588 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666589 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566658 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_5666585 p_5666586 p_5666587 p_5666588 p_5666589

private theorem p_566659 :
    enumTryVal 8 20 2 [5, 6, 6, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56665 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_566655 (enumTryVal_of_cont aux_566656) (enumTryVal_of_cont aux_566657) (enumTryVal_of_cont aux_566658) p_566659

theorem ok_56665 :
    enumTryVal 8 20 3 [5, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56665)

private theorem p_5666795 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666796 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666797 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666798 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666799 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566679 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_5666795 p_5666796 p_5666797 p_5666798 p_5666799

theorem ok_566679 :
    enumTryVal 8 20 2 [5, 6, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566679)

theorem ok_5675769 :
    enumTryVal 8 20 1 [5, 6, 7, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_567865 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567866 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567867 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567868 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567869 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56786 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_567865 p_567866 p_567867 p_567868 p_567869

theorem ok_56786 :
    enumTryVal 8 20 3 [5, 6, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56786)

private theorem p_567885 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567886 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567887 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567888 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567889 :
    enumTryVal 8 20 2 [5, 6, 7, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56788 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_567885 p_567886 p_567887 p_567888 p_567889

theorem ok_56788 :
    enumTryVal 8 20 3 [5, 6, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56788)

private theorem p_567955 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567956 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567957 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567958 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567959 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56795 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_567955 p_567956 p_567957 p_567958 p_567959

theorem ok_56795 :
    enumTryVal 8 20 3 [5, 6, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56795)

private theorem p_569985 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569986 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569987 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569988 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569989 :
    enumTryVal 8 20 2 [5, 6, 9, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56998 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_569985 p_569986 p_569987 p_569988 p_569989

theorem ok_56998 :
    enumTryVal 8 20 3 [5, 6, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56998)

theorem ok_6666667 :
    enumTryVal 8 20 1 [6, 6, 6, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

end H9D08
