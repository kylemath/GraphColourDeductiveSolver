import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem p_555675 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555676 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5556775 :
    enumTryVal 7 10 0 [5, 5, 5, 6, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5556776 :
    enumTryVal 7 10 0 [5, 5, 5, 6, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5556777 :
    enumTryVal 7 10 0 [5, 5, 5, 6, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5556778 :
    enumTryVal 7 10 0 [5, 5, 5, 6, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5556779 :
    enumTryVal 7 10 0 [5, 5, 5, 6, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_555677 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 5, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5556775 p_5556776 p_5556777 p_5556778 p_5556779

private theorem p_555678 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555679 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55567 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 5, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_555675 p_555676 (enumTryVal_of_cont aux_555677) p_555678 p_555679

theorem ok_55567 :
    enumTryVal 7 10 2 [5, 5, 5, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55567)

private theorem p_556675 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5566765 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566766 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566767 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566768 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566769 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_556676 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5566765 p_5566766 p_5566767 p_5566768 p_5566769

private theorem p_5566775 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566776 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566777 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566778 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5566779 :
    enumTryVal 7 10 0 [5, 5, 6, 6, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_556677 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 6, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5566775 p_5566776 p_5566777 p_5566778 p_5566779

private theorem p_556678 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556679 :
    enumTryVal 7 10 1 [5, 5, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55667 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_556675 (enumTryVal_of_cont aux_556676) (enumTryVal_of_cont aux_556677) p_556678 p_556679

theorem ok_55667 :
    enumTryVal 7 10 2 [5, 5, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55667)

private theorem p_557585 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557586 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557587 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557588 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557589 :
    enumTryVal 7 10 1 [5, 5, 7, 5, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55758 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_557585 p_557586 p_557587 p_557588 p_557589

theorem ok_55758 :
    enumTryVal 7 10 2 [5, 5, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55758)

private theorem p_567655 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567656 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5676575 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676576 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676577 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676578 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5676579 :
    enumTryVal 7 10 0 [5, 6, 7, 6, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567657 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 6, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5676575 p_5676576 p_5676577 p_5676578 p_5676579

private theorem p_567658 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567659 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56765 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_567655 p_567656 (enumTryVal_of_cont aux_567657) p_567658 p_567659

theorem ok_56765 :
    enumTryVal 7 10 2 [5, 6, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56765)

private theorem p_567685 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567686 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567687 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567688 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567689 :
    enumTryVal 7 10 1 [5, 6, 7, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56768 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_567685 p_567686 p_567687 p_567688 p_567689

theorem ok_56768 :
    enumTryVal 7 10 2 [5, 6, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56768)

private theorem p_567855 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567856 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567857 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567858 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567859 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56785 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_567855 p_567856 p_567857 p_567858 p_567859

private theorem p_567865 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567866 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567867 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567868 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567869 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56786 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_567865 p_567866 p_567867 p_567868 p_567869

private theorem p_567875 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567876 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567877 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567878 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567879 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56787 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_567875 p_567876 p_567877 p_567878 p_567879

private theorem p_567885 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567886 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567887 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567888 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567889 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56788 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_567885 p_567886 p_567887 p_567888 p_567889

private theorem p_567895 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567896 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567897 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567898 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567899 :
    enumTryVal 7 10 1 [5, 6, 7, 8, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56789 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_567895 p_567896 p_567897 p_567898 p_567899

private theorem aux_5678 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_56785) (enumTryVal_of_cont aux_56786) (enumTryVal_of_cont aux_56787) (enumTryVal_of_cont aux_56788) (enumTryVal_of_cont aux_56789)

theorem ok_5678 :
    enumTryVal 7 10 3 [5, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5678)

private theorem p_576755 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576756 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5767575 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767576 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767577 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767578 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5767579 :
    enumTryVal 7 10 0 [5, 7, 6, 7, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_576757 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 6, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5767575 p_5767576 p_5767577 p_5767578 p_5767579

private theorem p_576758 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576759 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57675 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_576755 p_576756 (enumTryVal_of_cont aux_576757) p_576758 p_576759

theorem ok_57675 :
    enumTryVal 7 10 2 [5, 7, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_57675)

private theorem p_57965 :
    enumTryVal 7 10 2 [5, 7, 9, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57966 :
    enumTryVal 7 10 2 [5, 7, 9, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57967 :
    enumTryVal 7 10 2 [5, 7, 9, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57968 :
    enumTryVal 7 10 2 [5, 7, 9, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57969 :
    enumTryVal 7 10 2 [5, 7, 9, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5796 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_57965 p_57966 p_57967 p_57968 p_57969

theorem ok_5796 :
    enumTryVal 7 10 3 [5, 7, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5796)

private theorem p_6765 :
    enumTryVal 7 10 3 [6, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6766 :
    enumTryVal 7 10 3 [6, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_67675 :
    enumTryVal 7 10 2 [6, 7, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67676 :
    enumTryVal 7 10 2 [6, 7, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67677 :
    enumTryVal 7 10 2 [6, 7, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67678 :
    enumTryVal 7 10 2 [6, 7, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67679 :
    enumTryVal 7 10 2 [6, 7, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6767 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_67675 p_67676 p_67677 p_67678 p_67679

private theorem p_6768 :
    enumTryVal 7 10 3 [6, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6769 :
    enumTryVal 7 10 3 [6, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_676 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_6765 p_6766 (enumTryVal_of_cont aux_6767) p_6768 p_6769

theorem ok_676 :
    enumTryVal 7 10 4 [6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  (enumTryVal_of_cont aux_676)

private theorem p_67875 :
    enumTryVal 7 10 2 [6, 7, 8, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67876 :
    enumTryVal 7 10 2 [6, 7, 8, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67877 :
    enumTryVal 7 10 2 [6, 7, 8, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67878 :
    enumTryVal 7 10 2 [6, 7, 8, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67879 :
    enumTryVal 7 10 2 [6, 7, 8, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6787 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 7, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_67875 p_67876 p_67877 p_67878 p_67879

theorem ok_6787 :
    enumTryVal 7 10 3 [6, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_6787)

theorem ok_79 :
    enumTryVal 7 10 5 [7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true := by
  decide +kernel

end H9D07
