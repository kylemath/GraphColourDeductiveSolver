import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 7 10 3 [5, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true ∧
    enumTryVal 7 10 5 [6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true ∧
    enumTryVal 7 10 4 [6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true := by
  decide +kernel

theorem ok_5755 :
    enumTryVal 7 10 3 [5, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  pruned_ok.1

theorem ok_65 :
    enumTryVal 7 10 5 [6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 5) = true :=
  pruned_ok.2.1

theorem ok_675 :
    enumTryVal 7 10 4 [6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  pruned_ok.2.2

private theorem p_555755 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555756 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555757 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555758 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555759 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55575 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_555755 p_555756 p_555757 p_555758 p_555759

theorem ok_55575 :
    enumTryVal 7 10 2 [5, 5, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55575)

private theorem p_557955 :
    enumTryVal 7 10 1 [5, 5, 7, 9, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557956 :
    enumTryVal 7 10 1 [5, 5, 7, 9, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557957 :
    enumTryVal 7 10 1 [5, 5, 7, 9, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557958 :
    enumTryVal 7 10 1 [5, 5, 7, 9, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557959 :
    enumTryVal 7 10 1 [5, 5, 7, 9, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55795 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 9, 5] 0 = true :=
  enumDegDPAux_of_vals p_557955 p_557956 p_557957 p_557958 p_557959

private theorem p_557965 :
    enumTryVal 7 10 1 [5, 5, 7, 9, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557966 :
    enumTryVal 7 10 1 [5, 5, 7, 9, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557967 :
    enumTryVal 7 10 1 [5, 5, 7, 9, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557968 :
    enumTryVal 7 10 1 [5, 5, 7, 9, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_557969 :
    enumTryVal 7 10 1 [5, 5, 7, 9, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55796 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 7, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_557965 p_557966 p_557967 p_557968 p_557969

private theorem p_55797 :
    enumTryVal 7 10 2 [5, 5, 7, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55798 :
    enumTryVal 7 10 2 [5, 5, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55799 :
    enumTryVal 7 10 2 [5, 5, 7, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5579 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 7, 9] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55795) (enumTryVal_of_cont aux_55796) p_55797 p_55798 p_55799

theorem ok_5579 :
    enumTryVal 7 10 3 [5, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5579)

private theorem p_55855 :
    enumTryVal 7 10 2 [5, 5, 8, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_558565 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558566 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558567 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558568 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558569 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55856 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 8, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_558565 p_558566 p_558567 p_558568 p_558569

private theorem p_558575 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558576 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558577 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558578 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558579 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55857 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 8, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_558575 p_558576 p_558577 p_558578 p_558579

private theorem p_558585 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558586 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558587 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558588 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558589 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55858 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 8, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_558585 p_558586 p_558587 p_558588 p_558589

private theorem p_558595 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558596 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558597 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558598 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_558599 :
    enumTryVal 7 10 1 [5, 5, 8, 5, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55859 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 8, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_558595 p_558596 p_558597 p_558598 p_558599

private theorem aux_5585 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_55855 (enumTryVal_of_cont aux_55856) (enumTryVal_of_cont aux_55857) (enumTryVal_of_cont aux_55858) (enumTryVal_of_cont aux_55859)

theorem ok_5585 :
    enumTryVal 7 10 3 [5, 5, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5585)

private theorem p_565795 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565796 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565797 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565798 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565799 :
    enumTryVal 7 10 1 [5, 6, 5, 7, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56579 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 5, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_565795 p_565796 p_565797 p_565798 p_565799

theorem ok_56579 :
    enumTryVal 7 10 2 [5, 6, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56579)

private theorem p_566795 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566796 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566797 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566798 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566799 :
    enumTryVal 7 10 1 [5, 6, 6, 7, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56679 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_566795 p_566796 p_566797 p_566798 p_566799

theorem ok_56679 :
    enumTryVal 7 10 2 [5, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56679)

private theorem p_576695 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576696 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576697 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576698 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576699 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57669 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 6, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_576695 p_576696 p_576697 p_576698 p_576699

theorem ok_57669 :
    enumTryVal 7 10 2 [5, 7, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_57669)

private theorem p_576795 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576796 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576797 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576798 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576799 :
    enumTryVal 7 10 1 [5, 7, 6, 7, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57679 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 6, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_576795 p_576796 p_576797 p_576798 p_576799

theorem ok_57679 :
    enumTryVal 7 10 2 [5, 7, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_57679)

private theorem p_57755 :
    enumTryVal 7 10 2 [5, 7, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57756 :
    enumTryVal 7 10 2 [5, 7, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_577575 :
    enumTryVal 7 10 1 [5, 7, 7, 5, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_577576 :
    enumTryVal 7 10 1 [5, 7, 7, 5, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5775775 :
    enumTryVal 7 10 0 [5, 7, 7, 5, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5775776 :
    enumTryVal 7 10 0 [5, 7, 7, 5, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5775777 :
    enumTryVal 7 10 0 [5, 7, 7, 5, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5775778 :
    enumTryVal 7 10 0 [5, 7, 7, 5, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5775779 :
    enumTryVal 7 10 0 [5, 7, 7, 5, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_577577 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 7, 5, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5775775 p_5775776 p_5775777 p_5775778 p_5775779

private theorem p_577578 :
    enumTryVal 7 10 1 [5, 7, 7, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_577579 :
    enumTryVal 7 10 1 [5, 7, 7, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57757 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_577575 p_577576 (enumTryVal_of_cont aux_577577) p_577578 p_577579

private theorem p_5775855 :
    enumTryVal 7 10 0 [5, 7, 7, 5, 8, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5775856 :
    enumTryVal 7 10 0 [5, 7, 7, 5, 8, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5775857 :
    enumTryVal 7 10 0 [5, 7, 7, 5, 8, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5775858 :
    enumTryVal 7 10 0 [5, 7, 7, 5, 8, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5775859 :
    enumTryVal 7 10 0 [5, 7, 7, 5, 8, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_577585 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 7, 7, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_5775855 p_5775856 p_5775857 p_5775858 p_5775859

private theorem p_577586 :
    enumTryVal 7 10 1 [5, 7, 7, 5, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_577587 :
    enumTryVal 7 10 1 [5, 7, 7, 5, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_577588 :
    enumTryVal 7 10 1 [5, 7, 7, 5, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_577589 :
    enumTryVal 7 10 1 [5, 7, 7, 5, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57758 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 7, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_577585) p_577586 p_577587 p_577588 p_577589

private theorem p_57759 :
    enumTryVal 7 10 2 [5, 7, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5775 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_57755 p_57756 (enumTryVal_of_cont aux_57757) (enumTryVal_of_cont aux_57758) p_57759

theorem ok_5775 :
    enumTryVal 7 10 3 [5, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5775)

private theorem p_5895 :
    enumTryVal 7 10 3 [5, 8, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5896 :
    enumTryVal 7 10 3 [5, 8, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5897 :
    enumTryVal 7 10 3 [5, 8, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5898 :
    enumTryVal 7 10 3 [5, 8, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5899 :
    enumTryVal 7 10 3 [5, 8, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_589 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_5895 p_5896 p_5897 p_5898 p_5899

theorem ok_589 :
    enumTryVal 7 10 4 [5, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  (enumTryVal_of_cont aux_589)

private theorem p_5975 :
    enumTryVal 7 10 3 [5, 9, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5976 :
    enumTryVal 7 10 3 [5, 9, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5977 :
    enumTryVal 7 10 3 [5, 9, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5978 :
    enumTryVal 7 10 3 [5, 9, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_5979 :
    enumTryVal 7 10 3 [5, 9, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_597 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_5975 p_5976 p_5977 p_5978 p_5979

theorem ok_597 :
    enumTryVal 7 10 4 [5, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  (enumTryVal_of_cont aux_597)

private theorem p_67775 :
    enumTryVal 7 10 2 [6, 7, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67776 :
    enumTryVal 7 10 2 [6, 7, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67777 :
    enumTryVal 7 10 2 [6, 7, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67778 :
    enumTryVal 7 10 2 [6, 7, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_67779 :
    enumTryVal 7 10 2 [6, 7, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6777 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 7, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_67775 p_67776 p_67777 p_67778 p_67779

theorem ok_6777 :
    enumTryVal 7 10 3 [6, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_6777)

end H9D07
