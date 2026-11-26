import H9Deg06Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D06
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 6 0 4 [6] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 4) = true ∧
    enumTryVal 6 0 3 [6, 6] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

theorem ok_65 :
    enumTryVal 6 0 4 [6] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 4) = true :=
  pruned_ok.1

theorem ok_665 :
    enumTryVal 6 0 3 [6, 6] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true :=
  pruned_ok.2

private theorem p_5555 :
    enumTryVal 6 0 2 [5, 5, 5] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5556 :
    enumTryVal 6 0 2 [5, 5, 5] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5557 :
    enumTryVal 6 0 2 [5, 5, 5] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5558 :
    enumTryVal 6 0 2 [5, 5, 5] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5559 :
    enumTryVal 6 0 2 [5, 5, 5] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_555 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [5, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_5555 p_5556 p_5557 p_5558 p_5559

theorem ok_555 :
    enumTryVal 6 0 3 [5, 5] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true :=
  (enumTryVal_of_cont aux_555)

private theorem p_5575 :
    enumTryVal 6 0 2 [5, 5, 7] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5576 :
    enumTryVal 6 0 2 [5, 5, 7] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5577 :
    enumTryVal 6 0 2 [5, 5, 7] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5578 :
    enumTryVal 6 0 2 [5, 5, 7] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5579 :
    enumTryVal 6 0 2 [5, 5, 7] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_557 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [5, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5575 p_5576 p_5577 p_5578 p_5579

theorem ok_557 :
    enumTryVal 6 0 3 [5, 5] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true :=
  (enumTryVal_of_cont aux_557)

private theorem p_5585 :
    enumTryVal 6 0 2 [5, 5, 8] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5586 :
    enumTryVal 6 0 2 [5, 5, 8] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5587 :
    enumTryVal 6 0 2 [5, 5, 8] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5588 :
    enumTryVal 6 0 2 [5, 5, 8] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5589 :
    enumTryVal 6 0 2 [5, 5, 8] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_558 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [5, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_5585 p_5586 p_5587 p_5588 p_5589

theorem ok_558 :
    enumTryVal 6 0 3 [5, 5] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true :=
  (enumTryVal_of_cont aux_558)

theorem ok_559 :
    enumTryVal 6 0 3 [5, 5] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

theorem ok_5667 :
    enumTryVal 6 0 2 [5, 6, 6] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

theorem ok_5669 :
    enumTryVal 6 0 2 [5, 6, 6] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5685 :
    enumTryVal 6 0 2 [5, 6, 8] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5686 :
    enumTryVal 6 0 2 [5, 6, 8] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5687 :
    enumTryVal 6 0 2 [5, 6, 8] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5688 :
    enumTryVal 6 0 2 [5, 6, 8] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5689 :
    enumTryVal 6 0 2 [5, 6, 8] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_568 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [5, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_5685 p_5686 p_5687 p_5688 p_5689

theorem ok_568 :
    enumTryVal 6 0 3 [5, 6] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true :=
  (enumTryVal_of_cont aux_568)

private theorem p_575 :
    enumTryVal 6 0 3 [5, 7] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_5765 :
    enumTryVal 6 0 2 [5, 7, 6] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5766 :
    enumTryVal 6 0 2 [5, 7, 6] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5767 :
    enumTryVal 6 0 2 [5, 7, 6] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5768 :
    enumTryVal 6 0 2 [5, 7, 6] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5769 :
    enumTryVal 6 0 2 [5, 7, 6] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_576 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5765 p_5766 p_5767 p_5768 p_5769

private theorem p_5775 :
    enumTryVal 6 0 2 [5, 7, 7] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5776 :
    enumTryVal 6 0 2 [5, 7, 7] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5777 :
    enumTryVal 6 0 2 [5, 7, 7] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5778 :
    enumTryVal 6 0 2 [5, 7, 7] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5779 :
    enumTryVal 6 0 2 [5, 7, 7] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_577 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [5, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5775 p_5776 p_5777 p_5778 p_5779

private theorem p_5785 :
    enumTryVal 6 0 2 [5, 7, 8] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5786 :
    enumTryVal 6 0 2 [5, 7, 8] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5787 :
    enumTryVal 6 0 2 [5, 7, 8] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5788 :
    enumTryVal 6 0 2 [5, 7, 8] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5789 :
    enumTryVal 6 0 2 [5, 7, 8] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_578 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [5, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_5785 p_5786 p_5787 p_5788 p_5789

private theorem p_5795 :
    enumTryVal 6 0 2 [5, 7, 9] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5796 :
    enumTryVal 6 0 2 [5, 7, 9] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5797 :
    enumTryVal 6 0 2 [5, 7, 9] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5798 :
    enumTryVal 6 0 2 [5, 7, 9] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_5799 :
    enumTryVal 6 0 2 [5, 7, 9] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_579 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [5, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_5795 p_5796 p_5797 p_5798 p_5799

private theorem aux_57 :
    enumDegDPAux 6 outR inBClq embReqs 0 4 [5, 7] 0 = true :=
  enumDegDPAux_of_vals p_575 (enumTryVal_of_cont aux_576) (enumTryVal_of_cont aux_577) (enumTryVal_of_cont aux_578) (enumTryVal_of_cont aux_579)

theorem ok_57 :
    enumTryVal 6 0 4 [5] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 4) = true :=
  (enumTryVal_of_cont aux_57)

private theorem p_585 :
    enumTryVal 6 0 3 [5, 8] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_586 :
    enumTryVal 6 0 3 [5, 8] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_587 :
    enumTryVal 6 0 3 [5, 8] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_588 :
    enumTryVal 6 0 3 [5, 8] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_589 :
    enumTryVal 6 0 3 [5, 8] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem aux_58 :
    enumDegDPAux 6 outR inBClq embReqs 0 4 [5, 8] 0 = true :=
  enumDegDPAux_of_vals p_585 p_586 p_587 p_588 p_589

theorem ok_58 :
    enumTryVal 6 0 4 [5] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 4) = true :=
  (enumTryVal_of_cont aux_58)

private theorem p_595 :
    enumTryVal 6 0 3 [5, 9] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_596 :
    enumTryVal 6 0 3 [5, 9] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_597 :
    enumTryVal 6 0 3 [5, 9] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_598 :
    enumTryVal 6 0 3 [5, 9] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem p_599 :
    enumTryVal 6 0 3 [5, 9] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

private theorem aux_59 :
    enumDegDPAux 6 outR inBClq embReqs 0 4 [5, 9] 0 = true :=
  enumDegDPAux_of_vals p_595 p_596 p_597 p_598 p_599

theorem ok_59 :
    enumTryVal 6 0 4 [5] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 4) = true :=
  (enumTryVal_of_cont aux_59)

private theorem p_6665 :
    enumTryVal 6 0 2 [6, 6, 6] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_66665 :
    enumTryVal 6 0 1 [6, 6, 6, 6] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 1) = true := by
  decide +kernel

private theorem p_666665 :
    enumTryVal 6 0 0 [6, 6, 6, 6, 6] 0 5 (enumDegDPAux 6 outR inBClq embReqs 0 0) = true := by
  decide +kernel

private theorem p_666666 :
    enumTryVal 6 0 0 [6, 6, 6, 6, 6] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 0) = true := by
  decide +kernel

private theorem p_666667 :
    enumTryVal 6 0 0 [6, 6, 6, 6, 6] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 0) = true := by
  decide +kernel

private theorem p_666668 :
    enumTryVal 6 0 0 [6, 6, 6, 6, 6] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 0) = true := by
  decide +kernel

private theorem p_666669 :
    enumTryVal 6 0 0 [6, 6, 6, 6, 6] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 0) = true := by
  decide +kernel

private theorem aux_66666 :
    enumDegDPAux 6 outR inBClq embReqs 0 1 [6, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_666665 p_666666 p_666667 p_666668 p_666669

private theorem p_66667 :
    enumTryVal 6 0 1 [6, 6, 6, 6] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 1) = true := by
  decide +kernel

private theorem p_66668 :
    enumTryVal 6 0 1 [6, 6, 6, 6] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 1) = true := by
  decide +kernel

private theorem p_66669 :
    enumTryVal 6 0 1 [6, 6, 6, 6] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 1) = true := by
  decide +kernel

private theorem aux_6666 :
    enumDegDPAux 6 outR inBClq embReqs 0 2 [6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_66665 (enumTryVal_of_cont aux_66666) p_66667 p_66668 p_66669

private theorem p_6667 :
    enumTryVal 6 0 2 [6, 6, 6] 0 7 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_6668 :
    enumTryVal 6 0 2 [6, 6, 6] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem p_6669 :
    enumTryVal 6 0 2 [6, 6, 6] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 2) = true := by
  decide +kernel

private theorem aux_666 :
    enumDegDPAux 6 outR inBClq embReqs 0 3 [6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_6665 (enumTryVal_of_cont aux_6666) p_6667 p_6668 p_6669

theorem ok_666 :
    enumTryVal 6 0 3 [6, 6] 0 6 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true :=
  (enumTryVal_of_cont aux_666)

theorem ok_668 :
    enumTryVal 6 0 3 [6, 6] 0 8 (enumDegDPAux 6 outR inBClq embReqs 0 3) = true := by
  decide +kernel

theorem ok_69 :
    enumTryVal 6 0 4 [6] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 4) = true := by
  decide +kernel

theorem ok_9 :
    enumTryVal 6 0 5 [] 0 9 (enumDegDPAux 6 outR inBClq embReqs 0 5) = true := by
  decide +kernel

end H9D06
