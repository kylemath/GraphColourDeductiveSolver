import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 8 20 2 [5, 6, 6, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 2 [5, 6, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 4 [5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 4 [5, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 3 [6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true ∧
    enumTryVal 8 20 4 [6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 4 [6, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 6 [7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 6) = true := by
  decide +kernel

theorem ok_566565 :
    enumTryVal 8 20 2 [5, 6, 6, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  pruned_ok.1

theorem ok_567665 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  pruned_ok.2.1

theorem ok_5765 :
    enumTryVal 8 20 4 [5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  pruned_ok.2.2.1

theorem ok_5875 :
    enumTryVal 8 20 4 [5, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  pruned_ok.2.2.2.1

theorem ok_66665 :
    enumTryVal 8 20 3 [6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  pruned_ok.2.2.2.2.1

theorem ok_6675 :
    enumTryVal 8 20 4 [6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  pruned_ok.2.2.2.2.2.1

theorem ok_6785 :
    enumTryVal 8 20 4 [6, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  pruned_ok.2.2.2.2.2.2.1

theorem ok_76 :
    enumTryVal 8 20 6 [7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 6) = true :=
  pruned_ok.2.2.2.2.2.2.2

private theorem p_5555655 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555656 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555657 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555658 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555659 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555565 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 5, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5555655 p_5555656 p_5555657 p_5555658 p_5555659

theorem ok_555565 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555565)

private theorem p_5555665 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555666 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555667 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555668 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555669 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555566 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 5, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5555665 p_5555666 p_5555667 p_5555668 p_5555669

theorem ok_555566 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555566)

private theorem p_555785 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555786 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555787 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555788 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555789 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55578 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_555785 p_555786 p_555787 p_555788 p_555789

theorem ok_55578 :
    enumTryVal 8 20 3 [5, 5, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55578)

private theorem p_5565695 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565696 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565697 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565698 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5565699 :
    enumTryVal 8 20 1 [5, 5, 6, 5, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556569 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 5, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_5565695 p_5565696 p_5565697 p_5565698 p_5565699

theorem ok_556569 :
    enumTryVal 8 20 2 [5, 5, 6, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556569)

private theorem p_5566575 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_55665765 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55665766 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 5, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55665767 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55665768 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55665769 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5566576 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 6, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_55665765 p_55665766 p_55665767 p_55665768 p_55665769

private theorem p_5566577 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566578 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566579 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556657 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5566575 (enumTryVal_of_cont aux_5566576) p_5566577 p_5566578 p_5566579

theorem ok_556657 :
    enumTryVal 8 20 2 [5, 5, 6, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556657)

private theorem p_5575755 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_55757565 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757566 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757567 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757568 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757569 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5575756 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 5, 7, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_55757565 p_55757566 p_55757567 p_55757568 p_55757569

private theorem p_55757575 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757576 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757577 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757578 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757579 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5575757 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 5, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_55757575 p_55757576 p_55757577 p_55757578 p_55757579

private theorem p_5575758 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575759 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557575 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5575755 (enumTryVal_of_cont aux_5575756) (enumTryVal_of_cont aux_5575757) p_5575758 p_5575759

theorem ok_557575 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_557575)

private theorem p_557695 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557696 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557697 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557698 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557699 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55769 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_557695 p_557696 p_557697 p_557698 p_557699

theorem ok_55769 :
    enumTryVal 8 20 3 [5, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55769)

private theorem p_56576655 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56576656 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56576657 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56576658 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56576659 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5657665 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 5, 7, 6, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_56576655 p_56576656 p_56576657 p_56576658 p_56576659

private theorem p_56576665 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56576666 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56576667 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56576668 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56576669 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5657666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 5, 7, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_56576665 p_56576666 p_56576667 p_56576668 p_56576669

private theorem p_5657667 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657668 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657669 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565766 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5657665) (enumTryVal_of_cont aux_5657666) p_5657667 p_5657668 p_5657669

theorem ok_565766 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_565766)

theorem ok_5666669 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_567975 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567976 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567977 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567978 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_567979 :
    enumTryVal 8 20 2 [5, 6, 7, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56797 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_567975 p_567976 p_567977 p_567978 p_567979

theorem ok_56797 :
    enumTryVal 8 20 3 [5, 6, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56797)

private theorem p_569855 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569856 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569857 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569858 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_569859 :
    enumTryVal 8 20 2 [5, 6, 9, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56985 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 9, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_569855 p_569856 p_569857 p_569858 p_569859

theorem ok_56985 :
    enumTryVal 8 20 3 [5, 6, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56985)

private theorem p_67985 :
    enumTryVal 8 20 3 [6, 7, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67986 :
    enumTryVal 8 20 3 [6, 7, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67987 :
    enumTryVal 8 20 3 [6, 7, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67988 :
    enumTryVal 8 20 3 [6, 7, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_67989 :
    enumTryVal 8 20 3 [6, 7, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6798 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 7, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_67985 p_67986 p_67987 p_67988 p_67989

theorem ok_6798 :
    enumTryVal 8 20 4 [6, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6798)

private theorem p_785 :
    enumTryVal 8 20 5 [7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := by
  decide +kernel

private theorem p_786 :
    enumTryVal 8 20 5 [7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := by
  decide +kernel

private theorem p_7875 :
    enumTryVal 8 20 4 [7, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7876 :
    enumTryVal 8 20 4 [7, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7877 :
    enumTryVal 8 20 4 [7, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7878 :
    enumTryVal 8 20 4 [7, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7879 :
    enumTryVal 8 20 4 [7, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem aux_787 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [7, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_7875 p_7876 p_7877 p_7878 p_7879

private theorem p_7885 :
    enumTryVal 8 20 4 [7, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7886 :
    enumTryVal 8 20 4 [7, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7887 :
    enumTryVal 8 20 4 [7, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7888 :
    enumTryVal 8 20 4 [7, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7889 :
    enumTryVal 8 20 4 [7, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem aux_788 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [7, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_7885 p_7886 p_7887 p_7888 p_7889

private theorem p_7895 :
    enumTryVal 8 20 4 [7, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7896 :
    enumTryVal 8 20 4 [7, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7897 :
    enumTryVal 8 20 4 [7, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7898 :
    enumTryVal 8 20 4 [7, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_7899 :
    enumTryVal 8 20 4 [7, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem aux_789 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [7, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_7895 p_7896 p_7897 p_7898 p_7899

private theorem aux_78 :
    enumDegDPAux 8 outR inBClq embReqs 20 6 [7, 8] 0 = true :=
  enumDegDPAux_of_vals p_785 p_786 (enumTryVal_of_cont aux_787) (enumTryVal_of_cont aux_788) (enumTryVal_of_cont aux_789)

theorem ok_78 :
    enumTryVal 8 20 6 [7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 6) = true :=
  (enumTryVal_of_cont aux_78)

end H9D08
