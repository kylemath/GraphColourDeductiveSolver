import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 8 20 2 [5, 5, 7, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true ∧
    enumTryVal 8 20 4 [5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 3 [5, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true ∧
    enumTryVal 8 20 6 [6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 6) = true ∧
    enumTryVal 8 20 2 [6, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 4 [6, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 4 [6, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

theorem ok_557655 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  pruned_ok.1

theorem ok_56666665 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true :=
  pruned_ok.2.1

theorem ok_5755 :
    enumTryVal 8 20 4 [5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  pruned_ok.2.2.1

theorem ok_57665 :
    enumTryVal 8 20 3 [5, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  pruned_ok.2.2.2.1

theorem ok_65 :
    enumTryVal 8 20 6 [6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 6) = true :=
  pruned_ok.2.2.2.2.1

theorem ok_666665 :
    enumTryVal 8 20 2 [6, 6, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  pruned_ok.2.2.2.2.2.1

theorem ok_6685 :
    enumTryVal 8 20 4 [6, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  pruned_ok.2.2.2.2.2.2.1

theorem ok_6795 :
    enumTryVal 8 20 4 [6, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  pruned_ok.2.2.2.2.2.2.2

private theorem p_5555795 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555796 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555797 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555798 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555799 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555579 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 5, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_5555795 p_5555796 p_5555797 p_5555798 p_5555799

theorem ok_555579 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555579)

private theorem p_5566685 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566686 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566687 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566688 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566689 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556668 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_5566685 p_5566686 p_5566687 p_5566688 p_5566689

theorem ok_556668 :
    enumTryVal 8 20 2 [5, 5, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556668)

theorem ok_5566758 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

theorem ok_556768 :
    enumTryVal 8 20 2 [5, 5, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5575655 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575656 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575657 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575658 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575659 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557565 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 5, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5575655 p_5575656 p_5575657 p_5575658 p_5575659

theorem ok_557565 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_557565)

private theorem p_557785 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557786 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557787 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557788 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557789 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55778 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_557785 p_557786 p_557787 p_557788 p_557789

theorem ok_55778 :
    enumTryVal 8 20 3 [5, 5, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55778)

private theorem p_5665755 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665756 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_56657575 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56657576 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56657577 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56657578 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56657579 :
    enumTryVal 8 20 0 [5, 6, 6, 5, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5665757 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 5, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_56657575 p_56657576 p_56657577 p_56657578 p_56657579

private theorem p_5665758 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665759 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566575 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5665755 p_5665756 (enumTryVal_of_cont aux_5665757) p_5665758 p_5665759

theorem ok_566575 :
    enumTryVal 8 20 2 [5, 6, 6, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566575)

private theorem p_5666755 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_56667565 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667566 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667567 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667568 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667569 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5666756 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 6, 7, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_56667565 p_56667566 p_56667567 p_56667568 p_56667569

private theorem p_56667575 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667576 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667577 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667578 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667579 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5666757 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 6, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_56667575 p_56667576 p_56667577 p_56667578 p_56667579

private theorem p_5666758 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666759 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566675 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5666755 (enumTryVal_of_cont aux_5666756) (enumTryVal_of_cont aux_5666757) p_5666758 p_5666759

theorem ok_566675 :
    enumTryVal 8 20 2 [5, 6, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566675)

private theorem p_5666775 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666776 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666777 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666778 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666779 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566677 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5666775 p_5666776 p_5666777 p_5666778 p_5666779

theorem ok_566677 :
    enumTryVal 8 20 2 [5, 6, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566677)

private theorem p_576755 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576756 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5767575 :
    enumTryVal 8 20 1 [5, 7, 6, 7, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_57675765 :
    enumTryVal 8 20 0 [5, 7, 6, 7, 5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57675766 :
    enumTryVal 8 20 0 [5, 7, 6, 7, 5, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57675767 :
    enumTryVal 8 20 0 [5, 7, 6, 7, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57675768 :
    enumTryVal 8 20 0 [5, 7, 6, 7, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57675769 :
    enumTryVal 8 20 0 [5, 7, 6, 7, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5767576 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 7, 6, 7, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_57675765 p_57675766 p_57675767 p_57675768 p_57675769

private theorem p_5767577 :
    enumTryVal 8 20 1 [5, 7, 6, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5767578 :
    enumTryVal 8 20 1 [5, 7, 6, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5767579 :
    enumTryVal 8 20 1 [5, 7, 6, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_576757 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 7, 6, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5767575 (enumTryVal_of_cont aux_5767576) p_5767577 p_5767578 p_5767579

private theorem p_576758 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576759 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57675 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_576755 p_576756 (enumTryVal_of_cont aux_576757) p_576758 p_576759

private theorem p_576765 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5767665 :
    enumTryVal 8 20 1 [5, 7, 6, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5767666 :
    enumTryVal 8 20 1 [5, 7, 6, 7, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5767667 :
    enumTryVal 8 20 1 [5, 7, 6, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5767668 :
    enumTryVal 8 20 1 [5, 7, 6, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5767669 :
    enumTryVal 8 20 1 [5, 7, 6, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_576766 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 7, 6, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5767665 p_5767666 p_5767667 p_5767668 p_5767669

private theorem p_576767 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576768 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576769 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57676 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_576765 (enumTryVal_of_cont aux_576766) p_576767 p_576768 p_576769

private theorem p_576775 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576776 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576777 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576778 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576779 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57677 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_576775 p_576776 p_576777 p_576778 p_576779

private theorem p_576785 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576786 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576787 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576788 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576789 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57678 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_576785 p_576786 p_576787 p_576788 p_576789

private theorem p_576795 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576796 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576797 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576798 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576799 :
    enumTryVal 8 20 2 [5, 7, 6, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57679 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_576795 p_576796 p_576797 p_576798 p_576799

private theorem aux_5767 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_57675) (enumTryVal_of_cont aux_57676) (enumTryVal_of_cont aux_57677) (enumTryVal_of_cont aux_57678) (enumTryVal_of_cont aux_57679)

theorem ok_5767 :
    enumTryVal 8 20 4 [5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5767)

private theorem p_57875 :
    enumTryVal 8 20 3 [5, 7, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_578765 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578766 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578767 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578768 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578769 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57876 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_578765 p_578766 p_578767 p_578768 p_578769

private theorem p_578775 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578776 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578777 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578778 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578779 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57877 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_578775 p_578776 p_578777 p_578778 p_578779

private theorem p_578785 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578786 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578787 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578788 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578789 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57878 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_578785 p_578786 p_578787 p_578788 p_578789

private theorem p_578795 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578796 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578797 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578798 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578799 :
    enumTryVal 8 20 2 [5, 7, 8, 7, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57879 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_578795 p_578796 p_578797 p_578798 p_578799

private theorem aux_5787 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_57875 (enumTryVal_of_cont aux_57876) (enumTryVal_of_cont aux_57877) (enumTryVal_of_cont aux_57878) (enumTryVal_of_cont aux_57879)

theorem ok_5787 :
    enumTryVal 8 20 4 [5, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5787)

private theorem p_58865 :
    enumTryVal 8 20 3 [5, 8, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58866 :
    enumTryVal 8 20 3 [5, 8, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58867 :
    enumTryVal 8 20 3 [5, 8, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58868 :
    enumTryVal 8 20 3 [5, 8, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58869 :
    enumTryVal 8 20 3 [5, 8, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5886 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_58865 p_58866 p_58867 p_58868 p_58869

theorem ok_5886 :
    enumTryVal 8 20 4 [5, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5886)

private theorem p_6865 :
    enumTryVal 8 20 4 [6, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6866 :
    enumTryVal 8 20 4 [6, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_6867 :
    enumTryVal 8 20 4 [6, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_68685 :
    enumTryVal 8 20 3 [6, 8, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68686 :
    enumTryVal 8 20 3 [6, 8, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68687 :
    enumTryVal 8 20 3 [6, 8, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68688 :
    enumTryVal 8 20 3 [6, 8, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_68689 :
    enumTryVal 8 20 3 [6, 8, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6868 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 8, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_68685 p_68686 p_68687 p_68688 p_68689

private theorem p_6869 :
    enumTryVal 8 20 4 [6, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem aux_686 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_6865 p_6866 p_6867 (enumTryVal_of_cont aux_6868) p_6869

theorem ok_686 :
    enumTryVal 8 20 5 [6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  (enumTryVal_of_cont aux_686)

end H9D08
