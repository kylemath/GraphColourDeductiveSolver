import H9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D07
open DampedB2Core H9CircularDP

private theorem p_555665 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555666 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5556675 :
    enumTryVal 7 10 0 [5, 5, 5, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5556676 :
    enumTryVal 7 10 0 [5, 5, 5, 6, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5556677 :
    enumTryVal 7 10 0 [5, 5, 5, 6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5556678 :
    enumTryVal 7 10 0 [5, 5, 5, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5556679 :
    enumTryVal 7 10 0 [5, 5, 5, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_555667 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 5, 5, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5556675 p_5556676 p_5556677 p_5556678 p_5556679

private theorem p_555668 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555669 :
    enumTryVal 7 10 1 [5, 5, 5, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55566 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 5, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_555665 p_555666 (enumTryVal_of_cont aux_555667) p_555668 p_555669

theorem ok_55566 :
    enumTryVal 7 10 2 [5, 5, 5, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55566)

private theorem p_555795 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555796 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555797 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555798 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_555799 :
    enumTryVal 7 10 1 [5, 5, 5, 7, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55579 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 5, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_555795 p_555796 p_555797 p_555798 p_555799

theorem ok_55579 :
    enumTryVal 7 10 2 [5, 5, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55579)

private theorem p_556795 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556796 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556797 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556798 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_556799 :
    enumTryVal 7 10 1 [5, 5, 6, 7, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_55679 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 5, 6, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_556795 p_556796 p_556797 p_556798 p_556799

theorem ok_55679 :
    enumTryVal 7 10 2 [5, 5, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_55679)

private theorem p_55895 :
    enumTryVal 7 10 2 [5, 5, 8, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55896 :
    enumTryVal 7 10 2 [5, 5, 8, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55897 :
    enumTryVal 7 10 2 [5, 5, 8, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55898 :
    enumTryVal 7 10 2 [5, 5, 8, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_55899 :
    enumTryVal 7 10 2 [5, 5, 8, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5589 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_55895 p_55896 p_55897 p_55898 p_55899

theorem ok_5589 :
    enumTryVal 7 10 3 [5, 5, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5589)

private theorem p_565855 :
    enumTryVal 7 10 1 [5, 6, 5, 8, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565856 :
    enumTryVal 7 10 1 [5, 6, 5, 8, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565857 :
    enumTryVal 7 10 1 [5, 6, 5, 8, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565858 :
    enumTryVal 7 10 1 [5, 6, 5, 8, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_565859 :
    enumTryVal 7 10 1 [5, 6, 5, 8, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56585 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_565855 p_565856 p_565857 p_565858 p_565859

private theorem p_56586 :
    enumTryVal 7 10 2 [5, 6, 5, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56587 :
    enumTryVal 7 10 2 [5, 6, 5, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56588 :
    enumTryVal 7 10 2 [5, 6, 5, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_56589 :
    enumTryVal 7 10 2 [5, 6, 5, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5658 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_56585) p_56586 p_56587 p_56588 p_56589

theorem ok_5658 :
    enumTryVal 7 10 3 [5, 6, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5658)

private theorem p_566665 :
    enumTryVal 7 10 1 [5, 6, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_5666665 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 6, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666666 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666667 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 6, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666668 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666669 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566666 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5666665 p_5666666 p_5666667 p_5666668 p_5666669

private theorem p_5666675 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 6, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666676 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 6, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666677 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 6, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666678 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 6, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5666679 :
    enumTryVal 7 10 0 [5, 6, 6, 6, 6, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_566667 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 6, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5666675 p_5666676 p_5666677 p_5666678 p_5666679

private theorem p_566668 :
    enumTryVal 7 10 1 [5, 6, 6, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_566669 :
    enumTryVal 7 10 1 [5, 6, 6, 6, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56666 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_566665 (enumTryVal_of_cont aux_566666) (enumTryVal_of_cont aux_566667) p_566668 p_566669

theorem ok_56666 :
    enumTryVal 7 10 2 [5, 6, 6, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56666)

private theorem p_5675755 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 5] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675756 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 5] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675757 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675758 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 5] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675759 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 5] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567575 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5675755 p_5675756 p_5675757 p_5675758 p_5675759

private theorem p_5675765 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675766 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675767 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675768 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675769 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567576 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5675765 p_5675766 p_5675767 p_5675768 p_5675769

private theorem p_5675775 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675776 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675777 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675778 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem p_5675779 :
    enumTryVal 7 10 0 [5, 6, 7, 5, 7, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 0) = true := by
  decide +kernel

private theorem aux_567577 :
    enumDegDPAux 7 outR inBClq embReqs 10 1 [5, 6, 7, 5, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_5675775 p_5675776 p_5675777 p_5675778 p_5675779

private theorem p_567578 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_567579 :
    enumTryVal 7 10 1 [5, 6, 7, 5, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_56757 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 6, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_567575) (enumTryVal_of_cont aux_567576) (enumTryVal_of_cont aux_567577) p_567578 p_567579

theorem ok_56757 :
    enumTryVal 7 10 2 [5, 6, 7, 5] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_56757)

private theorem p_576685 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576686 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576687 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576688 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem p_576689 :
    enumTryVal 7 10 1 [5, 7, 6, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 1) = true := by
  decide +kernel

private theorem aux_57668 :
    enumDegDPAux 7 outR inBClq embReqs 10 2 [5, 7, 6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_576685 p_576686 p_576687 p_576688 p_576689

theorem ok_57668 :
    enumTryVal 7 10 2 [5, 7, 6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true :=
  (enumTryVal_of_cont aux_57668)

private theorem p_57895 :
    enumTryVal 7 10 2 [5, 7, 8, 9] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57896 :
    enumTryVal 7 10 2 [5, 7, 8, 9] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57897 :
    enumTryVal 7 10 2 [5, 7, 8, 9] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57898 :
    enumTryVal 7 10 2 [5, 7, 8, 9] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_57899 :
    enumTryVal 7 10 2 [5, 7, 8, 9] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5789 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_57895 p_57896 p_57897 p_57898 p_57899

theorem ok_5789 :
    enumTryVal 7 10 3 [5, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5789)

private theorem p_58785 :
    enumTryVal 7 10 2 [5, 8, 7, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58786 :
    enumTryVal 7 10 2 [5, 8, 7, 8] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58787 :
    enumTryVal 7 10 2 [5, 8, 7, 8] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58788 :
    enumTryVal 7 10 2 [5, 8, 7, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_58789 :
    enumTryVal 7 10 2 [5, 8, 7, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_5878 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 8, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_58785 p_58786 p_58787 p_58788 p_58789

theorem ok_5878 :
    enumTryVal 7 10 3 [5, 8, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true :=
  (enumTryVal_of_cont aux_5878)

private theorem p_6685 :
    enumTryVal 7 10 3 [6, 6, 8] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_66865 :
    enumTryVal 7 10 2 [6, 6, 8, 6] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66866 :
    enumTryVal 7 10 2 [6, 6, 8, 6] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66867 :
    enumTryVal 7 10 2 [6, 6, 8, 6] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66868 :
    enumTryVal 7 10 2 [6, 6, 8, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66869 :
    enumTryVal 7 10 2 [6, 6, 8, 6] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6686 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_66865 p_66866 p_66867 p_66868 p_66869

private theorem p_66875 :
    enumTryVal 7 10 2 [6, 6, 8, 7] 0 5 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66876 :
    enumTryVal 7 10 2 [6, 6, 8, 7] 0 6 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66877 :
    enumTryVal 7 10 2 [6, 6, 8, 7] 0 7 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66878 :
    enumTryVal 7 10 2 [6, 6, 8, 7] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem p_66879 :
    enumTryVal 7 10 2 [6, 6, 8, 7] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 2) = true := by
  decide +kernel

private theorem aux_6687 :
    enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_66875 p_66876 p_66877 p_66878 p_66879

private theorem p_6688 :
    enumTryVal 7 10 3 [6, 6, 8] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem p_6689 :
    enumTryVal 7 10 3 [6, 6, 8] 0 9 (enumDegDPAux 7 outR inBClq embReqs 10 3) = true := by
  decide +kernel

private theorem aux_668 :
    enumDegDPAux 7 outR inBClq embReqs 10 4 [6, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_6685 (enumTryVal_of_cont aux_6686) (enumTryVal_of_cont aux_6687) p_6688 p_6689

theorem ok_668 :
    enumTryVal 7 10 4 [6, 6] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 4) = true :=
  (enumTryVal_of_cont aux_668)

theorem ok_8 :
    enumTryVal 7 10 6 [] 0 8 (enumDegDPAux 7 outR inBClq embReqs 10 6) = true := by
  decide +kernel

end H9D07
