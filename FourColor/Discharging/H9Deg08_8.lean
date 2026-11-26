import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5566555 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_55665565 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 5, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55665566 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 5, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55665567 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 5, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55665568 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 5, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55665569 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 5, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5566556 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 6, 5, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_55665565 p_55665566 p_55665567 p_55665568 p_55665569

private theorem p_5566557 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566558 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566559 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556655 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_5566555 (enumTryVal_of_cont aux_5566556) p_5566557 p_5566558 p_5566559

theorem ok_556655 :
    enumTryVal 8 20 2 [5, 5, 6, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556655)

private theorem p_5566585 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566586 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566587 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566588 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566589 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556658 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_5566585 p_5566586 p_5566587 p_5566588 p_5566589

theorem ok_556658 :
    enumTryVal 8 20 2 [5, 5, 6, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556658)

private theorem p_55667565 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667566 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667567 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667568 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55667569 :
    enumTryVal 8 20 0 [5, 5, 6, 6, 7, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5566756 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 6, 6, 7, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_55667565 p_55667566 p_55667567 p_55667568 p_55667569

theorem ok_5566756 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5566756)

private theorem p_5576675 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_55766765 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55766766 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55766767 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55766768 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55766769 :
    enumTryVal 8 20 0 [5, 5, 7, 6, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5576676 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 6, 6, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_55766765 p_55766766 p_55766767 p_55766768 p_55766769

private theorem p_5576677 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576678 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5576679 :
    enumTryVal 8 20 1 [5, 5, 7, 6, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557667 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 6, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_5576675 (enumTryVal_of_cont aux_5576676) p_5576677 p_5576678 p_5576679

theorem ok_557667 :
    enumTryVal 8 20 2 [5, 5, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_557667)

private theorem p_5577555 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577556 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577557 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577558 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577559 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557755 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 7, 5, 5] 0 = true :=
  enumDegDPAux_of_vals p_5577555 p_5577556 p_5577557 p_5577558 p_5577559

private theorem p_5577565 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577566 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577567 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577568 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577569 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557756 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 7, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5577565 p_5577566 p_5577567 p_5577568 p_5577569

private theorem p_5577575 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577576 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577577 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577578 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5577579 :
    enumTryVal 8 20 1 [5, 5, 7, 7, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557757 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 7, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_5577575 p_5577576 p_5577577 p_5577578 p_5577579

private theorem p_557758 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557759 :
    enumTryVal 8 20 2 [5, 5, 7, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55775 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_557755) (enumTryVal_of_cont aux_557756) (enumTryVal_of_cont aux_557757) p_557758 p_557759

theorem ok_55775 :
    enumTryVal 8 20 3 [5, 5, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55775)

private theorem p_56667675 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667676 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667677 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667678 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56667679 :
    enumTryVal 8 20 0 [5, 6, 6, 6, 7, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5666767 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 6, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_56667675 p_56667676 p_56667677 p_56667678 p_56667679

theorem ok_5666767 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5666767)

theorem ok_5666769 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

theorem ok_567669 :
    enumTryVal 8 20 2 [5, 6, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568775 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568776 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568777 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568778 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568779 :
    enumTryVal 8 20 2 [5, 6, 8, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56877 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 7, 7] 0 = true :=
  enumDegDPAux_of_vals p_568775 p_568776 p_568777 p_568778 p_568779

theorem ok_56877 :
    enumTryVal 8 20 3 [5, 6, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56877)

private theorem p_568865 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568866 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568867 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568868 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568869 :
    enumTryVal 8 20 2 [5, 6, 8, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56886 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_568865 p_568866 p_568867 p_568868 p_568869

theorem ok_56886 :
    enumTryVal 8 20 3 [5, 6, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56886)

private theorem p_5757665 :
    enumTryVal 8 20 1 [5, 7, 5, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_57576665 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57576666 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57576667 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57576668 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_57576669 :
    enumTryVal 8 20 0 [5, 7, 5, 7, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5757666 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 7, 5, 7, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_57576665 p_57576666 p_57576667 p_57576668 p_57576669

private theorem p_5757667 :
    enumTryVal 8 20 1 [5, 7, 5, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5757668 :
    enumTryVal 8 20 1 [5, 7, 5, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5757669 :
    enumTryVal 8 20 1 [5, 7, 5, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_575766 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 7, 5, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5757665 (enumTryVal_of_cont aux_5757666) p_5757667 p_5757668 p_5757669

theorem ok_575766 :
    enumTryVal 8 20 2 [5, 7, 5, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_575766)

private theorem p_57685 :
    enumTryVal 8 20 3 [5, 7, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_576865 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576866 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576867 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576868 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576869 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57686 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 8, 6] 0 = true :=
  enumDegDPAux_of_vals p_576865 p_576866 p_576867 p_576868 p_576869

private theorem p_576875 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576876 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576877 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576878 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576879 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57687 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 8, 7] 0 = true :=
  enumDegDPAux_of_vals p_576875 p_576876 p_576877 p_576878 p_576879

private theorem p_576885 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576886 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576887 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576888 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576889 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57688 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_576885 p_576886 p_576887 p_576888 p_576889

private theorem p_576895 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576896 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576897 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576898 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_576899 :
    enumTryVal 8 20 2 [5, 7, 6, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57689 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_576895 p_576896 p_576897 p_576898 p_576899

private theorem aux_5768 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_57685 (enumTryVal_of_cont aux_57686) (enumTryVal_of_cont aux_57687) (enumTryVal_of_cont aux_57688) (enumTryVal_of_cont aux_57689)

theorem ok_5768 :
    enumTryVal 8 20 4 [5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5768)

private theorem p_58685 :
    enumTryVal 8 20 3 [5, 8, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58686 :
    enumTryVal 8 20 3 [5, 8, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58687 :
    enumTryVal 8 20 3 [5, 8, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58688 :
    enumTryVal 8 20 3 [5, 8, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58689 :
    enumTryVal 8 20 3 [5, 8, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5868 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_58685 p_58686 p_58687 p_58688 p_58689

theorem ok_5868 :
    enumTryVal 8 20 4 [5, 8, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5868)

private theorem p_66895 :
    enumTryVal 8 20 3 [6, 6, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66896 :
    enumTryVal 8 20 3 [6, 6, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66897 :
    enumTryVal 8 20 3 [6, 6, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66898 :
    enumTryVal 8 20 3 [6, 6, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_66899 :
    enumTryVal 8 20 3 [6, 6, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_6689 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 6, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_66895 p_66896 p_66897 p_66898 p_66899

theorem ok_6689 :
    enumTryVal 8 20 4 [6, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_6689)

end H9D08
