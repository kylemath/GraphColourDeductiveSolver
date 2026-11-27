import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5555765 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555766 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555767 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555768 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555769 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555576 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5555765 p_5555766 p_5555767 p_5555768 p_5555769

theorem ok_555576 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555576)

private theorem p_5555855 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555856 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555857 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555858 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5555859 :
    enumTryVal 8 20 1 [5, 5, 5, 5, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555585 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_5555855 p_5555856 p_5555857 p_5555858 p_5555859

private theorem p_555586 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555587 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555588 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555589 :
    enumTryVal 8 20 2 [5, 5, 5, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55558 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555585) p_555586 p_555587 p_555588 p_555589

theorem ok_55558 :
    enumTryVal 8 20 3 [5, 5, 5, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55558)

private theorem p_5557755 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557756 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557757 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557758 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557759 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555775 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5557755 p_5557756 p_5557757 p_5557758 p_5557759

private theorem p_5557765 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557766 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557767 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557768 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5557769 :
    enumTryVal 8 20 1 [5, 5, 5, 7, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555776 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 7, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_5557765 p_5557766 p_5557767 p_5557768 p_5557769

private theorem p_555777 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555778 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_555779 :
    enumTryVal 8 20 2 [5, 5, 5, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55577 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 7, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555775) (enumTryVal_of_cont aux_555776) p_555777 p_555778 p_555779

theorem ok_55577 :
    enumTryVal 8 20 3 [5, 5, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55577)

private theorem p_5566785 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566786 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566787 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566788 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5566789 :
    enumTryVal 8 20 1 [5, 5, 6, 6, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_556678 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_5566785 p_5566786 p_5566787 p_5566788 p_5566789

theorem ok_556678 :
    enumTryVal 8 20 2 [5, 5, 6, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_556678)

private theorem p_5575855 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_55758565 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 8, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55758566 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 8, 5, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55758567 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 8, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55758568 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 8, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55758569 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 8, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5575856 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 5, 8, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_55758565 p_55758566 p_55758567 p_55758568 p_55758569

private theorem p_55758575 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 8, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55758576 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 8, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55758577 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 8, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55758578 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 8, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55758579 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 8, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5575857 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 5, 8, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_55758575 p_55758576 p_55758577 p_55758578 p_55758579

private theorem p_5575858 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 8, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575859 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 8, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557585 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_5575855 (enumTryVal_of_cont aux_5575856) (enumTryVal_of_cont aux_5575857) p_5575858 p_5575859

private theorem p_557586 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557587 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557588 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557589 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55758 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 5, 8] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_557585) p_557586 p_557587 p_557588 p_557589

theorem ok_55758 :
    enumTryVal 8 20 3 [5, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55758)

private theorem p_5667565 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_56675665 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675666 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675667 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675668 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675669 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5667566 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 7, 5, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_56675665 p_56675666 p_56675667 p_56675668 p_56675669

private theorem p_56675675 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675676 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675677 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675678 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675679 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5667567 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 7, 5, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_56675675 p_56675676 p_56675677 p_56675678 p_56675679

private theorem p_5667568 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5667569 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566756 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 7, 5, 6] 0 = true :=
  enumDegDPAux_of_vals p_5667565 (enumTryVal_of_cont aux_5667566) (enumTryVal_of_cont aux_5667567) p_5667568 p_5667569

theorem ok_566756 :
    enumTryVal 8 20 2 [5, 6, 6, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566756)

theorem ok_5667668 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_568675 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568676 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568677 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568678 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_568679 :
    enumTryVal 8 20 2 [5, 6, 8, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_56867 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 8, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_568675 p_568676 p_568677 p_568678 p_568679

theorem ok_56867 :
    enumTryVal 8 20 3 [5, 6, 8, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_56867)

theorem ok_576669 :
    enumTryVal 8 20 2 [5, 7, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_57765 :
    enumTryVal 8 20 3 [5, 7, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_577665 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5776665 :
    enumTryVal 8 20 1 [5, 7, 7, 6, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5776666 :
    enumTryVal 8 20 1 [5, 7, 7, 6, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5776667 :
    enumTryVal 8 20 1 [5, 7, 7, 6, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5776668 :
    enumTryVal 8 20 1 [5, 7, 7, 6, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5776669 :
    enumTryVal 8 20 1 [5, 7, 7, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_577666 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 7, 7, 6, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5776665 p_5776666 p_5776667 p_5776668 p_5776669

private theorem p_577667 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577668 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577669 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57766 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_577665 (enumTryVal_of_cont aux_577666) p_577667 p_577668 p_577669

private theorem p_577675 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577676 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577677 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577678 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577679 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57767 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 6, 7] 0 = true :=
  enumDegDPAux_of_vals p_577675 p_577676 p_577677 p_577678 p_577679

private theorem p_577685 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577686 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577687 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577688 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577689 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57768 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 6, 8] 0 = true :=
  enumDegDPAux_of_vals p_577685 p_577686 p_577687 p_577688 p_577689

private theorem p_577695 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577696 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577697 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577698 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577699 :
    enumTryVal 8 20 2 [5, 7, 7, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57769 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_577695 p_577696 p_577697 p_577698 p_577699

private theorem aux_5776 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_57765 (enumTryVal_of_cont aux_57766) (enumTryVal_of_cont aux_57767) (enumTryVal_of_cont aux_57768) (enumTryVal_of_cont aux_57769)

theorem ok_5776 :
    enumTryVal 8 20 4 [5, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5776)

private theorem p_57795 :
    enumTryVal 8 20 3 [5, 7, 7, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_577965 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577966 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577967 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577968 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577969 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57796 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 9, 6] 0 = true :=
  enumDegDPAux_of_vals p_577965 p_577966 p_577967 p_577968 p_577969

private theorem p_577975 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577976 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577977 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577978 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577979 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57797 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_577975 p_577976 p_577977 p_577978 p_577979

private theorem p_577985 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577986 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577987 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577988 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577989 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57798 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 9, 8] 0 = true :=
  enumDegDPAux_of_vals p_577985 p_577986 p_577987 p_577988 p_577989

private theorem p_577995 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577996 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577997 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577998 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_577999 :
    enumTryVal 8 20 2 [5, 7, 7, 9, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57799 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 7, 9, 9] 0 = true :=
  enumDegDPAux_of_vals p_577995 p_577996 p_577997 p_577998 p_577999

private theorem aux_5779 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 7, 9] 0 = true :=
  enumDegDPAux_of_vals p_57795 (enumTryVal_of_cont aux_57796) (enumTryVal_of_cont aux_57797) (enumTryVal_of_cont aux_57798) (enumTryVal_of_cont aux_57799)

theorem ok_5779 :
    enumTryVal 8 20 4 [5, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5779)

private theorem p_57855 :
    enumTryVal 8 20 3 [5, 7, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57856 :
    enumTryVal 8 20 3 [5, 7, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_57857 :
    enumTryVal 8 20 3 [5, 7, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_578585 :
    enumTryVal 8 20 2 [5, 7, 8, 5, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578586 :
    enumTryVal 8 20 2 [5, 7, 8, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578587 :
    enumTryVal 8 20 2 [5, 7, 8, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578588 :
    enumTryVal 8 20 2 [5, 7, 8, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578589 :
    enumTryVal 8 20 2 [5, 7, 8, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57858 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_578585 p_578586 p_578587 p_578588 p_578589

private theorem p_578595 :
    enumTryVal 8 20 2 [5, 7, 8, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578596 :
    enumTryVal 8 20 2 [5, 7, 8, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578597 :
    enumTryVal 8 20 2 [5, 7, 8, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578598 :
    enumTryVal 8 20 2 [5, 7, 8, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_578599 :
    enumTryVal 8 20 2 [5, 7, 8, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_57859 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 8, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_578595 p_578596 p_578597 p_578598 p_578599

private theorem aux_5785 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_57855 p_57856 p_57857 (enumTryVal_of_cont aux_57858) (enumTryVal_of_cont aux_57859)

theorem ok_5785 :
    enumTryVal 8 20 4 [5, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5785)

private theorem p_58975 :
    enumTryVal 8 20 3 [5, 8, 9, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58976 :
    enumTryVal 8 20 3 [5, 8, 9, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58977 :
    enumTryVal 8 20 3 [5, 8, 9, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58978 :
    enumTryVal 8 20 3 [5, 8, 9, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58979 :
    enumTryVal 8 20 3 [5, 8, 9, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5897 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 9, 7] 0 = true :=
  enumDegDPAux_of_vals p_58975 p_58976 p_58977 p_58978 p_58979

theorem ok_5897 :
    enumTryVal 8 20 4 [5, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5897)

theorem ok_79 :
    enumTryVal 8 20 6 [7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 6) = true := by
  decide +kernel

end H9D08
