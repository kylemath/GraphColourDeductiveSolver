import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem p_5556785 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556786 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556787 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556788 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5556789 :
    enumTryVal 8 20 1 [5, 5, 5, 6, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_555678 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 5, 6, 7, 8] 0 = true :=
  enumDegDPAux_of_vals p_5556785 p_5556786 p_5556787 p_5556788 p_5556789

theorem ok_555678 :
    enumTryVal 8 20 2 [5, 5, 5, 6, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_555678)

theorem ok_557568 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_55757755 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757756 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757757 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757758 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_55757759 :
    enumTryVal 8 20 0 [5, 5, 7, 5, 7, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5575775 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 5, 7, 5, 7, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_55757755 p_55757756 p_55757757 p_55757758 p_55757759

private theorem p_5575776 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 7, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575777 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 7, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575778 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 7, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5575779 :
    enumTryVal 8 20 1 [5, 5, 7, 5, 7, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_557577 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 7, 5, 7, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5575775) p_5575776 p_5575777 p_5575778 p_5575779

theorem ok_557577 :
    enumTryVal 8 20 2 [5, 5, 7, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_557577)

private theorem p_557895 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557896 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557897 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557898 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_557899 :
    enumTryVal 8 20 2 [5, 5, 7, 8, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55789 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 8, 9] 0 = true :=
  enumDegDPAux_of_vals p_557895 p_557896 p_557897 p_557898 p_557899

theorem ok_55789 :
    enumTryVal 8 20 3 [5, 5, 7, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true :=
  (enumTryVal_of_cont aux_55789)

private theorem p_55855 :
    enumTryVal 8 20 3 [5, 5, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_5585655 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5585656 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5585657 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 6, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5585658 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5585659 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_558565 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 8, 5, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5585655 p_5585656 p_5585657 p_5585658 p_5585659

private theorem p_5585665 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 6, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5585666 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 6, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5585667 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 6, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5585668 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 6, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5585669 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_558566 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 8, 5, 6, 6] 0 = true :=
  enumDegDPAux_of_vals p_5585665 p_5585666 p_5585667 p_5585668 p_5585669

private theorem p_558567 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558568 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558569 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55856 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 8, 5, 6] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_558565) (enumTryVal_of_cont aux_558566) p_558567 p_558568 p_558569

private theorem p_5585755 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 7, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5585756 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 7, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5585757 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 7, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5585758 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 7, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5585759 :
    enumTryVal 8 20 1 [5, 5, 8, 5, 7, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_558575 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 8, 5, 7, 5] 0 = true :=
  enumDegDPAux_of_vals p_5585755 p_5585756 p_5585757 p_5585758 p_5585759

private theorem p_558576 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558577 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558578 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558579 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55857 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 8, 5, 7] 0 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_558575) p_558576 p_558577 p_558578 p_558579

private theorem p_558585 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558586 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558587 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558588 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558589 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55858 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 8, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_558585 p_558586 p_558587 p_558588 p_558589

private theorem p_558595 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558596 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558597 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558598 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_558599 :
    enumTryVal 8 20 2 [5, 5, 8, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem aux_55859 :
    enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 8, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_558595 p_558596 p_558597 p_558598 p_558599

private theorem aux_5585 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_55855 (enumTryVal_of_cont aux_55856) (enumTryVal_of_cont aux_55857) (enumTryVal_of_cont aux_55858) (enumTryVal_of_cont aux_55859)

theorem ok_5585 :
    enumTryVal 8 20 4 [5, 5, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5585)

private theorem p_5657655 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 6, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657656 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 6, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_56576575 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 5, 7] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56576576 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56576577 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 5, 7] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56576578 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56576579 :
    enumTryVal 8 20 0 [5, 6, 5, 7, 6, 5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5657657 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 5, 7, 6, 5, 7] 0 = true :=
  enumDegDPAux_of_vals p_56576575 p_56576576 p_56576577 p_56576578 p_56576579

private theorem p_5657658 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 6, 5] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5657659 :
    enumTryVal 8 20 1 [5, 6, 5, 7, 6, 5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_565765 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 5, 7, 6, 5] 0 = true :=
  enumDegDPAux_of_vals p_5657655 p_5657656 (enumTryVal_of_cont aux_5657657) p_5657658 p_5657659

theorem ok_565765 :
    enumTryVal 8 20 2 [5, 6, 5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_565765)

private theorem p_5665695 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665696 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665697 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665698 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5665699 :
    enumTryVal 8 20 1 [5, 6, 6, 5, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566569 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 5, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_5665695 p_5665696 p_5665697 p_5665698 p_5665699

theorem ok_566569 :
    enumTryVal 8 20 2 [5, 6, 6, 5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566569)

private theorem p_5666695 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666696 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666697 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666698 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem p_5666699 :
    enumTryVal 8 20 1 [5, 6, 6, 6, 6, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true := by
  decide +kernel

private theorem aux_566669 :
    enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 6, 9] 0 = true :=
  enumDegDPAux_of_vals p_5666695 p_5666696 p_5666697 p_5666698 p_5666699

theorem ok_566669 :
    enumTryVal 8 20 2 [5, 6, 6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true :=
  (enumTryVal_of_cont aux_566669)

private theorem p_56675765 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 7, 6] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675766 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 7, 6] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675767 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 7, 6] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675768 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 7, 6] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem p_56675769 :
    enumTryVal 8 20 0 [5, 6, 6, 7, 5, 7, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 0) = true := by
  decide +kernel

private theorem aux_5667576 :
    enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 7, 5, 7, 6] 0 = true :=
  enumDegDPAux_of_vals p_56675765 p_56675766 p_56675767 p_56675768 p_56675769

theorem ok_5667576 :
    enumTryVal 8 20 1 [5, 6, 6, 7, 5, 7] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 1) = true :=
  (enumTryVal_of_cont aux_5667576)

theorem ok_567578 :
    enumTryVal 8 20 2 [5, 6, 7, 5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by
  decide +kernel

private theorem p_5855 :
    enumTryVal 8 20 4 [5, 8, 5] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_5856 :
    enumTryVal 8 20 4 [5, 8, 5] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_5857 :
    enumTryVal 8 20 4 [5, 8, 5] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

private theorem p_58585 :
    enumTryVal 8 20 3 [5, 8, 5, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58586 :
    enumTryVal 8 20 3 [5, 8, 5, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58587 :
    enumTryVal 8 20 3 [5, 8, 5, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58588 :
    enumTryVal 8 20 3 [5, 8, 5, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58589 :
    enumTryVal 8 20 3 [5, 8, 5, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5858 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 5, 8] 0 = true :=
  enumDegDPAux_of_vals p_58585 p_58586 p_58587 p_58588 p_58589

private theorem p_58595 :
    enumTryVal 8 20 3 [5, 8, 5, 9] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58596 :
    enumTryVal 8 20 3 [5, 8, 5, 9] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58597 :
    enumTryVal 8 20 3 [5, 8, 5, 9] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58598 :
    enumTryVal 8 20 3 [5, 8, 5, 9] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58599 :
    enumTryVal 8 20 3 [5, 8, 5, 9] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5859 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 5, 9] 0 = true :=
  enumDegDPAux_of_vals p_58595 p_58596 p_58597 p_58598 p_58599

private theorem aux_585 :
    enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 8, 5] 0 = true :=
  enumDegDPAux_of_vals p_5855 p_5856 p_5857 (enumTryVal_of_cont aux_5858) (enumTryVal_of_cont aux_5859)

theorem ok_585 :
    enumTryVal 8 20 5 [5, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true :=
  (enumTryVal_of_cont aux_585)

private theorem p_58885 :
    enumTryVal 8 20 3 [5, 8, 8, 8] 0 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58886 :
    enumTryVal 8 20 3 [5, 8, 8, 8] 0 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58887 :
    enumTryVal 8 20 3 [5, 8, 8, 8] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58888 :
    enumTryVal 8 20 3 [5, 8, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem p_58889 :
    enumTryVal 8 20 3 [5, 8, 8, 8] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by
  decide +kernel

private theorem aux_5888 :
    enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 8, 8, 8] 0 = true :=
  enumDegDPAux_of_vals p_58885 p_58886 p_58887 p_58888 p_58889

theorem ok_5888 :
    enumTryVal 8 20 4 [5, 8, 8] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true :=
  (enumTryVal_of_cont aux_5888)

theorem ok_6669 :
    enumTryVal 8 20 4 [6, 6, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by
  decide +kernel

theorem ok_8 :
    enumTryVal 8 20 7 [] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 7) = true := by
  decide +kernel

end H9D08
