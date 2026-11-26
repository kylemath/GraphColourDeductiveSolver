import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

private theorem p_55555755 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 7, 5] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55555756 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 7, 5] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55555757 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 7, 5] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55555758 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 7, 5] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55555759 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 7, 5] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5555575 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 5, 5, 7, 5] 28 = true :=
  enumDegDPAux_of_vals p_55555755 p_55555756 p_55555757 p_55555758 p_55555759

private theorem p_55555765 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 7, 6] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_555557665 :
    enumTryVal 9 30 0 [5, 5, 5, 5, 5, 7, 6, 6] 29 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555557666 :
    enumTryVal 9 30 0 [5, 5, 5, 5, 5, 7, 6, 6] 29 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555557667 :
    enumTryVal 9 30 0 [5, 5, 5, 5, 5, 7, 6, 6] 29 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555557668 :
    enumTryVal 9 30 0 [5, 5, 5, 5, 5, 7, 6, 6] 29 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555557669 :
    enumTryVal 9 30 0 [5, 5, 5, 5, 5, 7, 6, 6] 29 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55555766 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 5, 5, 5, 7, 6, 6] 29 = true :=
  enumDegDPAux_of_vals p_555557665 p_555557666 p_555557667 p_555557668 p_555557669

private theorem p_55555767 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 7, 6] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55555768 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 7, 6] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55555769 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 7, 6] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5555576 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 5, 5, 7, 6] 27 = true :=
  enumDegDPAux_of_vals p_55555765 (enumTryVal_of_cont aux_55555766) p_55555767 p_55555768 p_55555769

private theorem p_5555577 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 5, 7] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5555578 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 5, 7] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5555579 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 5, 7] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_555557 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 5, 5, 7] 22 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5555575) (enumTryVal_of_cont aux_5555576) p_5555577 p_5555578 p_5555579

theorem ok_555557 :
    enumTryVal 9 30 3 [5, 5, 5, 5, 5] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_555557)

theorem ok_5555668 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 6] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5555678 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 6, 7] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_555666655 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 5] 29 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555666656 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 5] 29 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555666657 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 5] 29 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555666658 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 5] 29 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555666659 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 5] 29 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55566665 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 5, 6, 6, 6, 6, 5] 29 = true :=
  enumDegDPAux_of_vals p_555666655 p_555666656 p_555666657 p_555666658 p_555666659

theorem ok_55566665 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 6, 6] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_55566665)

private theorem p_555666675 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 7] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555666676 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 7] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555666677 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 7] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555666678 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 7] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_555666679 :
    enumTryVal 9 30 0 [5, 5, 5, 6, 6, 6, 6, 7] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55566667 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 5, 6, 6, 6, 6, 7] 26 = true :=
  enumDegDPAux_of_vals p_555666675 p_555666676 p_555666677 p_555666678 p_555666679

theorem ok_55566667 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 6, 6] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_55566667)

theorem ok_55566668 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 6, 6] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

theorem ok_5557568 :
    enumTryVal 9 30 2 [5, 5, 5, 7, 5, 6] 19 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_556579 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 7] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_556666565 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 6] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666566 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 6] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666567 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 6] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666568 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 6] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556666569 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 6, 6, 5, 6] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55666656 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 6, 6, 5, 6] 27 = true :=
  enumDegDPAux_of_vals p_556666565 p_556666566 p_556666567 p_556666568 p_556666569

theorem ok_55666656 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 6, 6, 5] 23 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true :=
  (enumTryVal_of_cont aux_55666656)

theorem ok_556668 :
    enumTryVal 9 30 3 [5, 5, 6, 6, 6] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_55756655 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 6, 6, 5] 23 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_557566565 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 5, 6] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557566566 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 5, 6] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557566567 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 5, 6] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557566568 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 5, 6] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557566569 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 6, 6, 5, 6] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55756656 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 7, 5, 6, 6, 5, 6] 27 = true :=
  enumDegDPAux_of_vals p_557566565 p_557566566 p_557566567 p_557566568 p_557566569

private theorem p_55756657 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 6, 6, 5] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55756658 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 6, 6, 5] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55756659 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 6, 6, 5] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5575665 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 7, 5, 6, 6, 5] 23 = true :=
  enumDegDPAux_of_vals p_55756655 (enumTryVal_of_cont aux_55756656) p_55756657 p_55756658 p_55756659

theorem ok_5575665 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 6, 6] 18 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5575665)

theorem ok_5575669 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 6, 6] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5666675 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 7] 15 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5666676 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 7] 15 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5666677 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 7] 15 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5666678 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 7] 15 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5666679 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 6, 7] 15 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_566667 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 6, 6, 6, 6, 7] 15 = true :=
  enumDegDPAux_of_vals p_5666675 p_5666676 p_5666677 p_5666678 p_5666679

theorem ok_566667 :
    enumTryVal 9 30 3 [5, 6, 6, 6, 6] 13 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_566667)

end H9D09
