import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_5555569 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 5, 6] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5555855 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 8, 5] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5555856 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 8, 5] 20 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5555857 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 8, 5] 20 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5555858 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 8, 5] 20 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5555859 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 8, 5] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_555585 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 5, 5, 8, 5] 20 = true :=
  enumDegDPAux_of_vals p_5555855 p_5555856 p_5555857 p_5555858 p_5555859

private theorem p_555586 :
    enumTryVal 9 30 3 [5, 5, 5, 5, 8] 16 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555587 :
    enumTryVal 9 30 3 [5, 5, 5, 5, 8] 16 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555588 :
    enumTryVal 9 30 3 [5, 5, 5, 5, 8] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_555589 :
    enumTryVal 9 30 3 [5, 5, 5, 5, 8] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem aux_55558 :
    enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 5, 8] 16 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_555585) p_555586 p_555587 p_555588 p_555589

theorem ok_55558 :
    enumTryVal 9 30 4 [5, 5, 5, 5] 12 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  (enumTryVal_of_cont aux_55558)

theorem ok_55566669 :
    enumTryVal 9 30 1 [5, 5, 5, 6, 6, 6, 6] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

theorem ok_5556757 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 7, 5] 19 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_555768 :
    enumTryVal 9 30 3 [5, 5, 5, 7, 6] 15 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_55655675 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 6, 7] 24 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55655676 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 6, 7] 24 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55655677 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 6, 7] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55655678 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 6, 7] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55655679 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 5, 6, 7] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565567 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 5, 6, 7] 24 = true :=
  enumDegDPAux_of_vals p_55655675 p_55655676 p_55655677 p_55655678 p_55655679

theorem ok_5565567 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 5, 6] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5565567)

private theorem p_55657665 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 6, 6] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_556576665 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 7, 6, 6, 6] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556576666 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 7, 6, 6, 6] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556576667 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 7, 6, 6, 6] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556576668 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 7, 6, 6, 6] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556576669 :
    enumTryVal 9 30 0 [5, 5, 6, 5, 7, 6, 6, 6] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55657666 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 5, 7, 6, 6, 6] 25 = true :=
  enumDegDPAux_of_vals p_556576665 p_556576666 p_556576667 p_556576668 p_556576669

private theorem p_55657667 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 6, 6] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657668 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 6, 6] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657669 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 6, 6] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565766 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 7, 6, 6] 21 = true :=
  enumDegDPAux_of_vals p_55657665 (enumTryVal_of_cont aux_55657666) p_55657667 p_55657668 p_55657669

theorem ok_5565766 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 6] 19 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5565766)

private theorem p_556657655 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 6, 5] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556657656 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 6, 5] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556657657 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 6, 5] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556657658 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 6, 5] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556657659 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 6, 5] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55665765 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 5, 7, 6, 5] 26 = true :=
  enumDegDPAux_of_vals p_556657655 p_556657656 p_556657657 p_556657658 p_556657659

private theorem p_556657665 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 6, 6] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556657666 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 6, 6] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556657667 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 6, 6] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556657668 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 6, 6] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_556657669 :
    enumTryVal 9 30 0 [5, 5, 6, 6, 5, 7, 6, 6] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55665766 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 6, 6, 5, 7, 6, 6] 25 = true :=
  enumDegDPAux_of_vals p_556657665 p_556657666 p_556657667 p_556657668 p_556657669

private theorem p_55665767 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 7, 6] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665768 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 7, 6] 23 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55665769 :
    enumTryVal 9 30 1 [5, 5, 6, 6, 5, 7, 6] 23 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5566576 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 6, 5, 7, 6] 23 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55665765) (enumTryVal_of_cont aux_55665766) p_55665767 p_55665768 p_55665769

theorem ok_5566576 :
    enumTryVal 9 30 2 [5, 5, 6, 6, 5, 7] 18 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5566576)

theorem ok_55677 :
    enumTryVal 9 30 4 [5, 5, 6, 7] 8 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

private theorem p_557555 :
    enumTryVal 9 30 3 [5, 5, 7, 5, 5] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_557556 :
    enumTryVal 9 30 3 [5, 5, 7, 5, 5] 14 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_557557555 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 5, 7, 5, 5] 28 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557557556 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 5, 7, 5, 5] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557557557 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 5, 7, 5, 5] 28 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557557558 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 5, 7, 5, 5] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557557559 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 5, 7, 5, 5] 28 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55755755 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 7, 5, 5, 7, 5, 5] 28 = true :=
  enumDegDPAux_of_vals p_557557555 p_557557556 p_557557557 p_557557558 p_557557559

private theorem p_557557565 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 5, 7, 5, 6] 27 5 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557557566 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 5, 7, 5, 6] 27 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557557567 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 5, 7, 5, 6] 27 7 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557557568 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 5, 7, 5, 6] 27 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem p_557557569 :
    enumTryVal 9 30 0 [5, 5, 7, 5, 5, 7, 5, 6] 27 9 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

private theorem aux_55755756 :
    enumDegDPAux 9 outR inBClq embReqs 30 1 [5, 5, 7, 5, 5, 7, 5, 6] 27 = true :=
  enumDegDPAux_of_vals p_557557565 p_557557566 p_557557567 p_557557568 p_557557569

private theorem p_55755757 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 5, 7, 5] 24 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55755758 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 5, 7, 5] 24 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55755759 :
    enumTryVal 9 30 1 [5, 5, 7, 5, 5, 7, 5] 24 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5575575 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 7, 5, 5, 7, 5] 24 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_55755755) (enumTryVal_of_cont aux_55755756) p_55755757 p_55755758 p_55755759

private theorem p_5575576 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 5, 7] 18 6 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575577 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 5, 7] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575578 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 5, 7] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5575579 :
    enumTryVal 9 30 2 [5, 5, 7, 5, 5, 7] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_557557 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 7, 5, 5, 7] 18 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5575575) p_5575576 p_5575577 p_5575578 p_5575579

private theorem p_557558 :
    enumTryVal 9 30 3 [5, 5, 7, 5, 5] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_557559 :
    enumTryVal 9 30 3 [5, 5, 7, 5, 5] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem aux_55755 :
    enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 7, 5, 5] 14 = true :=
  enumDegDPAux_of_vals p_557555 p_557556 (enumTryVal_of_cont aux_557557) p_557558 p_557559

theorem ok_55755 :
    enumTryVal 9 30 4 [5, 5, 7, 5] 10 5 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true :=
  (enumTryVal_of_cont aux_55755)

theorem ok_56577 :
    enumTryVal 9 30 4 [5, 6, 5, 7] 9 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

theorem ok_566566568 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 5, 6] 28 8 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

theorem ok_566568 :
    enumTryVal 9 30 3 [5, 6, 6, 5, 6] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

end H9D09
