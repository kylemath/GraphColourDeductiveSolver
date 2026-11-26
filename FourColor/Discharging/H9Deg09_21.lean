import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

private theorem p_55555675 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 6, 7] 26 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55555676 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 6, 7] 26 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55555677 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 6, 7] 26 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55555678 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 6, 7] 26 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55555679 :
    enumTryVal 9 30 1 [5, 5, 5, 5, 5, 6, 7] 26 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5555567 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 5, 5, 5, 6, 7] 26 = true :=
  enumDegDPAux_of_vals p_55555675 p_55555676 p_55555677 p_55555678 p_55555679

theorem ok_5555567 :
    enumTryVal 9 30 2 [5, 5, 5, 5, 5, 6] 23 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5555567)

theorem ok_555558 :
    enumTryVal 9 30 3 [5, 5, 5, 5, 5] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

theorem ok_5556669 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 6, 6] 20 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5556758 :
    enumTryVal 9 30 2 [5, 5, 5, 6, 7, 5] 19 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_556558 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 5] 16 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by
  decide +kernel

private theorem p_55656655 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 5] 25 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656656 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 5] 25 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656657 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 5] 25 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656658 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 5] 25 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55656659 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 6, 6, 5] 25 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565665 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 6, 6, 5] 25 = true :=
  enumDegDPAux_of_vals p_55656655 p_55656656 p_55656657 p_55656658 p_55656659

theorem ok_5565665 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 6, 6] 20 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5565665)

private theorem p_55657655 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 6, 5] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657656 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 6, 5] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657657 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 6, 5] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657658 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 6, 5] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55657659 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 7, 6, 5] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565765 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 7, 6, 5] 22 = true :=
  enumDegDPAux_of_vals p_55657655 p_55657656 p_55657657 p_55657658 p_55657659

theorem ok_5565765 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 7, 6] 19 5 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true :=
  (enumTryVal_of_cont aux_5565765)

private theorem p_55658555 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 8, 5, 5] 22 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55658556 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 8, 5, 5] 22 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55658557 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 8, 5, 5] 22 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55658558 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 8, 5, 5] 22 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55658559 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 8, 5, 5] 22 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565855 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 8, 5, 5] 22 = true :=
  enumDegDPAux_of_vals p_55658555 p_55658556 p_55658557 p_55658558 p_55658559

private theorem p_55658565 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 8, 5, 6] 21 5 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55658566 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 8, 5, 6] 21 6 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55658567 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 8, 5, 6] 21 7 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55658568 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 8, 5, 6] 21 8 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem p_55658569 :
    enumTryVal 9 30 1 [5, 5, 6, 5, 8, 5, 6] 21 9 (enumDegDPAux 9 outR inBClq embReqs 30 1) = true := by
  decide +kernel

private theorem aux_5565856 :
    enumDegDPAux 9 outR inBClq embReqs 30 2 [5, 5, 6, 5, 8, 5, 6] 21 = true :=
  enumDegDPAux_of_vals p_55658565 p_55658566 p_55658567 p_55658568 p_55658569

private theorem p_5565857 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 8, 5] 18 7 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5565858 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 8, 5] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem p_5565859 :
    enumTryVal 9 30 2 [5, 5, 6, 5, 8, 5] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

private theorem aux_556585 :
    enumDegDPAux 9 outR inBClq embReqs 30 3 [5, 5, 6, 5, 8, 5] 18 = true :=
  enumDegDPAux_of_vals (enumTryVal_of_cont aux_5565855) (enumTryVal_of_cont aux_5565856) p_5565857 p_5565858 p_5565859

theorem ok_556585 :
    enumTryVal 9 30 3 [5, 5, 6, 5, 8] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true :=
  (enumTryVal_of_cont aux_556585)

theorem ok_55758 :
    enumTryVal 9 30 4 [5, 5, 7, 5] 10 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by
  decide +kernel

theorem ok_5656669 :
    enumTryVal 9 30 2 [5, 6, 5, 6, 6, 6] 19 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_566566566 :
    enumTryVal 9 30 0 [5, 6, 6, 5, 6, 6, 5, 6] 28 6 (enumDegDPAux 9 outR inBClq embReqs 30 0) = true := by
  decide +kernel

theorem ok_5666568 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 5, 6] 18 8 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

theorem ok_5666569 :
    enumTryVal 9 30 2 [5, 6, 6, 6, 5, 6] 18 9 (enumDegDPAux 9 outR inBClq embReqs 30 2) = true := by
  decide +kernel

end H9D09
