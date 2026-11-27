import H9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D08
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 8 20 2 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 2 [5, 5, 7, 5, 5] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 2 [5, 5, 7, 5, 5] 14 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 2 [5, 5, 7, 6, 5] 12 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 4 [5, 5, 8] 4 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 4 [5, 5, 8] 4 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 4 [5, 6, 5] 6 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 2 [5, 6, 5, 6, 5] 16 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 2 [5, 6, 5, 7, 5] 15 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 3 [5, 6, 6, 5] 10 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true ∧
    enumTryVal 8 20 2 [5, 6, 6, 5, 6] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 2 [5, 6, 6, 6, 5] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 2 [5, 6, 6, 7, 5] 12 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true ∧
    enumTryVal 8 20 3 [5, 6, 7, 5] 8 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true ∧
    enumTryVal 8 20 4 [5, 7, 5] 6 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 4 [5, 7, 5] 6 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 3 [5, 7, 5, 7] 8 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true ∧
    enumTryVal 8 20 3 [5, 7, 5, 7] 8 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true ∧
    enumTryVal 8 20 4 [5, 7, 5] 6 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true ∧
    enumTryVal 8 20 5 [5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true ∧
    enumTryVal 8 20 5 [5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true ∧
    enumTryVal 8 20 6 [5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 6) = true ∧
    enumTryVal 8 20 7 [] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 7) = true ∧
    enumTryVal 8 20 7 [] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 7) = true ∧
    enumTryVal 8 20 7 [] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 7) = true := by decide +kernel

theorem ok_556555 : enumTryVal 8 20 2 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := pruned_ok.1
theorem ok_557555 : enumTryVal 8 20 2 [5, 5, 7, 5, 5] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := pruned_ok.2.1
theorem ok_557556 : enumTryVal 8 20 2 [5, 5, 7, 5, 5] 14 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := pruned_ok.2.2.1
theorem ok_557655 : enumTryVal 8 20 2 [5, 5, 7, 6, 5] 12 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := pruned_ok.2.2.2.1
theorem ok_5588 : enumTryVal 8 20 4 [5, 5, 8] 4 8 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := pruned_ok.2.2.2.2.1
theorem ok_5589 : enumTryVal 8 20 4 [5, 5, 8] 4 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := pruned_ok.2.2.2.2.2.1
theorem ok_5655 : enumTryVal 8 20 4 [5, 6, 5] 6 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := pruned_ok.2.2.2.2.2.2.1
theorem ok_565655 : enumTryVal 8 20 2 [5, 6, 5, 6, 5] 16 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := pruned_ok.2.2.2.2.2.2.2.1
theorem ok_565755 : enumTryVal 8 20 2 [5, 6, 5, 7, 5] 15 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := pruned_ok.2.2.2.2.2.2.2.2.1
theorem ok_56655 : enumTryVal 8 20 3 [5, 6, 6, 5] 10 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.1
theorem ok_566565 : enumTryVal 8 20 2 [5, 6, 6, 5, 6] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.1
theorem ok_566655 : enumTryVal 8 20 2 [5, 6, 6, 6, 5] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_566755 : enumTryVal 8 20 2 [5, 6, 6, 7, 5] 12 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56755 : enumTryVal 8 20 3 [5, 6, 7, 5] 8 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5755 : enumTryVal 8 20 4 [5, 7, 5] 6 5 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5756 : enumTryVal 8 20 4 [5, 7, 5] 6 6 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_57578 : enumTryVal 8 20 3 [5, 7, 5, 7] 8 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_57579 : enumTryVal 8 20 3 [5, 7, 5, 7] 8 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5759 : enumTryVal 8 20 4 [5, 7, 5] 6 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_578 : enumTryVal 8 20 5 [5, 7] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_579 : enumTryVal 8 20 5 [5, 7] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_59 : enumTryVal 8 20 6 [5] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_7 : enumTryVal 8 20 7 [] 0 7 (enumDegDPAux 8 outR inBClq embReqs 20 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_8 : enumTryVal 8 20 7 [] 0 8 (enumDegDPAux 8 outR inBClq embReqs 20 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_9 : enumTryVal 8 20 7 [] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem ok_55685 : enumTryVal 8 20 3 [5, 5, 6, 8] 8 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556566 : enumTryVal 8 20 2 [5, 5, 6, 5, 6] 15 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55558 : enumTryVal 8 20 3 [5, 5, 5, 5] 12 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556575 : enumTryVal 8 20 2 [5, 5, 6, 5, 7] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556667 : enumTryVal 8 20 2 [5, 5, 6, 6, 6] 14 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555675 : enumTryVal 8 20 2 [5, 5, 5, 6, 7] 14 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55767 : enumTryVal 8 20 3 [5, 5, 7, 6] 9 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_569 : enumTryVal 8 20 5 [5, 6] 0 9 (enumDegDPAux 8 outR inBClq embReqs 20 5) = true := by decide +kernel
theorem ok_555575 : enumTryVal 8 20 2 [5, 5, 5, 5, 7] 16 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555758 : enumTryVal 8 20 2 [5, 5, 5, 7, 5] 16 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557567 : enumTryVal 8 20 2 [5, 5, 7, 5, 6] 13 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566756 : enumTryVal 8 20 2 [5, 6, 6, 7, 5] 12 6 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557657 : enumTryVal 8 20 2 [5, 5, 7, 6, 5] 12 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555577 : enumTryVal 8 20 2 [5, 5, 5, 5, 7] 16 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555775 : enumTryVal 8 20 2 [5, 5, 5, 7, 7] 13 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555677 : enumTryVal 8 20 2 [5, 5, 5, 6, 7] 14 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555579 : enumTryVal 8 20 2 [5, 5, 5, 5, 7] 16 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_565669 : enumTryVal 8 20 2 [5, 6, 5, 6, 6] 15 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556685 : enumTryVal 8 20 2 [5, 5, 6, 6, 8] 12 5 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_5579 : enumTryVal 8 20 4 [5, 5, 7] 4 9 (enumDegDPAux 8 outR inBClq embReqs 20 4) = true := by decide +kernel
theorem ok_55578 : enumTryVal 8 20 3 [5, 5, 5, 7] 10 8 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_556597 : enumTryVal 8 20 2 [5, 5, 6, 5, 9] 14 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_56696 : enumTryVal 8 20 3 [5, 6, 6, 9] 7 6 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_56685 : enumTryVal 8 20 3 [5, 6, 6, 8] 7 5 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_557568 : enumTryVal 8 20 2 [5, 5, 7, 5, 6] 13 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566577 : enumTryVal 8 20 2 [5, 6, 6, 5, 7] 13 7 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555768 : enumTryVal 8 20 2 [5, 5, 5, 7, 6] 15 8 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_557659 : enumTryVal 8 20 2 [5, 5, 7, 6, 5] 12 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_555559 : enumTryVal 8 20 2 [5, 5, 5, 5, 5] 18 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_556689 : enumTryVal 8 20 2 [5, 5, 6, 6, 8] 12 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_566679 : enumTryVal 8 20 2 [5, 6, 6, 6, 7] 11 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel
theorem ok_55777 : enumTryVal 8 20 3 [5, 5, 7, 7] 7 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_56699 : enumTryVal 8 20 3 [5, 6, 6, 9] 7 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_55779 : enumTryVal 8 20 3 [5, 5, 7, 7] 7 9 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_57577 : enumTryVal 8 20 3 [5, 7, 5, 7] 8 7 (enumDegDPAux 8 outR inBClq embReqs 20 3) = true := by decide +kernel
theorem ok_566659 : enumTryVal 8 20 2 [5, 6, 6, 6, 5] 14 9 (enumDegDPAux 8 outR inBClq embReqs 20 2) = true := by decide +kernel

end H9D08
