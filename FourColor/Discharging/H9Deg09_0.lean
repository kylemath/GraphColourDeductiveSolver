import H9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D09
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 9 30 3 [5, 5, 5, 8, 5] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 4 [5, 5, 5, 8] 10 6 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 4 [5, 5, 5, 8] 10 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 4 [5, 5, 5, 8] 10 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 4 [5, 5, 5, 8] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 3 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 3 [5, 5, 6, 7, 6] 12 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 3 [5, 5, 6, 7, 6] 12 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 3 [5, 5, 7, 5, 7] 12 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 3 [5, 5, 7, 5, 7] 12 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 3 [5, 5, 7, 6, 5] 12 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 4 [5, 5, 7, 6] 9 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 4 [5, 5, 7, 6] 9 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 5 [5, 5, 7] 4 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true ∧
    enumTryVal 9 30 5 [5, 5, 7] 4 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true ∧
    enumTryVal 9 30 6 [5, 5] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true ∧
    enumTryVal 9 30 5 [5, 6, 5] 6 5 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true ∧
    enumTryVal 9 30 3 [5, 6, 5, 6, 5] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 3 [5, 6, 5, 6, 5] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 3 [5, 6, 5, 6, 7] 13 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 3 [5, 6, 5, 6, 7] 13 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 3 [5, 6, 5, 7, 5] 15 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 4 [5, 6, 5, 7] 9 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 4 [5, 6, 5, 7] 9 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 5 [5, 6, 5] 6 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true ∧
    enumTryVal 9 30 4 [5, 6, 6, 5] 10 5 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 3 [5, 6, 6, 5, 6] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 4 [5, 6, 6, 5] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 3 [5, 6, 6, 6, 6] 13 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 3 [5, 6, 6, 6, 6] 13 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true ∧
    enumTryVal 9 30 4 [5, 6, 6, 6] 9 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 4 [5, 6, 6, 6] 9 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true ∧
    enumTryVal 9 30 5 [5, 6, 6] 5 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true ∧
    enumTryVal 9 30 5 [5, 6, 6] 5 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true ∧
    enumTryVal 9 30 6 [5, 6] 0 8 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true ∧
    enumTryVal 9 30 6 [5, 6] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true ∧
    enumTryVal 9 30 7 [5] 0 8 (enumDegDPAux 9 outR inBClq embReqs 30 7) = true ∧
    enumTryVal 9 30 7 [5] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 7) = true ∧
    enumTryVal 9 30 8 [] 0 7 (enumDegDPAux 9 outR inBClq embReqs 30 8) = true ∧
    enumTryVal 9 30 8 [] 0 8 (enumDegDPAux 9 outR inBClq embReqs 30 8) = true ∧
    enumTryVal 9 30 8 [] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 8) = true := by decide +kernel

theorem ok_555859 : enumTryVal 9 30 3 [5, 5, 5, 8, 5] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.1
theorem ok_55586 : enumTryVal 9 30 4 [5, 5, 5, 8] 10 6 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := pruned_ok.2.1
theorem ok_55587 : enumTryVal 9 30 4 [5, 5, 5, 8] 10 7 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := pruned_ok.2.2.1
theorem ok_55588 : enumTryVal 9 30 4 [5, 5, 5, 8] 10 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := pruned_ok.2.2.2.1
theorem ok_55589 : enumTryVal 9 30 4 [5, 5, 5, 8] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := pruned_ok.2.2.2.2.1
theorem ok_556555 : enumTryVal 9 30 3 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.2.2.2.2.2.1
theorem ok_556768 : enumTryVal 9 30 3 [5, 5, 6, 7, 6] 12 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.2.2.2.2.2.2.1
theorem ok_556769 : enumTryVal 9 30 3 [5, 5, 6, 7, 6] 12 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.2.2.2.2.2.2.2.1
theorem ok_557578 : enumTryVal 9 30 3 [5, 5, 7, 5, 7] 12 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.2.2.2.2.2.2.2.2.1
theorem ok_557579 : enumTryVal 9 30 3 [5, 5, 7, 5, 7] 12 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.1
theorem ok_557655 : enumTryVal 9 30 3 [5, 5, 7, 6, 5] 12 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.1
theorem ok_55768 : enumTryVal 9 30 4 [5, 5, 7, 6] 9 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_55769 : enumTryVal 9 30 4 [5, 5, 7, 6] 9 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5578 : enumTryVal 9 30 5 [5, 5, 7] 4 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5579 : enumTryVal 9 30 5 [5, 5, 7] 4 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_559 : enumTryVal 9 30 6 [5, 5] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5655 : enumTryVal 9 30 5 [5, 6, 5] 6 5 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_565655 : enumTryVal 9 30 3 [5, 6, 5, 6, 5] 16 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_565659 : enumTryVal 9 30 3 [5, 6, 5, 6, 5] 16 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_565678 : enumTryVal 9 30 3 [5, 6, 5, 6, 7] 13 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_565679 : enumTryVal 9 30 3 [5, 6, 5, 6, 7] 13 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_565755 : enumTryVal 9 30 3 [5, 6, 5, 7, 5] 15 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56578 : enumTryVal 9 30 4 [5, 6, 5, 7] 9 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56579 : enumTryVal 9 30 4 [5, 6, 5, 7] 9 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5659 : enumTryVal 9 30 5 [5, 6, 5] 6 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56655 : enumTryVal 9 30 4 [5, 6, 6, 5] 10 5 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_566565 : enumTryVal 9 30 3 [5, 6, 6, 5, 6] 14 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56659 : enumTryVal 9 30 4 [5, 6, 6, 5] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_566668 : enumTryVal 9 30 3 [5, 6, 6, 6, 6] 13 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_566669 : enumTryVal 9 30 3 [5, 6, 6, 6, 6] 13 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56668 : enumTryVal 9 30 4 [5, 6, 6, 6] 9 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56669 : enumTryVal 9 30 4 [5, 6, 6, 6] 9 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5668 : enumTryVal 9 30 5 [5, 6, 6] 5 8 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5669 : enumTryVal 9 30 5 [5, 6, 6] 5 9 (enumDegDPAux 9 outR inBClq embReqs 30 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_568 : enumTryVal 9 30 6 [5, 6] 0 8 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_569 : enumTryVal 9 30 6 [5, 6] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_58 : enumTryVal 9 30 7 [5] 0 8 (enumDegDPAux 9 outR inBClq embReqs 30 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_59 : enumTryVal 9 30 7 [5] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_7 : enumTryVal 9 30 8 [] 0 7 (enumDegDPAux 9 outR inBClq embReqs 30 8) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_8 : enumTryVal 9 30 8 [] 0 8 (enumDegDPAux 9 outR inBClq embReqs 30 8) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_9 : enumTryVal 9 30 8 [] 0 9 (enumDegDPAux 9 outR inBClq embReqs 30 8) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem ok_555565 : enumTryVal 9 30 3 [5, 5, 5, 5, 6] 17 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_565656 : enumTryVal 9 30 3 [5, 6, 5, 6, 5] 16 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_565666 : enumTryVal 9 30 3 [5, 6, 5, 6, 6] 15 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_55558 : enumTryVal 9 30 4 [5, 5, 5, 5] 12 8 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_55569 : enumTryVal 9 30 4 [5, 5, 5, 6] 11 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_555766 : enumTryVal 9 30 3 [5, 5, 5, 7, 6] 15 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556658 : enumTryVal 9 30 3 [5, 5, 6, 6, 5] 15 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556676 : enumTryVal 9 30 3 [5, 5, 6, 6, 7] 12 6 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_566665 : enumTryVal 9 30 3 [5, 6, 6, 6, 6] 13 5 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556578 : enumTryVal 9 30 3 [5, 5, 6, 5, 7] 14 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556587 : enumTryVal 9 30 3 [5, 5, 6, 5, 8] 14 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_56569 : enumTryVal 9 30 4 [5, 6, 5, 6] 10 9 (enumDegDPAux 9 outR inBClq embReqs 30 4) = true := by decide +kernel
theorem ok_557577 : enumTryVal 9 30 3 [5, 5, 7, 5, 7] 12 7 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556589 : enumTryVal 9 30 3 [5, 5, 6, 5, 8] 14 9 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_565758 : enumTryVal 9 30 3 [5, 6, 5, 7, 5] 15 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel
theorem ok_556678 : enumTryVal 9 30 3 [5, 5, 6, 6, 7] 12 8 (enumDegDPAux 9 outR inBClq embReqs 30 3) = true := by decide +kernel

end H9D09
