import H9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D10
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 10 40 4 [5, 5, 5, 5, 5] 18 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 5 [5, 5, 5, 5] 12 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 5, 5, 7, 5] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 5 [5, 5, 5, 7] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 5 [5, 5, 5, 7] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 6 [5, 5, 5] 6 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 5, 6, 6, 6] 14 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 5, 6, 6, 6] 14 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 5 [5, 5, 6, 6] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 5 [5, 5, 6, 6] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 6 [5, 5, 6] 5 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 6 [5, 5, 6] 5 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 5 [5, 5, 7, 5] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 6 [5, 5, 7] 4 7 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 6 [5, 5, 7] 4 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 6 [5, 5, 7] 4 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 7 [5, 5] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true ∧
    enumTryVal 10 40 6 [5, 6, 5] 6 5 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true ∧
    enumTryVal 10 40 5 [5, 6, 5, 6] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 5 [5, 6, 5, 6] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true ∧
    enumTryVal 10 40 6 [5, 6, 5] 6 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 6 [5, 6, 5] 6 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 6 [5, 6, 6] 5 7 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 6 [5, 6, 6] 5 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 6 [5, 6, 6] 5 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true ∧
    enumTryVal 10 40 7 [5, 6] 0 7 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true ∧
    enumTryVal 10 40 7 [5, 6] 0 8 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true ∧
    enumTryVal 10 40 7 [5, 6] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true ∧
    enumTryVal 10 40 8 [5] 0 7 (enumDegDPAux 10 outR inBClq embReqs 40 8) = true ∧
    enumTryVal 10 40 8 [5] 0 8 (enumDegDPAux 10 outR inBClq embReqs 40 8) = true ∧
    enumTryVal 10 40 8 [5] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 8) = true ∧
    enumTryVal 10 40 9 [] 0 6 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true ∧
    enumTryVal 10 40 9 [] 0 7 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true ∧
    enumTryVal 10 40 9 [] 0 8 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true ∧
    enumTryVal 10 40 9 [] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true := by decide +kernel

theorem ok_555559 : enumTryVal 10 40 4 [5, 5, 5, 5, 5] 18 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.1
theorem ok_555578 : enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.1
theorem ok_555579 : enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.1
theorem ok_55559 : enumTryVal 10 40 5 [5, 5, 5, 5] 12 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := pruned_ok.2.2.2.1
theorem ok_555678 : enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.2.2.1
theorem ok_555679 : enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.2.2.2.1
theorem ok_555759 : enumTryVal 10 40 4 [5, 5, 5, 7, 5] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.2.2.2.2.1
theorem ok_55578 : enumTryVal 10 40 5 [5, 5, 5, 7] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := pruned_ok.2.2.2.2.2.2.2.1
theorem ok_55579 : enumTryVal 10 40 5 [5, 5, 5, 7] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := pruned_ok.2.2.2.2.2.2.2.2.1
theorem ok_5559 : enumTryVal 10 40 6 [5, 5, 5] 6 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.1
theorem ok_556555 : enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.1
theorem ok_556559 : enumTryVal 10 40 4 [5, 5, 6, 5, 5] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_556578 : enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_556579 : enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_556659 : enumTryVal 10 40 4 [5, 5, 6, 6, 5] 15 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_556668 : enumTryVal 10 40 4 [5, 5, 6, 6, 6] 14 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_556669 : enumTryVal 10 40 4 [5, 5, 6, 6, 6] 14 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_55668 : enumTryVal 10 40 5 [5, 5, 6, 6] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_55669 : enumTryVal 10 40 5 [5, 5, 6, 6] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5568 : enumTryVal 10 40 6 [5, 5, 6] 5 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5569 : enumTryVal 10 40 6 [5, 5, 6] 5 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_55759 : enumTryVal 10 40 5 [5, 5, 7, 5] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5577 : enumTryVal 10 40 6 [5, 5, 7] 4 7 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5578 : enumTryVal 10 40 6 [5, 5, 7] 4 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5579 : enumTryVal 10 40 6 [5, 5, 7] 4 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_559 : enumTryVal 10 40 7 [5, 5] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5655 : enumTryVal 10 40 6 [5, 6, 5] 6 5 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_565655 : enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_565659 : enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_565668 : enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_565669 : enumTryVal 10 40 4 [5, 6, 5, 6, 6] 15 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56568 : enumTryVal 10 40 5 [5, 6, 5, 6] 10 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56569 : enumTryVal 10 40 5 [5, 6, 5, 6] 10 9 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5658 : enumTryVal 10 40 6 [5, 6, 5] 6 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5659 : enumTryVal 10 40 6 [5, 6, 5] 6 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5667 : enumTryVal 10 40 6 [5, 6, 6] 5 7 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5668 : enumTryVal 10 40 6 [5, 6, 6] 5 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5669 : enumTryVal 10 40 6 [5, 6, 6] 5 9 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_567 : enumTryVal 10 40 7 [5, 6] 0 7 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_568 : enumTryVal 10 40 7 [5, 6] 0 8 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_569 : enumTryVal 10 40 7 [5, 6] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_57 : enumTryVal 10 40 8 [5] 0 7 (enumDegDPAux 10 outR inBClq embReqs 40 8) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_58 : enumTryVal 10 40 8 [5] 0 8 (enumDegDPAux 10 outR inBClq embReqs 40 8) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_59 : enumTryVal 10 40 8 [5] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 8) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_6 : enumTryVal 10 40 9 [] 0 6 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_7 : enumTryVal 10 40 9 [] 0 7 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_8 : enumTryVal 10 40 9 [] 0 8 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_9 : enumTryVal 10 40 9 [] 0 9 (enumDegDPAux 10 outR inBClq embReqs 40 9) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem ok_555565 : enumTryVal 10 40 4 [5, 5, 5, 5, 6] 17 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_556566 : enumTryVal 10 40 4 [5, 5, 6, 5, 6] 15 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555557 : enumTryVal 10 40 4 [5, 5, 5, 5, 5] 18 7 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555675 : enumTryVal 10 40 4 [5, 5, 5, 6, 7] 14 5 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_565656 : enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_556576 : enumTryVal 10 40 4 [5, 5, 6, 5, 7] 14 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555576 : enumTryVal 10 40 4 [5, 5, 5, 5, 7] 16 6 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_5666 : enumTryVal 10 40 6 [5, 6, 6] 5 6 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := by decide +kernel
theorem ok_5558 : enumTryVal 10 40 6 [5, 5, 5] 6 8 (enumDegDPAux 10 outR inBClq embReqs 40 6) = true := by decide +kernel
theorem ok_55757 : enumTryVal 10 40 5 [5, 5, 7, 5] 10 7 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by decide +kernel
theorem ok_555569 : enumTryVal 10 40 4 [5, 5, 5, 5, 6] 17 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_555758 : enumTryVal 10 40 4 [5, 5, 5, 7, 5] 16 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_55568 : enumTryVal 10 40 5 [5, 5, 5, 6] 11 8 (enumDegDPAux 10 outR inBClq embReqs 40 5) = true := by decide +kernel
theorem ok_555669 : enumTryVal 10 40 4 [5, 5, 5, 6, 6] 16 9 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel
theorem ok_565658 : enumTryVal 10 40 4 [5, 6, 5, 6, 5] 16 8 (enumDegDPAux 10 outR inBClq embReqs 40 4) = true := by decide +kernel

end H9D10
