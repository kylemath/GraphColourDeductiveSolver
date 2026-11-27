import H9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace H9D11
open DampedB2Core H9CircularDP

private theorem pruned_ok :
    enumTryVal 11 50 5 [5, 5, 5, 5, 5] 18 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 6 [5, 5, 5, 5] 12 9 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true ∧
    enumTryVal 11 50 5 [5, 5, 5, 6, 5] 17 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 6 [5, 5, 5, 6] 11 8 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true ∧
    enumTryVal 11 50 6 [5, 5, 5, 6] 11 9 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true ∧
    enumTryVal 11 50 7 [5, 5, 5] 6 8 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true ∧
    enumTryVal 11 50 7 [5, 5, 5] 6 9 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true ∧
    enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true ∧
    enumTryVal 11 50 6 [5, 5, 6, 5] 11 9 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true ∧
    enumTryVal 11 50 7 [5, 5, 6] 5 7 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true ∧
    enumTryVal 11 50 7 [5, 5, 6] 5 8 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true ∧
    enumTryVal 11 50 7 [5, 5, 6] 5 9 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true ∧
    enumTryVal 11 50 8 [5, 5] 0 8 (enumDegDPAux 11 outR inBClq embReqs 50 8) = true ∧
    enumTryVal 11 50 8 [5, 5] 0 9 (enumDegDPAux 11 outR inBClq embReqs 50 8) = true ∧
    enumTryVal 11 50 9 [5] 0 7 (enumDegDPAux 11 outR inBClq embReqs 50 9) = true ∧
    enumTryVal 11 50 9 [5] 0 8 (enumDegDPAux 11 outR inBClq embReqs 50 9) = true ∧
    enumTryVal 11 50 9 [5] 0 9 (enumDegDPAux 11 outR inBClq embReqs 50 9) = true ∧
    enumTryVal 11 50 10 [] 0 6 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true ∧
    enumTryVal 11 50 10 [] 0 7 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true ∧
    enumTryVal 11 50 10 [] 0 8 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true ∧
    enumTryVal 11 50 10 [] 0 9 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true := by decide +kernel

theorem ok_555559 : enumTryVal 11 50 5 [5, 5, 5, 5, 5] 18 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := pruned_ok.1
theorem ok_555568 : enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := pruned_ok.2.1
theorem ok_555569 : enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := pruned_ok.2.2.1
theorem ok_55559 : enumTryVal 11 50 6 [5, 5, 5, 5] 12 9 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := pruned_ok.2.2.2.1
theorem ok_555659 : enumTryVal 11 50 5 [5, 5, 5, 6, 5] 17 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := pruned_ok.2.2.2.2.1
theorem ok_555668 : enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := pruned_ok.2.2.2.2.2.1
theorem ok_555669 : enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := pruned_ok.2.2.2.2.2.2.1
theorem ok_55568 : enumTryVal 11 50 6 [5, 5, 5, 6] 11 8 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := pruned_ok.2.2.2.2.2.2.2.1
theorem ok_55569 : enumTryVal 11 50 6 [5, 5, 5, 6] 11 9 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := pruned_ok.2.2.2.2.2.2.2.2.1
theorem ok_5558 : enumTryVal 11 50 7 [5, 5, 5] 6 8 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.1
theorem ok_5559 : enumTryVal 11 50 7 [5, 5, 5] 6 9 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.1
theorem ok_556555 : enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 5 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_556558 : enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_556559 : enumTryVal 11 50 5 [5, 5, 6, 5, 5] 16 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_556568 : enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 8 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_556569 : enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 9 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_55659 : enumTryVal 11 50 6 [5, 5, 6, 5] 11 9 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5567 : enumTryVal 11 50 7 [5, 5, 6] 5 7 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5568 : enumTryVal 11 50 7 [5, 5, 6] 5 8 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5569 : enumTryVal 11 50 7 [5, 5, 6] 5 9 (enumDegDPAux 11 outR inBClq embReqs 50 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_558 : enumTryVal 11 50 8 [5, 5] 0 8 (enumDegDPAux 11 outR inBClq embReqs 50 8) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_559 : enumTryVal 11 50 8 [5, 5] 0 9 (enumDegDPAux 11 outR inBClq embReqs 50 8) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_57 : enumTryVal 11 50 9 [5] 0 7 (enumDegDPAux 11 outR inBClq embReqs 50 9) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_58 : enumTryVal 11 50 9 [5] 0 8 (enumDegDPAux 11 outR inBClq embReqs 50 9) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_59 : enumTryVal 11 50 9 [5] 0 9 (enumDegDPAux 11 outR inBClq embReqs 50 9) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_6 : enumTryVal 11 50 10 [] 0 6 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_7 : enumTryVal 11 50 10 [] 0 7 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_8 : enumTryVal 11 50 10 [] 0 8 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_9 : enumTryVal 11 50 10 [] 0 9 (enumDegDPAux 11 outR inBClq embReqs 50 10) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem ok_555555 : enumTryVal 11 50 5 [5, 5, 5, 5, 5] 18 5 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_555566 : enumTryVal 11 50 5 [5, 5, 5, 5, 6] 17 6 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_555665 : enumTryVal 11 50 5 [5, 5, 5, 6, 6] 16 5 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_55557 : enumTryVal 11 50 6 [5, 5, 5, 5] 12 7 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := by decide +kernel
theorem ok_555557 : enumTryVal 11 50 5 [5, 5, 5, 5, 5] 18 7 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_55657 : enumTryVal 11 50 6 [5, 5, 6, 5] 11 7 (enumDegDPAux 11 outR inBClq embReqs 50 6) = true := by decide +kernel
theorem ok_56 : enumTryVal 11 50 9 [5] 0 6 (enumDegDPAux 11 outR inBClq embReqs 50 9) = true := by decide +kernel
theorem ok_556567 : enumTryVal 11 50 5 [5, 5, 6, 5, 6] 15 7 (enumDegDPAux 11 outR inBClq embReqs 50 5) = true := by decide +kernel
theorem ok_557 : enumTryVal 11 50 8 [5, 5] 0 7 (enumDegDPAux 11 outR inBClq embReqs 50 8) = true := by decide +kernel

end H9D11
