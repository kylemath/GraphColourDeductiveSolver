import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

private theorem pruned_ok :
    enumTryValSigned 9 60 3 [5, 5, 6, 5, 5] 32 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true ∧
    enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 5] 40 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true ∧
    enumTryValSigned 9 60 3 [5, 5, 7, 5, 5] 28 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true ∧
    enumTryValSigned 9 60 3 [5, 5, 7, 5, 5] 28 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true ∧
    enumTryValSigned 9 60 0 [5, 5, 7, 5, 5, 7, 5, 5] 56 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true ∧
    enumTryValSigned 9 60 0 [5, 5, 7, 5, 5, 7, 5, 5] 56 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true ∧
    enumTryValSigned 9 60 5 [5, 6, 5] 12 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true ∧
    enumTryValSigned 9 60 3 [5, 6, 5, 6, 5] 32 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true ∧
    enumTryValSigned 9 60 4 [5, 6, 6, 5] 20 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true ∧
    enumTryValSigned 9 60 3 [5, 6, 6, 5, 6] 28 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true ∧
    enumTryValSigned 9 60 3 [5, 6, 6, 6, 5] 28 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true ∧
    enumTryValSigned 9 60 8 [] 0 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8) = true ∧
    enumTryValSigned 9 60 8 [] 0 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8) = true ∧
    enumTryValSigned 9 60 8 [] 0 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8) = true := by decide +kernel

theorem ok_556555 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 5] 32 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := pruned_ok.1
theorem ok_5566555 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 5] 40 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := pruned_ok.2.1
theorem ok_557555 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 5] 28 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := pruned_ok.2.2.1
theorem ok_557556 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 5] 28 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := pruned_ok.2.2.2.1
theorem ok_557557555 : enumTryValSigned 9 60 0 [5, 5, 7, 5, 5, 7, 5, 5] 56 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := pruned_ok.2.2.2.2.1
theorem ok_557557556 : enumTryValSigned 9 60 0 [5, 5, 7, 5, 5, 7, 5, 5] 56 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := pruned_ok.2.2.2.2.2.1
theorem ok_5655 : enumTryValSigned 9 60 5 [5, 6, 5] 12 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := pruned_ok.2.2.2.2.2.2.1
theorem ok_565655 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 5] 32 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := pruned_ok.2.2.2.2.2.2.2.1
theorem ok_56655 : enumTryValSigned 9 60 4 [5, 6, 6, 5] 20 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := pruned_ok.2.2.2.2.2.2.2.2.1
theorem ok_566565 : enumTryValSigned 9 60 3 [5, 6, 6, 5, 6] 28 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.1
theorem ok_566655 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 5] 28 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.1
theorem ok_7 : enumTryValSigned 9 60 8 [] 0 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_8 : enumTryValSigned 9 60 8 [] 0 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_9 : enumTryValSigned 9 60 8 [] 0 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem ok_555565 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 6] 34 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555579 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 7] 32 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555666666 : enumTryValSigned 9 60 0 [5, 5, 5, 6, 6, 6, 6, 6] 56 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55566667 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 6, 6, 6] 48 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556565 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 6] 30 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5565755 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 5] 40 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565768 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 6] 38 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566667 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 6] 36 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566668 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 6] 36 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556755 : enumTryValSigned 9 60 3 [5, 5, 6, 7, 5] 26 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_557557558 : enumTryValSigned 9 60 0 [5, 5, 7, 5, 5, 7, 5, 5] 56 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_557558 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 5] 28 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55758 : enumTryValSigned 9 60 4 [5, 5, 7, 5] 20 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5578 : enumTryValSigned 9 60 5 [5, 5, 7] 8 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_566569 : enumTryValSigned 9 60 3 [5, 6, 6, 5, 6] 28 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_566665 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 6] 26 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel

end SignedH9D09_583
