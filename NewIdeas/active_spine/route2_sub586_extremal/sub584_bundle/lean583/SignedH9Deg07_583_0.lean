import SignedH9Deg07_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

private theorem pruned_ok :
    enumTryValSigned 7 20 3 [5, 6, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true ∧
    enumTryValSigned 7 20 2 [5, 6, 6, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true ∧
    enumTryValSigned 7 20 0 [5, 6, 6, 7, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 6, 6, 7, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 2 [5, 6, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true ∧
    enumTryValSigned 7 20 0 [5, 6, 7, 6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 6, 7, 6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 6, 7, 6, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 1 [5, 6, 7, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true ∧
    enumTryValSigned 7 20 0 [5, 6, 7, 7, 6, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 6, 7, 7, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 6, 7, 7, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 3 [5, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true ∧
    enumTryValSigned 7 20 3 [5, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true ∧
    enumTryValSigned 7 20 1 [5, 7, 5, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true ∧
    enumTryValSigned 7 20 1 [5, 7, 5, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 5, 7, 5, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 5, 7, 5, 7] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 5, 7, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 5, 7, 6, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 5, 7, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 5, 7, 6, 7] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 5, 7, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 5, 7, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 6, 6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 6, 6, 6, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 6, 6, 7, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 6, 6, 7, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 6, 7, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 6, 7, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 2 [5, 7, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true ∧
    enumTryValSigned 7 20 2 [5, 7, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 7, 5, 8, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 7, 5, 8, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 7, 6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 0 [5, 7, 7, 6, 6, 7] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 5 [6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 5) = true ∧
    enumTryValSigned 7 20 4 [6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4) = true ∧
    enumTryValSigned 7 20 3 [6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true ∧
    enumTryValSigned 7 20 2 [6, 6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true ∧
    enumTryValSigned 7 20 1 [6, 6, 6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true ∧
    enumTryValSigned 7 20 0 [6, 6, 6, 6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 1 [6, 6, 6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true ∧
    enumTryValSigned 7 20 2 [6, 6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true ∧
    enumTryValSigned 7 20 1 [6, 6, 6, 7, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true ∧
    enumTryValSigned 7 20 0 [6, 6, 6, 7, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 3 [6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true ∧
    enumTryValSigned 7 20 2 [6, 6, 7, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true ∧
    enumTryValSigned 7 20 1 [6, 6, 7, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true ∧
    enumTryValSigned 7 20 1 [6, 6, 7, 6, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true ∧
    enumTryValSigned 7 20 0 [6, 6, 7, 6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true ∧
    enumTryValSigned 7 20 1 [6, 6, 7, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel

theorem ok_5655 : enumTryValSigned 7 20 3 [5, 6, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true := pruned_ok.1
theorem ok_56655 : enumTryValSigned 7 20 2 [5, 6, 6, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := pruned_ok.2.1
theorem ok_5667665 : enumTryValSigned 7 20 0 [5, 6, 6, 7, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.1
theorem ok_5667755 : enumTryValSigned 7 20 0 [5, 6, 6, 7, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.1
theorem ok_56755 : enumTryValSigned 7 20 2 [5, 6, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := pruned_ok.2.2.2.2.1
theorem ok_5676665 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.1
theorem ok_5676675 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.1
theorem ok_5676755 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.1
theorem ok_567755 : enumTryValSigned 7 20 1 [5, 6, 7, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := pruned_ok.2.2.2.2.2.2.2.2.1
theorem ok_5677655 : enumTryValSigned 7 20 0 [5, 6, 7, 7, 6, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.1
theorem ok_5677665 : enumTryValSigned 7 20 0 [5, 6, 7, 7, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5677755 : enumTryValSigned 7 20 0 [5, 6, 7, 7, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5755 : enumTryValSigned 7 20 3 [5, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5756 : enumTryValSigned 7 20 3 [5, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_575755 : enumTryValSigned 7 20 1 [5, 7, 5, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_575756 : enumTryValSigned 7 20 1 [5, 7, 5, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5757575 : enumTryValSigned 7 20 0 [5, 7, 5, 7, 5, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5757576 : enumTryValSigned 7 20 0 [5, 7, 5, 7, 5, 7] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5757665 : enumTryValSigned 7 20 0 [5, 7, 5, 7, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5757666 : enumTryValSigned 7 20 0 [5, 7, 5, 7, 6, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5757675 : enumTryValSigned 7 20 0 [5, 7, 5, 7, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5757676 : enumTryValSigned 7 20 0 [5, 7, 5, 7, 6, 7] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5757755 : enumTryValSigned 7 20 0 [5, 7, 5, 7, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5757756 : enumTryValSigned 7 20 0 [5, 7, 5, 7, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5766665 : enumTryValSigned 7 20 0 [5, 7, 6, 6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5766666 : enumTryValSigned 7 20 0 [5, 7, 6, 6, 6, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5766765 : enumTryValSigned 7 20 0 [5, 7, 6, 6, 7, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5766766 : enumTryValSigned 7 20 0 [5, 7, 6, 6, 7, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5767755 : enumTryValSigned 7 20 0 [5, 7, 6, 7, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5767756 : enumTryValSigned 7 20 0 [5, 7, 6, 7, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_57755 : enumTryValSigned 7 20 2 [5, 7, 7, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_57756 : enumTryValSigned 7 20 2 [5, 7, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5775855 : enumTryValSigned 7 20 0 [5, 7, 7, 5, 8, 5] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5775856 : enumTryValSigned 7 20 0 [5, 7, 7, 5, 8, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5776675 : enumTryValSigned 7 20 0 [5, 7, 7, 6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5776676 : enumTryValSigned 7 20 0 [5, 7, 7, 6, 6, 7] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_65 : enumTryValSigned 7 20 5 [6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_665 : enumTryValSigned 7 20 4 [6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_6665 : enumTryValSigned 7 20 3 [6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_66665 : enumTryValSigned 7 20 2 [6, 6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_666665 : enumTryValSigned 7 20 1 [6, 6, 6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_6666665 : enumTryValSigned 7 20 0 [6, 6, 6, 6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_666675 : enumTryValSigned 7 20 1 [6, 6, 6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_66675 : enumTryValSigned 7 20 2 [6, 6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_666765 : enumTryValSigned 7 20 1 [6, 6, 6, 7, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_6667665 : enumTryValSigned 7 20 0 [6, 6, 6, 7, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_6675 : enumTryValSigned 7 20 3 [6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_66765 : enumTryValSigned 7 20 2 [6, 6, 7, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_667665 : enumTryValSigned 7 20 1 [6, 6, 7, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_667666 : enumTryValSigned 7 20 1 [6, 6, 7, 6, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_6676675 : enumTryValSigned 7 20 0 [6, 6, 7, 6, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_667675 : enumTryValSigned 7 20 1 [6, 6, 7, 6, 7] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem ok_557665 : enumTryValSigned 7 20 1 [5, 5, 7, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_566669 : enumTryValSigned 7 20 1 [5, 6, 6, 6, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_5687 : enumTryValSigned 7 20 3 [5, 6, 8] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true := by decide +kernel
theorem ok_5758 : enumTryValSigned 7 20 3 [5, 7, 5] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true := by decide +kernel
theorem ok_5766768 : enumTryValSigned 7 20 0 [5, 7, 6, 6, 7, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5766769 : enumTryValSigned 7 20 0 [5, 7, 6, 6, 7, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_576677 : enumTryValSigned 7 20 1 [5, 7, 6, 6, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_6667667 : enumTryValSigned 7 20 0 [6, 6, 6, 7, 6, 6] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel

end SignedH9D07_583
