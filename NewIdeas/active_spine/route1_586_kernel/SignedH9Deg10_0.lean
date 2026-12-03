import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

private theorem pruned_ok :
    enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 5] 56 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true ∧
    enumTryValSigned 10 80 4 [5, 5, 6, 5, 5] 32 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true ∧
    enumTryValSigned 10 80 6 [5, 6, 5] 12 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true ∧
    enumTryValSigned 10 80 4 [5, 6, 5, 6, 5] 32 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true ∧
    enumTryValSigned 10 80 3 [5, 6, 5, 6, 6, 5] 40 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true ∧
    enumTryValSigned 10 80 9 [] 0 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 9) = true ∧
    enumTryValSigned 10 80 9 [] 0 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 9) = true ∧
    enumTryValSigned 10 80 9 [] 0 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 9) = true ∧
    enumTryValSigned 10 80 9 [] 0 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 9) = true := by decide +kernel

theorem ok_55565555 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 5] 56 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := pruned_ok.1
theorem ok_556555 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 5] 32 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := pruned_ok.2.1
theorem ok_5655 : enumTryValSigned 10 80 6 [5, 6, 5] 12 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := pruned_ok.2.2.1
theorem ok_565655 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 5] 32 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := pruned_ok.2.2.2.1
theorem ok_5656655 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 6, 5] 40 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := pruned_ok.2.2.2.2.1
theorem ok_6 : enumTryValSigned 10 80 9 [] 0 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 9) = true := pruned_ok.2.2.2.2.2.1
theorem ok_7 : enumTryValSigned 10 80 9 [] 0 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 9) = true := pruned_ok.2.2.2.2.2.2.1
theorem ok_8 : enumTryValSigned 10 80 9 [] 0 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 9) = true := pruned_ok.2.2.2.2.2.2.2.1
theorem ok_9 : enumTryValSigned 10 80 9 [] 0 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 9) = true := pruned_ok.2.2.2.2.2.2.2.2

theorem ok_5555556666 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 5, 6, 6, 6] 76 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_555555668 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 6, 6] 68 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555556669 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 6, 6, 6] 64 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555576 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 7] 32 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_555578 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 7] 32 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5556568 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 6] 42 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55566558 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 5, 5] 52 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5565668 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 6] 40 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556658 : enumTryValSigned 10 80 4 [5, 5, 6, 6, 5] 30 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5656567 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 5, 6] 40 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel

end SignedH9D10
