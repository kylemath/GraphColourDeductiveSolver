import SignedH9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D11
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

private theorem pruned_ok :
    enumTryValSigned 11 100 10 [] 0 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 10) = true ∧
    enumTryValSigned 11 100 10 [] 0 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 10) = true ∧
    enumTryValSigned 11 100 10 [] 0 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 10) = true ∧
    enumTryValSigned 11 100 10 [] 0 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 10) = true := by decide +kernel

theorem ok_6 : enumTryValSigned 11 100 10 [] 0 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 10) = true := pruned_ok.1
theorem ok_7 : enumTryValSigned 11 100 10 [] 0 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 10) = true := pruned_ok.2.1
theorem ok_8 : enumTryValSigned 11 100 10 [] 0 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 10) = true := pruned_ok.2.2.1
theorem ok_9 : enumTryValSigned 11 100 10 [] 0 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 10) = true := pruned_ok.2.2.2

theorem ok_55555555 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 5, 5] 60 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_55555556556 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 5, 6, 5, 5] 92 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_55555557 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 5, 5] 60 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_5555556558 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 5] 80 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_5555565556 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 6, 5, 5, 5] 80 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_555556557 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 6, 5, 5] 68 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_555556558 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 6, 5, 5] 68 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_555556559 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 6, 5, 5] 68 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_55556556 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 6, 5, 5] 56 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_557 : enumTryValSigned 11 100 8 [5, 5] 0 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 8) = true := by decide +kernel

end SignedH9D11
