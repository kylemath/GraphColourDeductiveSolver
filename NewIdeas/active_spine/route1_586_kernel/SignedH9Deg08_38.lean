import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555578 : enumTryValSigned 8 40 2 [5, 5, 5, 5, 7] 32 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5556667 : enumTryValSigned 8 40 1 [5, 5, 5, 6, 6, 6] 44 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556589 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 8] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556657 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 5] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556659 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 5] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_557567 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 6] 28 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5576579 : enumTryValSigned 8 40 1 [5, 5, 7, 6, 5, 7] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56568 : enumTryValSigned 8 40 3 [5, 6, 5, 6] 22 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_56578 : enumTryValSigned 8 40 3 [5, 6, 5, 7] 20 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_56757657 : enumTryValSigned 8 40 0 [5, 6, 7, 5, 7, 6, 5] 44 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel

end SignedH9D08
