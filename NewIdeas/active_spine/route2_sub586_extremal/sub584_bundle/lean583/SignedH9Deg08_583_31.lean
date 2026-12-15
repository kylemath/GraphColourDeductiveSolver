import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555665 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 6] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5566679 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 7] 38 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556677 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 7] 28 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55678 : enumTryValSigned 8 40 3 [5, 5, 6, 7] 18 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5575756 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 5] 40 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557657 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 5] 28 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_565769 : enumTryValSigned 8 40 2 [5, 6, 5, 7, 6] 32 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56665 : enumTryValSigned 8 40 3 [5, 6, 6, 6] 22 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_56667668 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 6] 44 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_56678 : enumTryValSigned 8 40 3 [5, 6, 6, 7] 18 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_56776 : enumTryValSigned 8 40 3 [5, 6, 7, 7] 16 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_56778 : enumTryValSigned 8 40 3 [5, 6, 7, 7] 16 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel

end SignedH9D08_583
