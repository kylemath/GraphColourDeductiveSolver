import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555565 : enumTryValSigned 8 40 2 [5, 5, 5, 5, 6] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_555568 : enumTryValSigned 8 40 2 [5, 5, 5, 5, 6] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5556665 : enumTryValSigned 8 40 1 [5, 5, 5, 6, 6, 6] 44 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_555668 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 6] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556568 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 6] 32 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556756 : enumTryValSigned 8 40 2 [5, 5, 6, 7, 5] 30 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5575666 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 6, 6] 40 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557658 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 5] 28 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5659 : enumTryValSigned 8 40 4 [5, 6, 5] 14 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_5668 : enumTryValSigned 8 40 4 [5, 6, 6] 12 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_5675768 : enumTryValSigned 8 40 1 [5, 6, 7, 5, 7, 6] 36 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5758 : enumTryValSigned 8 40 4 [5, 7, 5] 14 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel

end SignedH9D08_583
