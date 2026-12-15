import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5567579 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 7] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5567668 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 6, 6] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556769 : enumTryValSigned 8 40 2 [5, 5, 6, 7, 6] 28 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5575857 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 8, 5] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5578 : enumTryValSigned 8 40 4 [5, 5, 7] 8 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_565667 : enumTryValSigned 8 40 2 [5, 6, 5, 6, 6] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56668 : enumTryValSigned 8 40 3 [5, 6, 6, 6] 22 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5669 : enumTryValSigned 8 40 4 [5, 6, 6] 12 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_5675765 : enumTryValSigned 8 40 1 [5, 6, 7, 5, 7, 6] 36 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5678 : enumTryValSigned 8 40 4 [5, 6, 7] 8 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_57577 : enumTryValSigned 8 40 3 [5, 7, 5, 7] 18 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel

end SignedH9D08_583
