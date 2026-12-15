import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555578 : enumTryValSigned 8 40 2 [5, 5, 5, 5, 7] 32 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_555768 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 6] 32 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55579 : enumTryValSigned 8 40 3 [5, 5, 5, 7] 20 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5575665 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 6, 6] 40 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55757669 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 6, 6] 44 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5575767 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 6] 38 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575778 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 7] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5665768 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 7, 6] 42 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566578 : enumTryValSigned 8 40 2 [5, 6, 6, 5, 7] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5667576 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 5, 7] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5667666 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 6, 6] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56756 : enumTryValSigned 8 40 3 [5, 6, 7, 5] 20 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel

end SignedH9D08_583
