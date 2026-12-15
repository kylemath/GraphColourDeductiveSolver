import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_556579 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 7] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556658 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 5] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5566669 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 6] 42 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566678 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 7] 38 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566766 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 6] 38 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55757758 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 7, 5] 42 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_557669 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 6] 26 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_567575 : enumTryValSigned 8 40 2 [5, 6, 7, 5, 7] 24 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5676666 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 6] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56779 : enumTryValSigned 8 40 3 [5, 6, 7, 7] 16 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_57666 : enumTryValSigned 8 40 3 [5, 7, 6, 6] 18 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_6666669 : enumTryValSigned 8 40 1 [6, 6, 6, 6, 6, 6] 40 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel

end SignedH9D08_583
