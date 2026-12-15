import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555575 : enumTryValSigned 8 40 2 [5, 5, 5, 5, 7] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5559 : enumTryValSigned 8 40 4 [5, 5, 5] 12 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_55668 : enumTryValSigned 8 40 3 [5, 5, 6, 6] 22 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_55755 : enumTryValSigned 8 40 3 [5, 5, 7, 5] 22 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_55757668 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 6, 6] 44 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_565665 : enumTryValSigned 8 40 2 [5, 6, 5, 6, 6] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_565768 : enumTryValSigned 8 40 2 [5, 6, 5, 7, 6] 32 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5666667 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 6] 42 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5666668 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 6] 42 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5666765 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 7, 6] 38 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56675759 : enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 5] 48 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5667668 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 6, 6] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel

end SignedH9D08_583
