import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555667 : enumTryValSigned 8 40 1 [5, 5, 5, 5, 6, 6] 46 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566756 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 5] 40 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55669 : enumTryValSigned 8 40 3 [5, 5, 6, 6] 22 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5567559 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 5] 38 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556765 : enumTryValSigned 8 40 2 [5, 5, 6, 7, 6] 28 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556768 : enumTryValSigned 8 40 2 [5, 5, 6, 7, 6] 28 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_557569 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 6] 28 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56565 : enumTryValSigned 8 40 3 [5, 6, 5, 6] 22 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5676676 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 7] 30 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5757576 : enumTryValSigned 8 40 1 [5, 7, 5, 7, 5, 7] 36 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_57576669 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 6, 6, 6] 46 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_57579 : enumTryValSigned 8 40 3 [5, 7, 5, 7] 18 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel

end SignedH9D08_583
