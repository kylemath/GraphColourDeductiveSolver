import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55559 : enumTryValSigned 8 40 3 [5, 5, 5, 5] 24 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5556668 : enumTryValSigned 8 40 1 [5, 5, 5, 6, 6, 6] 44 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5565765 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 7, 6] 42 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556589 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 8] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5566755 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 5] 40 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_565675 : enumTryValSigned 8 40 2 [5, 6, 5, 6, 7] 30 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_565765 : enumTryValSigned 8 40 2 [5, 6, 5, 7, 6] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5666756 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 7, 5] 40 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566678 : enumTryValSigned 8 40 2 [5, 6, 6, 6, 7] 28 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56675757 : enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 5] 48 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5757669 : enumTryValSigned 8 40 1 [5, 7, 5, 7, 6, 6] 36 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel

end SignedH9D08_583
