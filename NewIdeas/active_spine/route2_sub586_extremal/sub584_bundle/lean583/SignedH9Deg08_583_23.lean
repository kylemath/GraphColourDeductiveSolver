import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55565 : enumTryValSigned 8 40 3 [5, 5, 5, 6] 22 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_556566 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 6] 32 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5567575 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 7] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575855 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 8, 5] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575856 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 8, 5] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575859 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 8, 5] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55759 : enumTryValSigned 8 40 3 [5, 5, 7, 5] 22 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5665665 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 6, 6] 44 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5666758 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 7, 5] 40 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56667666 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 6] 44 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_56769 : enumTryValSigned 8 40 3 [5, 6, 7, 6] 18 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel

end SignedH9D08_583
