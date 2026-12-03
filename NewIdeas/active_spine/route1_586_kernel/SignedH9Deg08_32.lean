import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555758 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 5] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5566667 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 6] 42 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5567575 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 7] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55688 : enumTryValSigned 8 40 3 [5, 5, 6, 8] 18 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_557658 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 5] 28 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5666756 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 7, 5] 40 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56675769 : enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 6] 46 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5768 : enumTryValSigned 8 40 4 [5, 7, 6] 12 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_66666667 : enumTryValSigned 8 40 0 [6, 6, 6, 6, 6, 6, 6] 50 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_6666667 : enumTryValSigned 8 40 1 [6, 6, 6, 6, 6, 6] 40 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel

end SignedH9D08
