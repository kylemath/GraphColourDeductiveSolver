import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5565856 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 8, 5] 38 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566679 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 7] 38 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556765 : enumTryValSigned 8 40 2 [5, 5, 6, 7, 6] 28 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55685 : enumTryValSigned 8 40 3 [5, 5, 6, 8] 18 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_565668 : enumTryValSigned 8 40 2 [5, 6, 5, 6, 6] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5666679 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 7] 38 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_567579 : enumTryValSigned 8 40 2 [5, 6, 7, 5, 7] 24 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_567675 : enumTryValSigned 8 40 2 [5, 6, 7, 6, 7] 20 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5767 : enumTryValSigned 8 40 4 [5, 7, 6] 12 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_579 : enumTryValSigned 8 40 5 [5, 7] 0 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true := by decide +kernel

end SignedH9D08
