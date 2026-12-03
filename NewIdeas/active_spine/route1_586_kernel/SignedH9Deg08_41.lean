import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555678 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 7] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55569 : enumTryValSigned 8 40 3 [5, 5, 5, 6] 22 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_556677 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 7] 28 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55669 : enumTryValSigned 8 40 3 [5, 5, 6, 6] 22 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5567666 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 6, 6] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55698 : enumTryValSigned 8 40 3 [5, 5, 6, 9] 18 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5575779 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 7] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56569 : enumTryValSigned 8 40 3 [5, 6, 5, 6] 22 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_576668 : enumTryValSigned 8 40 2 [5, 7, 6, 6, 6] 28 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_66666668 : enumTryValSigned 8 40 0 [6, 6, 6, 6, 6, 6, 6] 50 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel

end SignedH9D08
