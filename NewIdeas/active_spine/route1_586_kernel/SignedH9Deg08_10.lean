import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555755 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 5] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5567558 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 5] 38 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556779 : enumTryValSigned 8 40 2 [5, 5, 6, 7, 7] 26 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55695 : enumTryValSigned 8 40 3 [5, 5, 6, 9] 18 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5575666 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 6, 6] 40 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557579 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 7] 26 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_557676 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 7] 22 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56675759 : enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 5] 48 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_567569 : enumTryValSigned 8 40 2 [5, 6, 7, 5, 6] 26 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5675769 : enumTryValSigned 8 40 1 [5, 6, 7, 5, 7, 6] 36 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel

end SignedH9D08
