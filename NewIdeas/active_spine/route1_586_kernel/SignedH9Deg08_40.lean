import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_556577 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 7] 30 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5565858 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 8, 5] 38 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566768 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 6] 38 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5567556 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 5] 38 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5576577 : enumTryValSigned 8 40 1 [5, 5, 7, 6, 5, 7] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55768 : enumTryValSigned 8 40 3 [5, 5, 7, 6] 20 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_566758 : enumTryValSigned 8 40 2 [5, 6, 6, 7, 5] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5676676 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 7] 30 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_576667 : enumTryValSigned 8 40 2 [5, 7, 6, 6, 6] 28 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel

end SignedH9D08
