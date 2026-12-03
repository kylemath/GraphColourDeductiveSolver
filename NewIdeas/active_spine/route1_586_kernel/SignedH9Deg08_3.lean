import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5566769 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 6] 38 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5567569 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 6] 36 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556775 : enumTryValSigned 8 40 2 [5, 5, 6, 7, 7] 26 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5575765 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 6] 38 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56575 : enumTryValSigned 8 40 3 [5, 6, 5, 7] 20 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_56667668 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 6] 44 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_567756 : enumTryValSigned 8 40 2 [5, 6, 7, 7, 5] 24 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_57575757 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 5, 7, 5] 50 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel

end SignedH9D08
