import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_556668 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 6] 32 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556759 : enumTryValSigned 8 40 2 [5, 5, 6, 7, 5] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55696 : enumTryValSigned 8 40 3 [5, 5, 6, 9] 18 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_55697 : enumTryValSigned 8 40 3 [5, 5, 6, 9] 18 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5575769 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 6] 38 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557678 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 7] 22 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_565768 : enumTryValSigned 8 40 2 [5, 6, 5, 7, 6] 32 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56667657 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 5] 46 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_56757669 : enumTryValSigned 8 40 0 [5, 6, 7, 5, 7, 6, 6] 42 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_66666666 : enumTryValSigned 8 40 0 [6, 6, 6, 6, 6, 6, 6] 50 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel

end SignedH9D08
