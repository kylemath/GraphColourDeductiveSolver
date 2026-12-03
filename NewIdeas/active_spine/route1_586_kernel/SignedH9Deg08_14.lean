import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55587 : enumTryValSigned 8 40 3 [5, 5, 5, 8] 20 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_556656 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 5] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5567669 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 6, 6] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5665668 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 6, 6] 44 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5665756 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 7, 5] 44 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5666667 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 6] 42 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56675766 : enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 6] 46 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5667665 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 6, 6] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_575759 : enumTryValSigned 8 40 2 [5, 7, 5, 7, 5] 32 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_577 : enumTryValSigned 8 40 5 [5, 7] 0 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true := by decide +kernel
theorem ok_66669 : enumTryValSigned 8 40 3 [6, 6, 6, 6] 20 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel

end SignedH9D08
