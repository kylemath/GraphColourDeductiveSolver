import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555667 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 6] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_555768 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 6] 32 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55588 : enumTryValSigned 8 40 3 [5, 5, 5, 8] 20 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5565855 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 8, 5] 38 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566759 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 5] 40 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556776 : enumTryValSigned 8 40 2 [5, 5, 6, 7, 7] 26 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5575857 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 8, 5] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5665669 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 6, 6] 44 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56667659 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 5] 46 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5667567 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 5, 6] 36 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel

end SignedH9D08
