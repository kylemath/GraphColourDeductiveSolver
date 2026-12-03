import SignedH9Deg07Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55779 : enumTryValSigned 7 20 2 [5, 5, 7, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_56567 : enumTryValSigned 7 20 2 [5, 6, 5, 6] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_56576 : enumTryValSigned 7 20 2 [5, 6, 5, 7] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_56656 : enumTryValSigned 7 20 2 [5, 6, 6, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_5667757 : enumTryValSigned 7 20 0 [5, 6, 6, 7, 7, 5] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5667759 : enumTryValSigned 7 20 0 [5, 6, 6, 7, 7, 5] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_567669 : enumTryValSigned 7 20 1 [5, 6, 7, 6, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_5766768 : enumTryValSigned 7 20 0 [5, 7, 6, 6, 7, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_57679 : enumTryValSigned 7 20 2 [5, 7, 6, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel

end SignedH9D07
