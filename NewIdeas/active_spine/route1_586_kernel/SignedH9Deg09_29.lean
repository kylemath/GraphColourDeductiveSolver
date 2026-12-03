import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_556567 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 6] 30 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55657569 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 7, 5, 6] 46 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556658 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 5] 30 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5566667 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 6] 36 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55678 : enumTryValSigned 9 60 4 [5, 5, 6, 7] 16 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55755759 : enumTryValSigned 9 60 1 [5, 5, 7, 5, 5, 7, 5] 48 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_565668 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 6] 30 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_565677 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 7] 26 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56577 : enumTryValSigned 9 60 4 [5, 6, 5, 7] 18 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5666665 : enumTryValSigned 9 60 2 [5, 6, 6, 6, 6, 6] 34 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_567 : enumTryValSigned 9 60 6 [5, 6] 0 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6) = true := by decide +kernel

end SignedH9D09
