import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555667 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 6, 6] 44 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5555677 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 6, 7] 40 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555678 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 7] 28 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5565655 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 6, 5] 42 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556566667 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 6, 6, 6, 6] 56 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5565667 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 6, 6] 40 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55665568 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 5, 6] 50 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5566577 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 7] 36 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556759 : enumTryValSigned 9 60 3 [5, 5, 6, 7, 5] 26 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5577 : enumTryValSigned 9 60 5 [5, 5, 7] 8 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_56656656 : enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 5] 48 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel

end SignedH9D09
