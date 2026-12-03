import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5556568 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 5, 6] 42 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5556665 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 6, 6] 40 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55579 : enumTryValSigned 9 60 4 [5, 5, 5, 7] 20 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55665667 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 6, 6] 48 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556666668 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 6, 6, 6, 6] 52 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_556668 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 6] 28 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_556757 : enumTryValSigned 9 60 3 [5, 5, 6, 7, 5] 26 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5656667 : enumTryValSigned 9 60 2 [5, 6, 5, 6, 6, 6] 38 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5656669 : enumTryValSigned 9 60 2 [5, 6, 5, 6, 6, 6] 38 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_56665666 : enumTryValSigned 9 60 1 [5, 6, 6, 6, 5, 6, 6] 46 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_566667 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 6] 26 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel

end SignedH9D09
