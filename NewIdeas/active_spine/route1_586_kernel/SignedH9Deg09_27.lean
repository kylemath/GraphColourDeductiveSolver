import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55565665 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 5, 6, 6] 52 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55578 : enumTryValSigned 9 60 4 [5, 5, 5, 7] 20 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5565575 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 5, 7] 40 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565659 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 6, 5] 42 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556566668 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 6, 6, 6, 6] 56 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55665766 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 7, 6] 46 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556666559 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 6, 6, 5, 5] 56 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55668 : enumTryValSigned 9 60 4 [5, 5, 6, 6] 20 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_565656 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 5] 32 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_565665 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 6] 30 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56656669 : enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 6] 46 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel

end SignedH9D09
