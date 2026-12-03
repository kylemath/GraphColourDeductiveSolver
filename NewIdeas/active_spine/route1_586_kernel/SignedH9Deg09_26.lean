import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555567 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 6] 46 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5555568 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 6] 46 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565769 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 6] 38 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566558 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 5] 40 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55665665 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 6, 6] 48 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556656669 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 5, 6, 6, 6] 56 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_556666667 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 6, 6, 6, 6] 52 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55755756 : enumTryValSigned 9 60 1 [5, 5, 7, 5, 5, 7, 5] 48 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55756666 : enumTryValSigned 9 60 1 [5, 5, 7, 5, 6, 6, 6] 44 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_557577 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 7] 24 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56665669 : enumTryValSigned 9 60 1 [5, 6, 6, 6, 5, 6, 6] 46 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel

end SignedH9D09
