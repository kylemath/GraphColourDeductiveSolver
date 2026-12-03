import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555666 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 6, 6] 44 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5555678 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 6, 7] 40 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5555758 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 7, 5] 44 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5555768 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 7, 6] 42 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55566668 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 6, 6, 6] 48 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55576 : enumTryValSigned 9 60 4 [5, 5, 5, 7] 20 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55657567 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 7, 5, 6] 46 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55658 : enumTryValSigned 9 60 4 [5, 5, 6, 5] 22 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5566659 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 5] 38 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556676 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 7] 24 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_556677 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 7] 24 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel

end SignedH9D09
