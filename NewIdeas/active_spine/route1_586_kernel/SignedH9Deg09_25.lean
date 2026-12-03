import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555765 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 7, 6] 42 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5556575 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 5, 7] 40 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5556578 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 5, 7] 40 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555757 : enumTryValSigned 9 60 3 [5, 5, 5, 7, 5] 32 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55657568 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 7, 5, 6] 46 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5565768 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 6] 38 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566557 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 5] 40 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556656668 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 5, 6, 6, 6] 56 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_556659 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 5] 30 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55666667 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 6] 44 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55669 : enumTryValSigned 9 60 4 [5, 5, 6, 6] 20 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel

end SignedH9D09
