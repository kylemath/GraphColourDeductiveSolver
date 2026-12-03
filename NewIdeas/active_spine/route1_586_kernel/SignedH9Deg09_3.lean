import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555675 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 6, 7] 40 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555577 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 7] 32 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555667 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 6] 32 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5557568 : enumTryValSigned 9 60 2 [5, 5, 5, 7, 5, 6] 38 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565658 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 6, 5] 42 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55665768 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 7, 6] 46 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5566658 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 5] 38 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55666668 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 6] 44 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556678 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 7] 24 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_557557557 : enumTryValSigned 9 60 0 [5, 5, 7, 5, 5, 7, 5, 5] 56 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_565669 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 6] 30 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56656657 : enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 5] 48 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel

end SignedH9D09
