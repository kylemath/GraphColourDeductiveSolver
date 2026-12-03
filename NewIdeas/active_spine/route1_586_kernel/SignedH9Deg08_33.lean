import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55568 : enumTryValSigned 8 40 3 [5, 5, 5, 6] 22 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_55577 : enumTryValSigned 8 40 3 [5, 5, 5, 7] 20 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_556586 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 8] 30 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5566767 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 6] 38 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_556778 : enumTryValSigned 8 40 2 [5, 5, 6, 7, 7] 26 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55679 : enumTryValSigned 8 40 3 [5, 5, 6, 7] 18 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_557568 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 6] 28 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56757659 : enumTryValSigned 8 40 0 [5, 6, 7, 5, 7, 6, 5] 44 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5675768 : enumTryValSigned 8 40 1 [5, 6, 7, 5, 7, 6] 36 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5757576 : enumTryValSigned 8 40 1 [5, 7, 5, 7, 5, 7] 36 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel

end SignedH9D08
