import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555756 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 5] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_555856 : enumTryValSigned 8 40 2 [5, 5, 5, 8, 5] 28 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55667568 : enumTryValSigned 8 40 0 [5, 5, 6, 6, 7, 5, 6] 46 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5575758 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 5] 40 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575856 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 8, 5] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557659 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 5] 28 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56666667 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 6, 6, 6] 52 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5676666 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 6] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_57668 : enumTryValSigned 8 40 3 [5, 7, 6, 6] 18 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_666669 : enumTryValSigned 8 40 2 [6, 6, 6, 6, 6] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel

end SignedH9D08
