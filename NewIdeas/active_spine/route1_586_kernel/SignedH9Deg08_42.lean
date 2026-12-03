import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55555 : enumTryValSigned 8 40 3 [5, 5, 5, 5] 24 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_55565 : enumTryValSigned 8 40 3 [5, 5, 5, 6] 22 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5565665 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 6, 6] 44 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55667569 : enumTryValSigned 8 40 0 [5, 5, 6, 6, 7, 5, 6] 46 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_557665 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 6] 26 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5665766 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 7, 6] 42 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56666668 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 6, 6, 6] 52 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5667666 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 6, 6] 34 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_567656 : enumTryValSigned 8 40 2 [5, 6, 7, 6, 5] 26 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_568 : enumTryValSigned 8 40 5 [5, 6] 0 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true := by decide +kernel

end SignedH9D08
