import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55559 : enumTryValSigned 8 40 3 [5, 5, 5, 5] 24 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_555765 : enumTryValSigned 8 40 2 [5, 5, 5, 7, 6] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55667567 : enumTryValSigned 8 40 0 [5, 5, 6, 6, 7, 5, 6] 46 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_556679 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 7] 28 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556758 : enumTryValSigned 8 40 2 [5, 5, 6, 7, 5] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5575777 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 7] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5665667 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 6, 6] 44 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5667577 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 5, 7] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56679 : enumTryValSigned 8 40 3 [5, 6, 6, 7] 18 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_6668 : enumTryValSigned 8 40 4 [6, 6, 6] 10 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel

end SignedH9D08
