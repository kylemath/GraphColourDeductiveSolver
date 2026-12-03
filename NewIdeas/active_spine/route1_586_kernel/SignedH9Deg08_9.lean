import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_556658 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 5] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55668 : enumTryValSigned 8 40 3 [5, 5, 6, 6] 22 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_55687 : enumTryValSigned 8 40 3 [5, 5, 6, 8] 18 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_55699 : enumTryValSigned 8 40 3 [5, 5, 6, 9] 18 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_55757758 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 7, 5] 42 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_56666666 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 6, 6, 6] 52 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_56667667 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 6] 44 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5676677 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 7] 30 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5757578 : enumTryValSigned 8 40 1 [5, 7, 5, 7, 5, 7] 36 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_576669 : enumTryValSigned 8 40 2 [5, 7, 6, 6, 6] 28 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel

end SignedH9D08
