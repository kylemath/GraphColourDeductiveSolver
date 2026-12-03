import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5565669 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 6, 6] 44 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55657668 : enumTryValSigned 8 40 0 [5, 5, 6, 5, 7, 6, 6] 48 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5566676 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 7] 38 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566755 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 7, 5] 40 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5567579 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 7] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575757 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 5] 40 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575858 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 8, 5] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566759 : enumTryValSigned 8 40 2 [5, 6, 6, 7, 5] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56766758 : enumTryValSigned 8 40 0 [5, 6, 7, 6, 6, 7, 5] 42 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_567679 : enumTryValSigned 8 40 2 [5, 6, 7, 6, 7] 20 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel

end SignedH9D08
