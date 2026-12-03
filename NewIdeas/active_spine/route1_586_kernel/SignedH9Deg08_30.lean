import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555568 : enumTryValSigned 8 40 2 [5, 5, 5, 5, 6] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5567557 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 5] 38 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575755 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 5] 40 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55766668 : enumTryValSigned 8 40 0 [5, 5, 7, 6, 6, 6, 6] 46 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5576667 : enumTryValSigned 8 40 1 [5, 5, 7, 6, 6, 6] 36 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_557679 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 7] 22 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5666675 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 7] 38 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5666768 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 7, 6] 38 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5667569 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 5, 6] 36 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_567658 : enumTryValSigned 8 40 2 [5, 6, 7, 6, 5] 26 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel

end SignedH9D08
