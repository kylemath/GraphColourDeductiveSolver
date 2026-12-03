import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555677 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 7] 30 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_555855 : enumTryValSigned 8 40 2 [5, 5, 5, 8, 5] 28 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5665758 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 7, 5] 44 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56658 : enumTryValSigned 8 40 3 [5, 6, 6, 5] 24 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5666665 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 6] 42 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566677 : enumTryValSigned 8 40 2 [5, 6, 6, 6, 7] 28 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_567669 : enumTryValSigned 8 40 2 [5, 6, 7, 6, 6] 24 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_567676 : enumTryValSigned 8 40 2 [5, 6, 7, 6, 7] 20 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5757668 : enumTryValSigned 8 40 1 [5, 7, 5, 7, 6, 6] 36 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5769 : enumTryValSigned 8 40 4 [5, 7, 6] 12 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel

end SignedH9D08
