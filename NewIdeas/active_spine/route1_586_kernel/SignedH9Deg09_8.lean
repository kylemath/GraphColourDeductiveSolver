import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555575 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 5, 7] 44 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55565668 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 5, 6, 6] 52 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_555677 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 7] 28 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_556556668 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 5, 6, 6, 6] 60 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_556559 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 5] 32 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55656665 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 6, 6, 6] 48 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55665757 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 7, 5] 48 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55665769 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 7, 6] 46 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55666658 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 5] 46 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_565756 : enumTryValSigned 9 60 3 [5, 6, 5, 7, 5] 30 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5665669 : enumTryValSigned 9 60 2 [5, 6, 6, 5, 6, 6] 38 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_56667 : enumTryValSigned 9 60 4 [5, 6, 6, 6] 18 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel

end SignedH9D09
