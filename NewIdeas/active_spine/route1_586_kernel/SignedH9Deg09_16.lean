import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55565765 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 5, 7, 6] 50 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_555755 : enumTryValSigned 9 60 3 [5, 5, 5, 7, 5] 32 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5565565 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 5, 6] 42 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565577 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 5, 7] 40 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565656 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 6, 5] 42 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55665669 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 6, 6] 48 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55666657 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 5] 46 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55679 : enumTryValSigned 9 60 4 [5, 5, 6, 7] 16 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55755757 : enumTryValSigned 9 60 1 [5, 5, 7, 5, 5, 7, 5] 48 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_565658 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 5] 32 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5666567 : enumTryValSigned 9 60 2 [5, 6, 6, 6, 5, 6] 36 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel

end SignedH9D09
