import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555758 : enumTryValSigned 9 60 3 [5, 5, 5, 7, 5] 32 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55656669 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 6, 6, 6] 48 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5565668 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 6, 6] 40 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565766 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 6] 38 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55665758 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 7, 5] 48 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5566579 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 7] 36 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5575576 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 5, 7] 36 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55758 : enumTryValSigned 9 60 4 [5, 5, 7, 5] 20 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_565758 : enumTryValSigned 9 60 3 [5, 6, 5, 7, 5] 30 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56666665 : enumTryValSigned 9 60 1 [5, 6, 6, 6, 6, 6, 6] 42 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_56666666 : enumTryValSigned 9 60 1 [5, 6, 6, 6, 6, 6, 6] 42 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel

end SignedH9D09
