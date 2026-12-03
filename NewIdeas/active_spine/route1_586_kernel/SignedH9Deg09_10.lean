import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55555768 : enumTryValSigned 9 60 1 [5, 5, 5, 5, 5, 7, 6] 54 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55566667 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 6, 6, 6] 48 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55655665 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 5, 6, 6] 52 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55655669 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 5, 6, 6] 52 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55665566 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 5, 6] 50 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55665567 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 5, 6] 50 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55666656 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 5] 46 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55666669 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 6] 44 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5575659 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 6, 5] 38 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_56656665 : enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 6] 46 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_56656667 : enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 6] 46 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_56658 : enumTryValSigned 9 60 4 [5, 6, 6, 5] 20 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel

end SignedH9D09
