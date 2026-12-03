import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555757 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 7, 5] 44 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555579 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 7] 32 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_556556666 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 5, 6, 6, 6] 60 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_556556669 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 5, 6, 6, 6] 60 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_556566669 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 6, 6, 6, 6] 56 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_556666669 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 6, 6, 6, 6] 52 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55677 : enumTryValSigned 9 60 4 [5, 5, 6, 7] 16 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5575758 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 7, 5] 36 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_565667 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 6] 30 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56569 : enumTryValSigned 9 60 4 [5, 6, 5, 6] 20 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_566665 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 6] 26 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel

end SignedH9D09
