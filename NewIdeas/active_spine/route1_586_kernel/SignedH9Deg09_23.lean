import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55555769 : enumTryValSigned 9 60 1 [5, 5, 5, 5, 5, 7, 6] 54 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5555755 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 7, 5] 44 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55565766 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 5, 7, 6] 50 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_555668 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 6] 32 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555675 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 7] 28 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5565665 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 6, 6] 40 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565669 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 6, 6] 40 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5569 : enumTryValSigned 9 60 5 [5, 5, 6] 10 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_5575669 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 6, 6] 36 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_557578 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 7] 24 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_565666669 : enumTryValSigned 9 60 0 [5, 6, 5, 6, 6, 6, 6, 6] 54 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_566657 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 5] 28 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel

end SignedH9D09
