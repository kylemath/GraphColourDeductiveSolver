import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55566665 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 6, 6, 6] 48 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5557567 : enumTryValSigned 9 60 2 [5, 5, 5, 7, 5, 6] 38 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565568 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 5, 6] 42 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55656668 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 6, 6, 6] 48 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5565758 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 5] 40 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566655 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 5] 38 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5575757 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 7, 5] 36 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_565666658 : enumTryValSigned 9 60 0 [5, 6, 5, 6, 6, 6, 6, 5] 56 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_56578 : enumTryValSigned 9 60 4 [5, 6, 5, 7] 18 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5666568 : enumTryValSigned 9 60 2 [5, 6, 6, 6, 5, 6] 36 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5666569 : enumTryValSigned 9 60 2 [5, 6, 6, 6, 5, 6] 36 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_568 : enumTryValSigned 9 60 6 [5, 6] 0 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 6) = true := by decide +kernel

end SignedH9D09
