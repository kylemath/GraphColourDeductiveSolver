import SignedH9Deg08_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555677 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 7] 30 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5565766 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 7, 6] 42 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575667 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 6, 6] 40 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575769 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 6] 38 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575777 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 7] 34 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575779 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 7, 7] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_565766 : enumTryValSigned 8 40 2 [5, 6, 5, 7, 6] 32 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5665669 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 6, 6] 44 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566569 : enumTryValSigned 8 40 2 [5, 6, 6, 5, 6] 32 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5666665 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 6] 42 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566758 : enumTryValSigned 8 40 2 [5, 6, 6, 7, 5] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_577 : enumTryValSigned 8 40 5 [5, 7] 0 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true := by decide +kernel

end SignedH9D08_583
