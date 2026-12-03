import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5556665 : enumTryValSigned 8 40 1 [5, 5, 5, 6, 6, 6] 44 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5567566 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 6] 36 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5576669 : enumTryValSigned 8 40 1 [5, 5, 7, 6, 6, 6] 36 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_566577 : enumTryValSigned 8 40 2 [5, 6, 6, 5, 7] 30 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56675767 : enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 6] 46 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_56757667 : enumTryValSigned 8 40 0 [5, 6, 7, 5, 7, 6, 6] 42 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5675767 : enumTryValSigned 8 40 1 [5, 6, 7, 5, 7, 6] 36 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56766759 : enumTryValSigned 8 40 0 [5, 6, 7, 6, 6, 7, 5] 42 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5679 : enumTryValSigned 8 40 4 [5, 6, 7] 8 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_578 : enumTryValSigned 8 40 5 [5, 7] 0 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true := by decide +kernel

end SignedH9D08
