import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5556579 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 5, 7] 40 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55566669 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 6, 6, 6] 48 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5557565 : enumTryValSigned 9 60 2 [5, 5, 5, 7, 5, 6] 38 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5558 : enumTryValSigned 9 60 5 [5, 5, 5] 12 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_5565568 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 5, 6] 42 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565667 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 6, 6] 40 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565758 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 5] 40 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5575578 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 5, 7] 36 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5575666 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 6, 6] 36 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5576 : enumTryValSigned 9 60 5 [5, 5, 7] 8 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_5656669 : enumTryValSigned 9 60 2 [5, 6, 5, 6, 6, 6] 38 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_56567 : enumTryValSigned 9 60 4 [5, 6, 5, 6] 20 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_56656665 : enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 6] 46 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_56656668 : enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 6] 46 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5665669 : enumTryValSigned 9 60 2 [5, 6, 6, 5, 6, 6] 38 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5666667 : enumTryValSigned 9 60 2 [5, 6, 6, 6, 6, 6] 34 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel

end SignedH9D09_583
