import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555668 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 6] 32 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5557569 : enumTryValSigned 9 60 2 [5, 5, 5, 7, 5, 6] 38 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565668 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 6, 6] 40 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565757 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 5] 40 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565766 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 6] 38 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55667 : enumTryValSigned 9 60 4 [5, 5, 6, 6] 20 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_556757 : enumTryValSigned 9 60 3 [5, 5, 6, 7, 5] 26 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55678 : enumTryValSigned 9 60 4 [5, 5, 6, 7] 16 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5575576 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 5, 7] 36 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5575665 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 6, 6] 36 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_56568 : enumTryValSigned 9 60 4 [5, 6, 5, 6] 20 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5658 : enumTryValSigned 9 60 5 [5, 6, 5] 12 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_56656666 : enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 6] 46 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_566658 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 5] 28 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_56668 : enumTryValSigned 9 60 4 [5, 6, 6, 6] 18 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel

end SignedH9D09_583
