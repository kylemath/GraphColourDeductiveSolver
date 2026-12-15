import SignedH9Deg07_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_557667 : enumTryValSigned 7 20 1 [5, 5, 7, 6, 6] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_55769 : enumTryValSigned 7 20 2 [5, 5, 7, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_5589 : enumTryValSigned 7 20 3 [5, 5, 8] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true := by decide +kernel
theorem ok_56665 : enumTryValSigned 7 20 2 [5, 6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_5667666 : enumTryValSigned 7 20 0 [5, 6, 6, 7, 6, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5667756 : enumTryValSigned 7 20 0 [5, 6, 6, 7, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_567665 : enumTryValSigned 7 20 1 [5, 6, 7, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_5676666 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 6, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5676679 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 6, 7] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5676756 : enumTryValSigned 7 20 0 [5, 6, 7, 6, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5677656 : enumTryValSigned 7 20 0 [5, 6, 7, 7, 6, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5677666 : enumTryValSigned 7 20 0 [5, 6, 7, 7, 6, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5677756 : enumTryValSigned 7 20 0 [5, 6, 7, 7, 7, 5] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5677758 : enumTryValSigned 7 20 0 [5, 6, 7, 7, 7, 5] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_575765 : enumTryValSigned 7 20 1 [5, 7, 5, 7, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_5757757 : enumTryValSigned 7 20 0 [5, 7, 5, 7, 7, 5] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_575776 : enumTryValSigned 7 20 1 [5, 7, 5, 7, 7] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_5765 : enumTryValSigned 7 20 3 [5, 7, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true := by decide +kernel
theorem ok_57665 : enumTryValSigned 7 20 2 [5, 7, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_576665 : enumTryValSigned 7 20 1 [5, 7, 6, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_5766667 : enumTryValSigned 7 20 0 [5, 7, 6, 6, 6, 6] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5767757 : enumTryValSigned 7 20 0 [5, 7, 6, 7, 7, 5] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_5769 : enumTryValSigned 7 20 3 [5, 7, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3) = true := by decide +kernel
theorem ok_5775857 : enumTryValSigned 7 20 0 [5, 7, 7, 5, 8, 5] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_57765 : enumTryValSigned 7 20 2 [5, 7, 7, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_577665 : enumTryValSigned 7 20 1 [5, 7, 7, 6, 6] 0 5 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_66668 : enumTryValSigned 7 20 2 [6, 6, 6, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_6667666 : enumTryValSigned 7 20 0 [6, 6, 6, 7, 6, 6] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_6676676 : enumTryValSigned 7 20 0 [6, 6, 7, 6, 6, 7] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel

end SignedH9D07_583
