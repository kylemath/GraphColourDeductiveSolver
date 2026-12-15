import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55565555 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 5] 56 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555665555 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 5, 5] 64 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5556655565 : enumTryValSigned 10 80 0 [5, 5, 5, 6, 6, 5, 5, 5, 6] 74 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_556555 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 5] 32 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5655 : enumTryValSigned 10 80 6 [5, 6, 5] 12 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_565655 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 5] 32 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_565656655 : enumTryValSigned 10 80 1 [5, 6, 5, 6, 5, 6, 6, 5] 60 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5656655 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 6, 5] 40 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_56655 : enumTryValSigned 10 80 5 [5, 6, 6, 5] 20 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_566565 : enumTryValSigned 10 80 4 [5, 6, 6, 5, 6] 28 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_6 : enumTryValSigned 10 80 9 [] 0 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 9) = true := by decide +kernel
theorem ok_7 : enumTryValSigned 10 80 9 [] 0 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 9) = true := by decide +kernel
theorem ok_8 : enumTryValSigned 10 80 9 [] 0 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 9) = true := by decide +kernel
theorem ok_9 : enumTryValSigned 10 80 9 [] 0 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 9) = true := by decide +kernel

theorem ok_5555556666 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 5, 6, 6, 6] 76 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5555575658 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 7, 5, 6, 5] 74 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_55556578 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 6, 5, 7] 52 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555655569 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 5, 6] 66 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555665667 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 6, 6] 60 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5557559 : enumTryValSigned 10 80 3 [5, 5, 5, 7, 5, 5] 40 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555758 : enumTryValSigned 10 80 4 [5, 5, 5, 7, 5] 32 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5565567 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 5, 6] 42 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565568 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 5, 6] 42 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556565659 : enumTryValSigned 10 80 1 [5, 5, 6, 5, 6, 5, 6, 5] 62 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55657567 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 7, 5, 6] 46 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55665658 : enumTryValSigned 10 80 2 [5, 5, 6, 6, 5, 6, 5] 50 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel

end SignedH9D10_583
