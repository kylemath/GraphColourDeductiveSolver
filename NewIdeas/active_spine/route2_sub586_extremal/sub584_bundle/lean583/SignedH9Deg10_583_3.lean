import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55555567 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 6] 58 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55555569 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 6] 58 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555566667 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 6, 6, 6, 6] 72 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_555556667 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 6, 6, 6] 64 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55556576 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 6, 5, 7] 52 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555576 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 7] 32 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_555655756 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 7, 5] 64 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55565659 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 6, 5] 54 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5556566 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 6] 42 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555657555 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 7, 5, 5] 60 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55566559 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 5, 5] 52 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55566567 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 5, 6] 50 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5565565 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 5, 6] 42 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565655 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 5] 42 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565656568 : enumTryValSigned 10 80 0 [5, 5, 6, 5, 6, 5, 6, 5, 6] 70 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_556569 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 6] 30 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55657568 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 7, 5, 6] 46 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_556666 : enumTryValSigned 10 80 4 [5, 5, 6, 6, 6] 28 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel

end SignedH9D10_583
