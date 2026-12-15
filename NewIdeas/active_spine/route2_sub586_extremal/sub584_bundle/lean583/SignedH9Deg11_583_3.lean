import SignedH9Deg11_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D11_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55555556558 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 5, 6, 5, 5] 92 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_55555556566 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 5, 6, 5, 6] 90 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_55555556569 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 5, 6, 5, 6] 90 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_5555555658 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 5, 6, 5] 82 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_55555557 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 5, 5] 60 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_5555556556 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 5] 80 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_5555556567 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 6] 78 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_55555655556 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 6, 5, 5, 5, 5] 92 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_55555655558 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 6, 5, 5, 5, 5] 92 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_5555565559 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 6, 5, 5, 5] 80 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_55555658 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 6, 5] 58 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_56 : enumTryValSigned 11 100 9 [5] 0 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 9) = true := by decide +kernel

end SignedH9D11_583
