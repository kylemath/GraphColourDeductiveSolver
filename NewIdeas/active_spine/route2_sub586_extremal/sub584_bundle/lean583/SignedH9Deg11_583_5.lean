import SignedH9Deg11_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D11_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555555566 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 5, 5, 6] 70 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_55555558 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 5, 5] 60 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_5555557 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 5, 5] 48 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_55555655559 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 6, 5, 5, 5, 5] 92 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_5555566 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 5, 6] 46 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_555557 : enumTryValSigned 11 100 5 [5, 5, 5, 5, 5] 36 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_55556557 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 6, 5, 5] 56 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_5556558 : enumTryValSigned 11 100 4 [5, 5, 5, 6, 5, 5] 44 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_5557 : enumTryValSigned 11 100 7 [5, 5, 5] 12 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 7) = true := by decide +kernel
theorem ok_55657 : enumTryValSigned 11 100 6 [5, 5, 6, 5] 22 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel

end SignedH9D11_583
