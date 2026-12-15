import SignedH9Deg11_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D11_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555555657 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 5, 6, 5] 82 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_555555567 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 5, 5, 6] 70 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_55555567 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 5, 6] 58 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_55555568 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 5, 6] 58 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_555556556 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 6, 5, 5] 68 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_55555656 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 6, 5] 58 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_555558 : enumTryValSigned 11 100 5 [5, 5, 5, 5, 5] 36 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_55556566 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 6, 5, 6] 54 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_5555657 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 6, 5] 46 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_55566 : enumTryValSigned 11 100 6 [5, 5, 5, 6] 22 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel
theorem ok_55658 : enumTryValSigned 11 100 6 [5, 5, 6, 5] 22 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel

end SignedH9D11_583
