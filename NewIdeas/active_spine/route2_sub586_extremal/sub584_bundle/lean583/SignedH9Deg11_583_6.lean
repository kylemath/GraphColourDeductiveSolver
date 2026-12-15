import SignedH9Deg11_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D11_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55555555 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 5, 5] 60 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_55555556567 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 5, 6, 5, 6] 90 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_555555568 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 5, 5, 6] 70 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_55555565557 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 6, 5, 5, 5] 92 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_555555657 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 5, 6, 5] 70 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_55555566 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 5, 6] 58 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_5555567 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 5, 6] 46 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_55556559 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 6, 5, 5] 56 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_55558 : enumTryValSigned 11 100 6 [5, 5, 5, 5] 24 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel
theorem ok_5556555 : enumTryValSigned 11 100 4 [5, 5, 5, 6, 5, 5] 44 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_555658 : enumTryValSigned 11 100 5 [5, 5, 5, 6, 5] 34 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_55656 : enumTryValSigned 11 100 6 [5, 5, 6, 5] 22 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel

end SignedH9D11_583
