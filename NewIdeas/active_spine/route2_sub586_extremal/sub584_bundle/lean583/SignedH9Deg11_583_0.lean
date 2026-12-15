import SignedH9Deg11_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D11_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_6 : enumTryValSigned 11 100 10 [] 0 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 10) = true := by decide +kernel
theorem ok_7 : enumTryValSigned 11 100 10 [] 0 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 10) = true := by decide +kernel
theorem ok_8 : enumTryValSigned 11 100 10 [] 0 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 10) = true := by decide +kernel
theorem ok_9 : enumTryValSigned 11 100 10 [] 0 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 10) = true := by decide +kernel

theorem ok_55555556555 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 5, 6, 5, 5] 92 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_55555556556 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 5, 6, 5, 5] 92 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_55555556559 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 5, 6, 5, 5] 92 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_55555556565 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 5, 6, 5, 6] 90 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_55555556568 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 5, 6, 5, 6] 90 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_555555569 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 5, 5, 6] 70 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_55555559 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 5, 5] 60 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_55555565555 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 6, 5, 5, 5] 92 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_55555565556 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 6, 5, 5, 5] 92 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_5555556568 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 6] 78 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_5555556569 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 6] 78 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_555555658 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 5, 6, 5] 70 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_555555659 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 5, 6, 5] 70 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_55555569 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 5, 6] 58 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_5555559 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 5, 5] 48 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_55555655555 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 6, 5, 5, 5, 5] 92 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_5555565556 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 6, 5, 5, 5] 80 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_55555659 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 6, 5] 58 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_5555569 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 5, 6] 46 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_555559 : enumTryValSigned 11 100 5 [5, 5, 5, 5, 5] 36 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_55556568 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 6, 5, 6] 54 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_55556569 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 6, 5, 6] 54 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_5555659 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 6, 5] 46 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_555569 : enumTryValSigned 11 100 5 [5, 5, 5, 5, 6] 34 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_55559 : enumTryValSigned 11 100 6 [5, 5, 5, 5] 24 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel
theorem ok_5556559 : enumTryValSigned 11 100 4 [5, 5, 5, 6, 5, 5] 44 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_5556566 : enumTryValSigned 11 100 4 [5, 5, 5, 6, 5, 6] 42 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_5556568 : enumTryValSigned 11 100 4 [5, 5, 5, 6, 5, 6] 42 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_5556569 : enumTryValSigned 11 100 4 [5, 5, 5, 6, 5, 6] 42 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_555659 : enumTryValSigned 11 100 5 [5, 5, 5, 6, 5] 34 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_55567 : enumTryValSigned 11 100 6 [5, 5, 5, 6] 22 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel
theorem ok_55568 : enumTryValSigned 11 100 6 [5, 5, 5, 6] 22 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel
theorem ok_55569 : enumTryValSigned 11 100 6 [5, 5, 5, 6] 22 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel
theorem ok_5558 : enumTryValSigned 11 100 7 [5, 5, 5] 12 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 7) = true := by decide +kernel
theorem ok_5559 : enumTryValSigned 11 100 7 [5, 5, 5] 12 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 7) = true := by decide +kernel
theorem ok_55659 : enumTryValSigned 11 100 6 [5, 5, 6, 5] 22 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel
theorem ok_5566 : enumTryValSigned 11 100 7 [5, 5, 6] 10 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 7) = true := by decide +kernel
theorem ok_5567 : enumTryValSigned 11 100 7 [5, 5, 6] 10 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 7) = true := by decide +kernel
theorem ok_5568 : enumTryValSigned 11 100 7 [5, 5, 6] 10 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 7) = true := by decide +kernel
theorem ok_5569 : enumTryValSigned 11 100 7 [5, 5, 6] 10 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 7) = true := by decide +kernel
theorem ok_558 : enumTryValSigned 11 100 8 [5, 5] 0 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 8) = true := by decide +kernel
theorem ok_559 : enumTryValSigned 11 100 8 [5, 5] 0 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 8) = true := by decide +kernel
theorem ok_57 : enumTryValSigned 11 100 9 [5] 0 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 9) = true := by decide +kernel
theorem ok_58 : enumTryValSigned 11 100 9 [5] 0 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 9) = true := by decide +kernel
theorem ok_59 : enumTryValSigned 11 100 9 [5] 0 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 9) = true := by decide +kernel

end SignedH9D11_583
