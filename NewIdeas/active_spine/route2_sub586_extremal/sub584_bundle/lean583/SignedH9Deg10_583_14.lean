import SignedH9Deg10_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_5555556665 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 5, 6, 6, 6] 76 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_555555669 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 5, 6, 6] 68 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55555579 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 7] 56 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555559 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 5] 48 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55555665 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 6, 6] 56 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555566655 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 6, 6, 6, 5] 74 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5555566656 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 6, 6, 6, 5] 74 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5555566665 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 6, 6, 6, 6] 72 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5555566668 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 6, 6, 6, 6] 72 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5555575655 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 7, 5, 6, 5] 74 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5555575656 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 7, 5, 6, 5] 74 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_555557568 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 7, 5, 6] 62 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555557569 : enumTryValSigned 10 80 1 [5, 5, 5, 5, 5, 7, 5, 6] 62 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5555579 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 7] 44 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555559 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 5] 36 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55556665 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 6, 6, 6] 52 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55556669 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 6, 6, 6] 52 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555759 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 7, 5] 44 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555579 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 7] 32 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55559 : enumTryValSigned 10 80 5 [5, 5, 5, 5] 24 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_5556555665 : enumTryValSigned 10 80 0 [5, 5, 5, 6, 5, 5, 5, 6, 6] 76 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5556555666 : enumTryValSigned 10 80 0 [5, 5, 5, 6, 5, 5, 5, 6, 6] 76 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_555655567 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 5, 6] 66 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555655568 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 5, 6] 66 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55565559 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 5] 56 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55565655 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 6, 5] 54 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555656567 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 6, 5, 6] 62 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_5556579 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 7] 40 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555665558 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 5, 5] 64 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555665559 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 5, 5] 64 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555665668 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 6, 6] 60 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_555665669 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 6, 5, 6, 6] 60 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55566569 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 5, 6] 50 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55566659 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 6, 5] 50 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5556667 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 6] 40 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556669 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 6] 40 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555667 : enumTryValSigned 10 80 4 [5, 5, 5, 6, 6] 32 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_555669 : enumTryValSigned 10 80 4 [5, 5, 5, 6, 6] 32 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5557556 : enumTryValSigned 10 80 3 [5, 5, 5, 7, 5, 5] 40 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555759 : enumTryValSigned 10 80 4 [5, 5, 5, 7, 5] 32 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55578 : enumTryValSigned 10 80 5 [5, 5, 5, 7] 20 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55579 : enumTryValSigned 10 80 5 [5, 5, 5, 7] 20 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_5559 : enumTryValSigned 10 80 6 [5, 5, 5] 12 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_55655669 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 5, 6, 6] 52 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5565569 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 5, 6] 42 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556559 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 5] 32 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5565656565 : enumTryValSigned 10 80 0 [5, 5, 6, 5, 6, 5, 6, 5, 6] 70 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_55656669 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 6, 6, 6] 48 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5565669 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 6] 40 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55657565 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 7, 5, 6] 46 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55657566 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 7, 5, 6] 46 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55657569 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 7, 5, 6] 46 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5565759 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 7, 5] 40 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556579 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 7] 28 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55665655 : enumTryValSigned 10 80 2 [5, 5, 6, 6, 5, 6, 5] 50 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55665659 : enumTryValSigned 10 80 2 [5, 5, 6, 6, 5, 6, 5] 50 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_556656655 : enumTryValSigned 10 80 1 [5, 5, 6, 6, 5, 6, 6, 5] 58 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_556656659 : enumTryValSigned 10 80 1 [5, 5, 6, 6, 5, 6, 6, 5] 58 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55665668 : enumTryValSigned 10 80 2 [5, 5, 6, 6, 5, 6, 6] 48 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55665669 : enumTryValSigned 10 80 2 [5, 5, 6, 6, 5, 6, 6] 48 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5566567 : enumTryValSigned 10 80 3 [5, 5, 6, 6, 5, 6] 38 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5566569 : enumTryValSigned 10 80 3 [5, 5, 6, 6, 5, 6] 38 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556659 : enumTryValSigned 10 80 4 [5, 5, 6, 6, 5] 30 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_556668 : enumTryValSigned 10 80 4 [5, 5, 6, 6, 6] 28 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_556669 : enumTryValSigned 10 80 4 [5, 5, 6, 6, 6] 28 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55668 : enumTryValSigned 10 80 5 [5, 5, 6, 6] 20 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55669 : enumTryValSigned 10 80 5 [5, 5, 6, 6] 20 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_5569 : enumTryValSigned 10 80 6 [5, 5, 6] 10 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_559 : enumTryValSigned 10 80 7 [5, 5] 0 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7) = true := by decide +kernel
theorem ok_565656659 : enumTryValSigned 10 80 1 [5, 6, 5, 6, 5, 6, 6, 5] 60 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_56565668 : enumTryValSigned 10 80 2 [5, 6, 5, 6, 5, 6, 6] 50 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_56565669 : enumTryValSigned 10 80 2 [5, 6, 5, 6, 5, 6, 6] 50 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5656568 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 5, 6] 40 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5656569 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 5, 6] 40 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_565659 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 5] 32 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_56566568 : enumTryValSigned 10 80 2 [5, 6, 5, 6, 6, 5, 6] 48 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_56566569 : enumTryValSigned 10 80 2 [5, 6, 5, 6, 6, 5, 6] 48 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5656659 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 6, 5] 40 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_565668 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 6] 30 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_565669 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 6] 30 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_56568 : enumTryValSigned 10 80 5 [5, 6, 5, 6] 20 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_56569 : enumTryValSigned 10 80 5 [5, 6, 5, 6] 20 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_5658 : enumTryValSigned 10 80 6 [5, 6, 5] 12 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_5659 : enumTryValSigned 10 80 6 [5, 6, 5] 12 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_5665667 : enumTryValSigned 10 80 3 [5, 6, 6, 5, 6, 6] 38 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5665668 : enumTryValSigned 10 80 3 [5, 6, 6, 5, 6, 6] 38 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5665669 : enumTryValSigned 10 80 3 [5, 6, 6, 5, 6, 6] 38 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_566568 : enumTryValSigned 10 80 4 [5, 6, 6, 5, 6] 28 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_566569 : enumTryValSigned 10 80 4 [5, 6, 6, 5, 6] 28 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_56658 : enumTryValSigned 10 80 5 [5, 6, 6, 5] 20 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_56659 : enumTryValSigned 10 80 5 [5, 6, 6, 5] 20 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_5667 : enumTryValSigned 10 80 6 [5, 6, 6] 10 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_5668 : enumTryValSigned 10 80 6 [5, 6, 6] 10 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_5669 : enumTryValSigned 10 80 6 [5, 6, 6] 10 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_567 : enumTryValSigned 10 80 7 [5, 6] 0 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7) = true := by decide +kernel
theorem ok_568 : enumTryValSigned 10 80 7 [5, 6] 0 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7) = true := by decide +kernel
theorem ok_569 : enumTryValSigned 10 80 7 [5, 6] 0 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7) = true := by decide +kernel
theorem ok_57 : enumTryValSigned 10 80 8 [5] 0 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 8) = true := by decide +kernel
theorem ok_58 : enumTryValSigned 10 80 8 [5] 0 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 8) = true := by decide +kernel
theorem ok_59 : enumTryValSigned 10 80 8 [5] 0 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 8) = true := by decide +kernel

end SignedH9D10_583
