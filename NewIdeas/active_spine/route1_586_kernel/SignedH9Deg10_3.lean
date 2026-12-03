import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555556665 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 5, 6, 6, 6] 76 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_55555576 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 7] 56 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55555579 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 5, 5, 7] 56 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555559 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 5] 48 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555566665 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 6, 6, 6, 6] 72 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_5555579 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 5, 7] 44 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555559 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 5] 36 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55556668 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 6, 6, 6] 52 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55556669 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 6, 6, 6] 52 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5555757 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 7, 5] 44 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5555759 : enumTryValSigned 10 80 3 [5, 5, 5, 5, 7, 5] 44 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555579 : enumTryValSigned 10 80 4 [5, 5, 5, 5, 7] 32 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55559 : enumTryValSigned 10 80 5 [5, 5, 5, 5] 24 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55565559 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 5] 56 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55565565 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 5, 6] 54 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_555655665 : enumTryValSigned 10 80 1 [5, 5, 5, 6, 5, 5, 6, 6] 64 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 1) = true := by decide +kernel
theorem ok_55565656 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 6, 5] 54 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55565758 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 5, 7, 5] 52 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5556579 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 5, 7] 40 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55566569 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 5, 6] 50 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5556666 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 6] 40 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556669 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 6] 40 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_555759 : enumTryValSigned 10 80 4 [5, 5, 5, 7, 5] 32 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55578 : enumTryValSigned 10 80 5 [5, 5, 5, 7] 20 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55579 : enumTryValSigned 10 80 5 [5, 5, 5, 7] 20 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_5558 : enumTryValSigned 10 80 6 [5, 5, 5] 12 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_5559 : enumTryValSigned 10 80 6 [5, 5, 5] 12 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_55655669 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 5, 6, 6] 52 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_556559 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 5] 32 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5565669 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 6] 40 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5565759 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 7, 5] 40 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556579 : enumTryValSigned 10 80 4 [5, 5, 6, 5, 7] 28 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55665667 : enumTryValSigned 10 80 2 [5, 5, 6, 6, 5, 6, 6] 48 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55665668 : enumTryValSigned 10 80 2 [5, 5, 6, 6, 5, 6, 6] 48 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55665669 : enumTryValSigned 10 80 2 [5, 5, 6, 6, 5, 6, 6] 48 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5566567 : enumTryValSigned 10 80 3 [5, 5, 6, 6, 5, 6] 38 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5566569 : enumTryValSigned 10 80 3 [5, 5, 6, 6, 5, 6] 38 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_556659 : enumTryValSigned 10 80 4 [5, 5, 6, 6, 5] 30 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_55668 : enumTryValSigned 10 80 5 [5, 5, 6, 6] 20 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_55669 : enumTryValSigned 10 80 5 [5, 5, 6, 6] 20 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_5569 : enumTryValSigned 10 80 6 [5, 5, 6] 10 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_559 : enumTryValSigned 10 80 7 [5, 5] 0 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7) = true := by decide +kernel
theorem ok_56565668 : enumTryValSigned 10 80 2 [5, 6, 5, 6, 5, 6, 6] 50 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_56565669 : enumTryValSigned 10 80 2 [5, 6, 5, 6, 5, 6, 6] 50 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5656568 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 5, 6] 40 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5656569 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 5, 6] 40 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_565658 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 5] 32 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_565659 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 5] 32 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_5656659 : enumTryValSigned 10 80 3 [5, 6, 5, 6, 6, 5] 40 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_565666 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 6] 30 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_565668 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 6] 30 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_565669 : enumTryValSigned 10 80 4 [5, 6, 5, 6, 6] 30 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 4) = true := by decide +kernel
theorem ok_56568 : enumTryValSigned 10 80 5 [5, 6, 5, 6] 20 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_56569 : enumTryValSigned 10 80 5 [5, 6, 5, 6] 20 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_5658 : enumTryValSigned 10 80 6 [5, 6, 5] 12 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_5659 : enumTryValSigned 10 80 6 [5, 6, 5] 12 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_5667 : enumTryValSigned 10 80 6 [5, 6, 6] 10 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_5668 : enumTryValSigned 10 80 6 [5, 6, 6] 10 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_5669 : enumTryValSigned 10 80 6 [5, 6, 6] 10 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel
theorem ok_567 : enumTryValSigned 10 80 7 [5, 6] 0 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7) = true := by decide +kernel
theorem ok_568 : enumTryValSigned 10 80 7 [5, 6] 0 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7) = true := by decide +kernel
theorem ok_569 : enumTryValSigned 10 80 7 [5, 6] 0 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7) = true := by decide +kernel
theorem ok_57 : enumTryValSigned 10 80 8 [5] 0 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 8) = true := by decide +kernel
theorem ok_58 : enumTryValSigned 10 80 8 [5] 0 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 8) = true := by decide +kernel
theorem ok_59 : enumTryValSigned 10 80 8 [5] 0 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 8) = true := by decide +kernel

end SignedH9D10
