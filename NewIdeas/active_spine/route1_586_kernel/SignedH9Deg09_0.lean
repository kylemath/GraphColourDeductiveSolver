import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

private theorem pruned_ok :
    enumTryValSigned 9 60 3 [5, 5, 6, 5, 5] 32 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true ∧
    enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 5] 40 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true ∧
    enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 5, 6] 50 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true ∧
    enumTryValSigned 9 60 0 [5, 5, 6, 6, 6, 6, 5, 5] 56 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true ∧
    enumTryValSigned 9 60 3 [5, 5, 7, 5, 5] 28 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true ∧
    enumTryValSigned 9 60 3 [5, 5, 7, 5, 5] 28 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true ∧
    enumTryValSigned 9 60 0 [5, 5, 7, 5, 5, 7, 5, 5] 56 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true ∧
    enumTryValSigned 9 60 0 [5, 5, 7, 5, 5, 7, 5, 5] 56 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true ∧
    enumTryValSigned 9 60 5 [5, 6, 5] 12 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true ∧
    enumTryValSigned 9 60 3 [5, 6, 5, 6, 5] 32 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true ∧
    enumTryValSigned 9 60 0 [5, 6, 5, 6, 6, 6, 6, 5] 56 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true ∧
    enumTryValSigned 9 60 0 [5, 6, 5, 6, 6, 6, 6, 6] 54 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true ∧
    enumTryValSigned 9 60 3 [5, 6, 5, 7, 5] 30 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true ∧
    enumTryValSigned 9 60 4 [5, 6, 6, 5] 20 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true ∧
    enumTryValSigned 9 60 3 [5, 6, 6, 5, 6] 28 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true ∧
    enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 5] 48 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true ∧
    enumTryValSigned 9 60 0 [5, 6, 6, 5, 6, 6, 6, 6] 54 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true ∧
    enumTryValSigned 9 60 3 [5, 6, 6, 6, 5] 28 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true ∧
    enumTryValSigned 9 60 2 [5, 6, 6, 6, 5, 6] 36 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true ∧
    enumTryValSigned 9 60 1 [5, 6, 6, 6, 5, 6, 6] 46 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true ∧
    enumTryValSigned 9 60 8 [] 0 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8) = true ∧
    enumTryValSigned 9 60 8 [] 0 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8) = true ∧
    enumTryValSigned 9 60 8 [] 0 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8) = true := by decide +kernel

theorem ok_556555 : enumTryValSigned 9 60 3 [5, 5, 6, 5, 5] 32 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := pruned_ok.1
theorem ok_5566555 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 5] 40 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := pruned_ok.2.1
theorem ok_55665565 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 5, 6] 50 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := pruned_ok.2.2.1
theorem ok_556666555 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 6, 6, 5, 5] 56 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := pruned_ok.2.2.2.1
theorem ok_557555 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 5] 28 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := pruned_ok.2.2.2.2.1
theorem ok_557556 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 5] 28 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := pruned_ok.2.2.2.2.2.1
theorem ok_557557555 : enumTryValSigned 9 60 0 [5, 5, 7, 5, 5, 7, 5, 5] 56 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := pruned_ok.2.2.2.2.2.2.1
theorem ok_557557556 : enumTryValSigned 9 60 0 [5, 5, 7, 5, 5, 7, 5, 5] 56 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := pruned_ok.2.2.2.2.2.2.2.1
theorem ok_5655 : enumTryValSigned 9 60 5 [5, 6, 5] 12 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := pruned_ok.2.2.2.2.2.2.2.2.1
theorem ok_565655 : enumTryValSigned 9 60 3 [5, 6, 5, 6, 5] 32 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.1
theorem ok_565666655 : enumTryValSigned 9 60 0 [5, 6, 5, 6, 6, 6, 6, 5] 56 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.1
theorem ok_565666665 : enumTryValSigned 9 60 0 [5, 6, 5, 6, 6, 6, 6, 6] 54 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_565755 : enumTryValSigned 9 60 3 [5, 6, 5, 7, 5] 30 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56655 : enumTryValSigned 9 60 4 [5, 6, 6, 5] 20 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_566565 : enumTryValSigned 9 60 3 [5, 6, 6, 5, 6] 28 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56656655 : enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 5] 48 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_566566665 : enumTryValSigned 9 60 0 [5, 6, 6, 5, 6, 6, 6, 6] 54 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_566655 : enumTryValSigned 9 60 3 [5, 6, 6, 6, 5] 28 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5666565 : enumTryValSigned 9 60 2 [5, 6, 6, 6, 5, 6] 36 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56665665 : enumTryValSigned 9 60 1 [5, 6, 6, 6, 5, 6, 6] 46 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_7 : enumTryValSigned 9 60 8 [] 0 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_8 : enumTryValSigned 9 60 8 [] 0 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_9 : enumTryValSigned 9 60 8 [] 0 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 8) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem ok_5555769 : enumTryValSigned 9 60 2 [5, 5, 5, 5, 7, 6] 42 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555655 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 5] 34 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555666666 : enumTryValSigned 9 60 0 [5, 5, 5, 6, 6, 6, 6, 6] 56 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55566669 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 6, 6, 6] 48 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_555676 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 7] 28 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5566567 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 6] 38 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566668 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 6] 36 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55756667 : enumTryValSigned 9 60 1 [5, 5, 7, 5, 6, 6, 6] 44 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_565666667 : enumTryValSigned 9 60 0 [5, 6, 5, 6, 6, 6, 6, 6] 54 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_56666667 : enumTryValSigned 9 60 1 [5, 6, 6, 6, 6, 6, 6] 42 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel

end SignedH9D09
