import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

private theorem pruned_ok :
    enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 5] 38 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true ∧
    enumTryValSigned 8 40 4 [5, 6, 5] 14 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true ∧
    enumTryValSigned 8 40 3 [5, 6, 6, 5] 24 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true ∧
    enumTryValSigned 8 40 2 [5, 6, 6, 5, 6] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true ∧
    enumTryValSigned 8 40 1 [5, 6, 6, 5, 7, 5] 44 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true ∧
    enumTryValSigned 8 40 0 [5, 6, 6, 6, 6, 6, 6] 52 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true ∧
    enumTryValSigned 8 40 1 [5, 6, 6, 6, 7, 5] 40 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true ∧
    enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 5] 46 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true ∧
    enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 6] 44 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true ∧
    enumTryValSigned 8 40 2 [5, 6, 6, 7, 5] 30 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true ∧
    enumTryValSigned 8 40 1 [5, 6, 6, 7, 5, 6] 36 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true ∧
    enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 5] 48 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true ∧
    enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 6] 46 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true ∧
    enumTryValSigned 8 40 3 [5, 6, 7, 5] 20 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true ∧
    enumTryValSigned 8 40 2 [5, 6, 7, 5, 6] 26 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true ∧
    enumTryValSigned 8 40 2 [5, 6, 7, 5, 6] 26 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true ∧
    enumTryValSigned 8 40 0 [5, 6, 7, 5, 7, 6, 5] 44 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true ∧
    enumTryValSigned 8 40 0 [5, 6, 7, 5, 7, 6, 6] 42 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true ∧
    enumTryValSigned 8 40 2 [5, 6, 7, 6, 5] 26 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true ∧
    enumTryValSigned 8 40 0 [5, 6, 7, 6, 6, 7, 5] 42 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true ∧
    enumTryValSigned 8 40 2 [5, 6, 7, 7, 5] 24 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true ∧
    enumTryValSigned 8 40 4 [5, 7, 5] 14 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true ∧
    enumTryValSigned 8 40 4 [5, 7, 5] 14 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true ∧
    enumTryValSigned 8 40 2 [5, 7, 5, 7, 5] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true ∧
    enumTryValSigned 8 40 2 [5, 7, 5, 7, 5] 32 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true ∧
    enumTryValSigned 8 40 0 [5, 7, 5, 7, 5, 7, 5] 50 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true ∧
    enumTryValSigned 8 40 0 [5, 7, 5, 7, 5, 7, 5] 50 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true ∧
    enumTryValSigned 8 40 0 [5, 7, 5, 7, 6, 6, 6] 46 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true ∧
    enumTryValSigned 8 40 0 [5, 7, 5, 7, 6, 6, 6] 46 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true ∧
    enumTryValSigned 8 40 6 [6] 0 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 6) = true ∧
    enumTryValSigned 8 40 5 [6, 6] 0 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true ∧
    enumTryValSigned 8 40 4 [6, 6, 6] 10 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true ∧
    enumTryValSigned 8 40 3 [6, 6, 6, 6] 20 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true ∧
    enumTryValSigned 8 40 2 [6, 6, 6, 6, 6] 30 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true ∧
    enumTryValSigned 8 40 1 [6, 6, 6, 6, 6, 6] 40 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true ∧
    enumTryValSigned 8 40 0 [6, 6, 6, 6, 6, 6, 6] 50 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true ∧
    enumTryValSigned 8 40 7 [] 0 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 7) = true ∧
    enumTryValSigned 8 40 7 [] 0 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 7) = true ∧
    enumTryValSigned 8 40 7 [] 0 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 7) = true := by decide +kernel

theorem ok_5567555 : enumTryValSigned 8 40 1 [5, 5, 6, 7, 5, 5] 38 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := pruned_ok.1
theorem ok_5655 : enumTryValSigned 8 40 4 [5, 6, 5] 14 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := pruned_ok.2.1
theorem ok_56655 : enumTryValSigned 8 40 3 [5, 6, 6, 5] 24 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := pruned_ok.2.2.1
theorem ok_566565 : enumTryValSigned 8 40 2 [5, 6, 6, 5, 6] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := pruned_ok.2.2.2.1
theorem ok_5665755 : enumTryValSigned 8 40 1 [5, 6, 6, 5, 7, 5] 44 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := pruned_ok.2.2.2.2.1
theorem ok_56666665 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 6, 6, 6] 52 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := pruned_ok.2.2.2.2.2.1
theorem ok_5666755 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 7, 5] 40 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := pruned_ok.2.2.2.2.2.2.1
theorem ok_56667655 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 5] 46 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := pruned_ok.2.2.2.2.2.2.2.1
theorem ok_56667665 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 6] 44 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := pruned_ok.2.2.2.2.2.2.2.2.1
theorem ok_566755 : enumTryValSigned 8 40 2 [5, 6, 6, 7, 5] 30 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.1
theorem ok_5667565 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 5, 6] 36 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56675755 : enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 5] 48 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56675765 : enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 6] 46 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56755 : enumTryValSigned 8 40 3 [5, 6, 7, 5] 20 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_567565 : enumTryValSigned 8 40 2 [5, 6, 7, 5, 6] 26 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_567566 : enumTryValSigned 8 40 2 [5, 6, 7, 5, 6] 26 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56757655 : enumTryValSigned 8 40 0 [5, 6, 7, 5, 7, 6, 5] 44 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56757665 : enumTryValSigned 8 40 0 [5, 6, 7, 5, 7, 6, 6] 42 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_567655 : enumTryValSigned 8 40 2 [5, 6, 7, 6, 5] 26 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_56766755 : enumTryValSigned 8 40 0 [5, 6, 7, 6, 6, 7, 5] 42 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_567755 : enumTryValSigned 8 40 2 [5, 6, 7, 7, 5] 24 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5755 : enumTryValSigned 8 40 4 [5, 7, 5] 14 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_5756 : enumTryValSigned 8 40 4 [5, 7, 5] 14 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_575755 : enumTryValSigned 8 40 2 [5, 7, 5, 7, 5] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_575756 : enumTryValSigned 8 40 2 [5, 7, 5, 7, 5] 32 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_57575755 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 5, 7, 5] 50 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_57575756 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 5, 7, 5] 50 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_57576665 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 6, 6, 6] 46 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_57576666 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 6, 6, 6] 46 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_65 : enumTryValSigned 8 40 6 [6] 0 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 6) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_665 : enumTryValSigned 8 40 5 [6, 6] 0 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_6665 : enumTryValSigned 8 40 4 [6, 6, 6] 10 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_66665 : enumTryValSigned 8 40 3 [6, 6, 6, 6] 20 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_666665 : enumTryValSigned 8 40 2 [6, 6, 6, 6, 6] 30 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_6666665 : enumTryValSigned 8 40 1 [6, 6, 6, 6, 6, 6] 40 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_66666665 : enumTryValSigned 8 40 0 [6, 6, 6, 6, 6, 6, 6] 50 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_7 : enumTryValSigned 8 40 7 [] 0 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_8 : enumTryValSigned 8 40 7 [] 0 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok_9 : enumTryValSigned 8 40 7 [] 0 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 7) = true := pruned_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem ok_55757757 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 7, 5] 42 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_55759 : enumTryValSigned 8 40 3 [5, 5, 7, 5] 22 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_55766669 : enumTryValSigned 8 40 0 [5, 5, 7, 6, 6, 6, 6] 46 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5666669 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 6] 42 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5666678 : enumTryValSigned 8 40 1 [5, 6, 6, 6, 6, 7] 38 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5667669 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 6, 6] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56758 : enumTryValSigned 8 40 3 [5, 6, 7, 5] 20 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel

end SignedH9D08
