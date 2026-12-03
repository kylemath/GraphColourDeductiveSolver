import SignedH9Deg12_0
import SignedH9Deg12_1
import SignedH9Deg12_2
import SignedH9Deg12_3

namespace SignedH9D12
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_dp : checkDegSignedDP 12 outPos outNegClq posTbl negTbl embs = true := by
  change enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 12 [] 0 = true
  have h_55555555555 : enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 1 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 108 = true :=
    enumDegSignedDPAux_of_vals ok_555555555555 ok_555555555556 ok_555555555557 ok_555555555558 ok_555555555559
  have h_5555555555 : enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 2 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 96 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55555555555) ok_55555555556 ok_55555555557 ok_55555555558 ok_55555555559
  have h_555555555 : enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 3 [5, 5, 5, 5, 5, 5, 5, 5, 5] 84 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555555555) ok_5555555556 ok_5555555557 ok_5555555558 ok_5555555559
  have h_55555555 : enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 4 [5, 5, 5, 5, 5, 5, 5, 5] 72 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555555555) ok_555555556 ok_555555557 ok_555555558 ok_555555559
  have h_5555555 : enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 5 [5, 5, 5, 5, 5, 5, 5] 60 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55555555) ok_55555556 ok_55555557 ok_55555558 ok_55555559
  have h_555555 : enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 6 [5, 5, 5, 5, 5, 5] 48 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555555) ok_5555556 ok_5555557 ok_5555558 ok_5555559
  have h_55555 : enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 7 [5, 5, 5, 5, 5] 36 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555555) ok_555556 ok_555557 ok_555558 ok_555559
  have h_5555 : enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 8 [5, 5, 5, 5] 24 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55555) ok_55556 ok_55557 ok_55558 ok_55559
  have h_555 : enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 9 [5, 5, 5] 12 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555) ok_5556 ok_5557 ok_5558 ok_5559
  have h_55 : enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 10 [5, 5] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555) ok_556 ok_557 ok_558 ok_559
  have h_5 : enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 11 [5] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55) ok_56 ok_57 ok_58 ok_59
  exact enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5) ok_6 ok_7 ok_8 ok_9

#print axioms outPos_ok
#print axioms posTbl_ok
#print axioms ok_embs
#print axioms ok_dp
end SignedH9D12
