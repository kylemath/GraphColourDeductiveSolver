import SignedH9Deg11_583_0
import SignedH9Deg11_583_1
import SignedH9Deg11_583_2
import SignedH9Deg11_583_3
import SignedH9Deg11_583_4
import SignedH9Deg11_583_5
import SignedH9Deg11_583_6
import SignedH9Deg11_583_7

namespace SignedH9D11_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_dp : checkDegSignedDP 11 outPos outNegClq posTbl negTbl embs = true := by
  change enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 11 [] 0 = true
  have h_5555555655 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1 [5, 5, 5, 5, 5, 5, 5, 6, 5, 5] 92 = true :=
    enumDegSignedDPAux_of_vals ok_55555556555 ok_55555556556 ok_55555556557 ok_55555556558 ok_55555556559
  have h_5555555656 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1 [5, 5, 5, 5, 5, 5, 5, 6, 5, 6] 90 = true :=
    enumDegSignedDPAux_of_vals ok_55555556565 ok_55555556566 ok_55555556567 ok_55555556568 ok_55555556569
  have h_555555565 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2 [5, 5, 5, 5, 5, 5, 5, 6, 5] 82 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555555655) (enumTryValSigned_of_cont h_5555555656) ok_5555555657 ok_5555555658 ok_5555555659
  have h_55555556 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3 [5, 5, 5, 5, 5, 5, 5, 6] 70 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555555565) ok_555555566 ok_555555567 ok_555555568 ok_555555569
  have h_5555555 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4 [5, 5, 5, 5, 5, 5, 5] 60 = true :=
    enumDegSignedDPAux_of_vals ok_55555555 (enumTryValSigned_of_cont h_55555556) ok_55555557 ok_55555558 ok_55555559
  have h_5555556555 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 5, 5] 92 = true :=
    enumDegSignedDPAux_of_vals ok_55555565555 ok_55555565556 ok_55555565557 ok_55555565558 ok_55555565559
  have h_555555655 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2 [5, 5, 5, 5, 5, 5, 6, 5, 5] 80 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555556555) ok_5555556556 ok_5555556557 ok_5555556558 ok_5555556559
  have h_555555656 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2 [5, 5, 5, 5, 5, 5, 6, 5, 6] 78 = true :=
    enumDegSignedDPAux_of_vals ok_5555556565 ok_5555556566 ok_5555556567 ok_5555556568 ok_5555556569
  have h_55555565 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3 [5, 5, 5, 5, 5, 5, 6, 5] 70 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555555655) (enumTryValSigned_of_cont h_555555656) ok_555555657 ok_555555658 ok_555555659
  have h_5555556 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4 [5, 5, 5, 5, 5, 5, 6] 58 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55555565) ok_55555566 ok_55555567 ok_55555568 ok_55555569
  have h_555555 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5 [5, 5, 5, 5, 5, 5] 48 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555555) (enumTryValSigned_of_cont h_5555556) ok_5555557 ok_5555558 ok_5555559
  have h_5555565555 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1 [5, 5, 5, 5, 5, 6, 5, 5, 5, 5] 92 = true :=
    enumDegSignedDPAux_of_vals ok_55555655555 ok_55555655556 ok_55555655557 ok_55555655558 ok_55555655559
  have h_555556555 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2 [5, 5, 5, 5, 5, 6, 5, 5, 5] 80 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555565555) ok_5555565556 ok_5555565557 ok_5555565558 ok_5555565559
  have h_55555655 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3 [5, 5, 5, 5, 5, 6, 5, 5] 68 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555556555) ok_555556556 ok_555556557 ok_555556558 ok_555556559
  have h_5555565 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4 [5, 5, 5, 5, 5, 6, 5] 58 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55555655) ok_55555656 ok_55555657 ok_55555658 ok_55555659
  have h_555556 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5 [5, 5, 5, 5, 5, 6] 46 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555565) ok_5555566 ok_5555567 ok_5555568 ok_5555569
  have h_55555 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6 [5, 5, 5, 5, 5] 36 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555555) (enumTryValSigned_of_cont h_555556) ok_555557 ok_555558 ok_555559
  have h_5555655 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4 [5, 5, 5, 5, 6, 5, 5] 56 = true :=
    enumDegSignedDPAux_of_vals ok_55556555 ok_55556556 ok_55556557 ok_55556558 ok_55556559
  have h_5555656 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4 [5, 5, 5, 5, 6, 5, 6] 54 = true :=
    enumDegSignedDPAux_of_vals ok_55556565 ok_55556566 ok_55556567 ok_55556568 ok_55556569
  have h_555565 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5 [5, 5, 5, 5, 6, 5] 46 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555655) (enumTryValSigned_of_cont h_5555656) ok_5555657 ok_5555658 ok_5555659
  have h_55556 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6 [5, 5, 5, 5, 6] 34 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555565) ok_555566 ok_555567 ok_555568 ok_555569
  have h_5555 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 7 [5, 5, 5, 5] 24 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55555) (enumTryValSigned_of_cont h_55556) ok_55557 ok_55558 ok_55559
  have h_555655 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5 [5, 5, 5, 6, 5, 5] 44 = true :=
    enumDegSignedDPAux_of_vals ok_5556555 ok_5556556 ok_5556557 ok_5556558 ok_5556559
  have h_555656 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5 [5, 5, 5, 6, 5, 6] 42 = true :=
    enumDegSignedDPAux_of_vals ok_5556565 ok_5556566 ok_5556567 ok_5556568 ok_5556569
  have h_55565 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6 [5, 5, 5, 6, 5] 34 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555655) (enumTryValSigned_of_cont h_555656) ok_555657 ok_555658 ok_555659
  have h_5556 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 7 [5, 5, 5, 6] 22 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55565) ok_55566 ok_55567 ok_55568 ok_55569
  have h_555 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 8 [5, 5, 5] 12 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555) (enumTryValSigned_of_cont h_5556) ok_5557 ok_5558 ok_5559
  have h_5565 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 7 [5, 5, 6, 5] 22 = true :=
    enumDegSignedDPAux_of_vals ok_55655 ok_55656 ok_55657 ok_55658 ok_55659
  have h_556 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 8 [5, 5, 6] 10 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5565) ok_5566 ok_5567 ok_5568 ok_5569
  have h_55 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 9 [5, 5] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555) (enumTryValSigned_of_cont h_556) ok_557 ok_558 ok_559
  have h_5 : enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 10 [5] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55) ok_56 ok_57 ok_58 ok_59
  exact enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5) ok_6 ok_7 ok_8 ok_9

end SignedH9D11_583
