import H9Deg09_0
import H9Deg09_1
import H9Deg09_2
import H9Deg09_3
import H9Deg09_4
import H9Deg09_5
import H9Deg09_6
import H9Deg09_7
import H9Deg09_8
import H9Deg09_9

namespace H9D09
open DampedB2Core H9CircularDP

theorem ok_dp : checkDegDP 9 outR inB embs = true := by
  change enumDegDPAux 9 outR inBClq embReqs 30 9 [] 0 = true
  have h_55555 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 5, 5] 18 = true :=
    enumDegDPAux_of_vals ok_555555 ok_555556 ok_555557 ok_555558 ok_555559
  have h_55556 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 5, 6] 17 = true :=
    enumDegDPAux_of_vals ok_555565 ok_555566 ok_555567 ok_555568 ok_555569
  have h_55557 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 5, 7] 16 = true :=
    enumDegDPAux_of_vals ok_555575 ok_555576 ok_555577 ok_555578 ok_555579
  have h_5555 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 5, 5] 12 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55555) (enumTryVal_of_cont h_55556) (enumTryVal_of_cont h_55557) ok_55558 ok_55559
  have h_55565 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 6, 5] 17 = true :=
    enumDegDPAux_of_vals ok_555655 ok_555656 ok_555657 ok_555658 ok_555659
  have h_55566 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 6, 6] 16 = true :=
    enumDegDPAux_of_vals ok_555665 ok_555666 ok_555667 ok_555668 ok_555669
  have h_55567 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 6, 7] 14 = true :=
    enumDegDPAux_of_vals ok_555675 ok_555676 ok_555677 ok_555678 ok_555679
  have h_5556 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 5, 6] 11 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55565) (enumTryVal_of_cont h_55566) (enumTryVal_of_cont h_55567) ok_55568 ok_55569
  have h_55575 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 7, 5] 16 = true :=
    enumDegDPAux_of_vals ok_555755 ok_555756 ok_555757 ok_555758 ok_555759
  have h_55576 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 7, 6] 15 = true :=
    enumDegDPAux_of_vals ok_555765 ok_555766 ok_555767 ok_555768 ok_555769
  have h_5557 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 5, 7] 10 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55575) (enumTryVal_of_cont h_55576) ok_55577 ok_55578 ok_55579
  have h_55585 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 5, 8, 5] 14 = true :=
    enumDegDPAux_of_vals ok_555855 ok_555856 ok_555857 ok_555858 ok_555859
  have h_5558 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 5, 8] 10 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55585) ok_55586 ok_55587 ok_55588 ok_55589
  have h_555 : enumDegDPAux 9 outR inBClq embReqs 30 6 [5, 5, 5] 6 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5555) (enumTryVal_of_cont h_5556) (enumTryVal_of_cont h_5557) (enumTryVal_of_cont h_5558) ok_5559
  have h_55655 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 5, 5] 16 = true :=
    enumDegDPAux_of_vals ok_556555 ok_556556 ok_556557 ok_556558 ok_556559
  have h_55656 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 5, 6] 15 = true :=
    enumDegDPAux_of_vals ok_556565 ok_556566 ok_556567 ok_556568 ok_556569
  have h_55657 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 5, 7] 14 = true :=
    enumDegDPAux_of_vals ok_556575 ok_556576 ok_556577 ok_556578 ok_556579
  have h_55658 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 5, 8] 14 = true :=
    enumDegDPAux_of_vals ok_556585 ok_556586 ok_556587 ok_556588 ok_556589
  have h_55659 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 5, 9] 14 = true :=
    enumDegDPAux_of_vals ok_556595 ok_556596 ok_556597 ok_556598 ok_556599
  have h_5565 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 6, 5] 11 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55655) (enumTryVal_of_cont h_55656) (enumTryVal_of_cont h_55657) (enumTryVal_of_cont h_55658) (enumTryVal_of_cont h_55659)
  have h_55665 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 6, 5] 15 = true :=
    enumDegDPAux_of_vals ok_556655 ok_556656 ok_556657 ok_556658 ok_556659
  have h_55666 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 6, 6] 14 = true :=
    enumDegDPAux_of_vals ok_556665 ok_556666 ok_556667 ok_556668 ok_556669
  have h_55667 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 6, 7] 12 = true :=
    enumDegDPAux_of_vals ok_556675 ok_556676 ok_556677 ok_556678 ok_556679
  have h_5566 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 6, 6] 10 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55665) (enumTryVal_of_cont h_55666) (enumTryVal_of_cont h_55667) ok_55668 ok_55669
  have h_55675 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 7, 5] 13 = true :=
    enumDegDPAux_of_vals ok_556755 ok_556756 ok_556757 ok_556758 ok_556759
  have h_55676 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 6, 7, 6] 12 = true :=
    enumDegDPAux_of_vals ok_556765 ok_556766 ok_556767 ok_556768 ok_556769
  have h_5567 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 6, 7] 8 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55675) (enumTryVal_of_cont h_55676) ok_55677 ok_55678 ok_55679
  have h_556 : enumDegDPAux 9 outR inBClq embReqs 30 6 [5, 5, 6] 5 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5565) (enumTryVal_of_cont h_5566) (enumTryVal_of_cont h_5567) ok_5568 ok_5569
  have h_55756 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 7, 5, 6] 13 = true :=
    enumDegDPAux_of_vals ok_557565 ok_557566 ok_557567 ok_557568 ok_557569
  have h_55757 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 7, 5, 7] 12 = true :=
    enumDegDPAux_of_vals ok_557575 ok_557576 ok_557577 ok_557578 ok_557579
  have h_5575 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 7, 5] 10 = true :=
    enumDegDPAux_of_vals ok_55755 (enumTryVal_of_cont h_55756) (enumTryVal_of_cont h_55757) ok_55758 ok_55759
  have h_55765 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 5, 7, 6, 5] 12 = true :=
    enumDegDPAux_of_vals ok_557655 ok_557656 ok_557657 ok_557658 ok_557659
  have h_5576 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 5, 7, 6] 9 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55765) ok_55766 ok_55767 ok_55768 ok_55769
  have h_557 : enumDegDPAux 9 outR inBClq embReqs 30 6 [5, 5, 7] 4 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5575) (enumTryVal_of_cont h_5576) ok_5577 ok_5578 ok_5579
  have h_55 : enumDegDPAux 9 outR inBClq embReqs 30 7 [5, 5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555) (enumTryVal_of_cont h_556) (enumTryVal_of_cont h_557) ok_558 ok_559
  have h_56565 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 5, 6, 5] 16 = true :=
    enumDegDPAux_of_vals ok_565655 ok_565656 ok_565657 ok_565658 ok_565659
  have h_56566 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 5, 6, 6] 15 = true :=
    enumDegDPAux_of_vals ok_565665 ok_565666 ok_565667 ok_565668 ok_565669
  have h_56567 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 5, 6, 7] 13 = true :=
    enumDegDPAux_of_vals ok_565675 ok_565676 ok_565677 ok_565678 ok_565679
  have h_5656 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 6, 5, 6] 10 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_56565) (enumTryVal_of_cont h_56566) (enumTryVal_of_cont h_56567) ok_56568 ok_56569
  have h_56575 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 5, 7, 5] 15 = true :=
    enumDegDPAux_of_vals ok_565755 ok_565756 ok_565757 ok_565758 ok_565759
  have h_5657 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 6, 5, 7] 9 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_56575) ok_56576 ok_56577 ok_56578 ok_56579
  have h_565 : enumDegDPAux 9 outR inBClq embReqs 30 6 [5, 6, 5] 6 = true :=
    enumDegDPAux_of_vals ok_5655 (enumTryVal_of_cont h_5656) (enumTryVal_of_cont h_5657) ok_5658 ok_5659
  have h_56656 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 6, 5, 6] 14 = true :=
    enumDegDPAux_of_vals ok_566565 ok_566566 ok_566567 ok_566568 ok_566569
  have h_5665 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 6, 6, 5] 10 = true :=
    enumDegDPAux_of_vals ok_56655 (enumTryVal_of_cont h_56656) ok_56657 ok_56658 ok_56659
  have h_56666 : enumDegDPAux 9 outR inBClq embReqs 30 4 [5, 6, 6, 6, 6] 13 = true :=
    enumDegDPAux_of_vals ok_566665 ok_566666 ok_566667 ok_566668 ok_566669
  have h_5666 : enumDegDPAux 9 outR inBClq embReqs 30 5 [5, 6, 6, 6] 9 = true :=
    enumDegDPAux_of_vals ok_56665 (enumTryVal_of_cont h_56666) ok_56667 ok_56668 ok_56669
  have h_566 : enumDegDPAux 9 outR inBClq embReqs 30 6 [5, 6, 6] 5 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5665) (enumTryVal_of_cont h_5666) ok_5667 ok_5668 ok_5669
  have h_56 : enumDegDPAux 9 outR inBClq embReqs 30 7 [5, 6] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_565) (enumTryVal_of_cont h_566) ok_567 ok_568 ok_569
  have h_5 : enumDegDPAux 9 outR inBClq embReqs 30 8 [5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55) (enumTryVal_of_cont h_56) ok_57 ok_58 ok_59
  exact enumDegDPAux_of_vals (enumTryVal_of_cont h_5) ok_6 ok_7 ok_8 ok_9

end H9D09
