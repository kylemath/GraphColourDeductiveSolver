import H9Deg08_0
import H9Deg08_1
import H9Deg08_2
import H9Deg08_3
import H9Deg08_4
import H9Deg08_5
import H9Deg08_6
import H9Deg08_7

namespace H9D08
open DampedB2Core H9CircularDP

theorem ok_dp : checkDegDP 8 outR inB embs = true := by
  change enumDegDPAux 8 outR inBClq embReqs 20 8 [] 0 = true
  have h_55555 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 5, 5] 18 = true :=
    enumDegDPAux_of_vals ok_555555 ok_555556 ok_555557 ok_555558 ok_555559
  have h_55556 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 5, 6] 17 = true :=
    enumDegDPAux_of_vals ok_555565 ok_555566 ok_555567 ok_555568 ok_555569
  have h_55557 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 5, 7] 16 = true :=
    enumDegDPAux_of_vals ok_555575 ok_555576 ok_555577 ok_555578 ok_555579
  have h_5555 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 5, 5] 12 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55555) (enumTryVal_of_cont h_55556) (enumTryVal_of_cont h_55557) ok_55558 ok_55559
  have h_55565 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 6, 5] 17 = true :=
    enumDegDPAux_of_vals ok_555655 ok_555656 ok_555657 ok_555658 ok_555659
  have h_55566 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 6, 6] 16 = true :=
    enumDegDPAux_of_vals ok_555665 ok_555666 ok_555667 ok_555668 ok_555669
  have h_55567 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 6, 7] 14 = true :=
    enumDegDPAux_of_vals ok_555675 ok_555676 ok_555677 ok_555678 ok_555679
  have h_55568 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 6, 8] 14 = true :=
    enumDegDPAux_of_vals ok_555685 ok_555686 ok_555687 ok_555688 ok_555689
  have h_55569 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 6, 9] 14 = true :=
    enumDegDPAux_of_vals ok_555695 ok_555696 ok_555697 ok_555698 ok_555699
  have h_5556 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 5, 6] 11 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55565) (enumTryVal_of_cont h_55566) (enumTryVal_of_cont h_55567) (enumTryVal_of_cont h_55568) (enumTryVal_of_cont h_55569)
  have h_55575 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 7, 5] 16 = true :=
    enumDegDPAux_of_vals ok_555755 ok_555756 ok_555757 ok_555758 ok_555759
  have h_55576 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 7, 6] 15 = true :=
    enumDegDPAux_of_vals ok_555765 ok_555766 ok_555767 ok_555768 ok_555769
  have h_55577 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 7, 7] 13 = true :=
    enumDegDPAux_of_vals ok_555775 ok_555776 ok_555777 ok_555778 ok_555779
  have h_5557 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 5, 7] 10 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55575) (enumTryVal_of_cont h_55576) (enumTryVal_of_cont h_55577) ok_55578 ok_55579
  have h_55585 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 8, 5] 14 = true :=
    enumDegDPAux_of_vals ok_555855 ok_555856 ok_555857 ok_555858 ok_555859
  have h_5558 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 5, 8] 10 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55585) ok_55586 ok_55587 ok_55588 ok_55589
  have h_555 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 5, 5] 6 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5555) (enumTryVal_of_cont h_5556) (enumTryVal_of_cont h_5557) (enumTryVal_of_cont h_5558) ok_5559
  have h_55655 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 5, 5] 16 = true :=
    enumDegDPAux_of_vals ok_556555 ok_556556 ok_556557 ok_556558 ok_556559
  have h_55656 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 5, 6] 15 = true :=
    enumDegDPAux_of_vals ok_556565 ok_556566 ok_556567 ok_556568 ok_556569
  have h_55657 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 5, 7] 14 = true :=
    enumDegDPAux_of_vals ok_556575 ok_556576 ok_556577 ok_556578 ok_556579
  have h_55658 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 5, 8] 14 = true :=
    enumDegDPAux_of_vals ok_556585 ok_556586 ok_556587 ok_556588 ok_556589
  have h_55659 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 5, 9] 14 = true :=
    enumDegDPAux_of_vals ok_556595 ok_556596 ok_556597 ok_556598 ok_556599
  have h_5565 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 6, 5] 11 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55655) (enumTryVal_of_cont h_55656) (enumTryVal_of_cont h_55657) (enumTryVal_of_cont h_55658) (enumTryVal_of_cont h_55659)
  have h_55665 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 6, 5] 15 = true :=
    enumDegDPAux_of_vals ok_556655 ok_556656 ok_556657 ok_556658 ok_556659
  have h_55666 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 6, 6] 14 = true :=
    enumDegDPAux_of_vals ok_556665 ok_556666 ok_556667 ok_556668 ok_556669
  have h_55667 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 6, 7] 12 = true :=
    enumDegDPAux_of_vals ok_556675 ok_556676 ok_556677 ok_556678 ok_556679
  have h_55668 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 6, 8] 12 = true :=
    enumDegDPAux_of_vals ok_556685 ok_556686 ok_556687 ok_556688 ok_556689
  have h_55669 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 6, 9] 12 = true :=
    enumDegDPAux_of_vals ok_556695 ok_556696 ok_556697 ok_556698 ok_556699
  have h_5566 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 6, 6] 10 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55665) (enumTryVal_of_cont h_55666) (enumTryVal_of_cont h_55667) (enumTryVal_of_cont h_55668) (enumTryVal_of_cont h_55669)
  have h_55675 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 7, 5] 13 = true :=
    enumDegDPAux_of_vals ok_556755 ok_556756 ok_556757 ok_556758 ok_556759
  have h_55676 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 7, 6] 12 = true :=
    enumDegDPAux_of_vals ok_556765 ok_556766 ok_556767 ok_556768 ok_556769
  have h_5567 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 6, 7] 8 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55675) (enumTryVal_of_cont h_55676) ok_55677 ok_55678 ok_55679
  have h_5568 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 6, 8] 8 = true :=
    enumDegDPAux_of_vals ok_55685 ok_55686 ok_55687 ok_55688 ok_55689
  have h_5569 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 6, 9] 8 = true :=
    enumDegDPAux_of_vals ok_55695 ok_55696 ok_55697 ok_55698 ok_55699
  have h_556 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 5, 6] 5 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5565) (enumTryVal_of_cont h_5566) (enumTryVal_of_cont h_5567) (enumTryVal_of_cont h_5568) (enumTryVal_of_cont h_5569)
  have h_55755 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 5, 5] 14 = true :=
    enumDegDPAux_of_vals ok_557555 ok_557556 ok_557557 ok_557558 ok_557559
  have h_55756 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 5, 6] 13 = true :=
    enumDegDPAux_of_vals ok_557565 ok_557566 ok_557567 ok_557568 ok_557569
  have h_55757 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 5, 7] 12 = true :=
    enumDegDPAux_of_vals ok_557575 ok_557576 ok_557577 ok_557578 ok_557579
  have h_55758 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 5, 8] 12 = true :=
    enumDegDPAux_of_vals ok_557585 ok_557586 ok_557587 ok_557588 ok_557589
  have h_5575 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 7, 5] 10 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55755) (enumTryVal_of_cont h_55756) (enumTryVal_of_cont h_55757) (enumTryVal_of_cont h_55758) ok_55759
  have h_55765 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 6, 5] 12 = true :=
    enumDegDPAux_of_vals ok_557655 ok_557656 ok_557657 ok_557658 ok_557659
  have h_55766 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 6, 6] 11 = true :=
    enumDegDPAux_of_vals ok_557665 ok_557666 ok_557667 ok_557668 ok_557669
  have h_5576 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 7, 6] 9 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55765) (enumTryVal_of_cont h_55766) ok_55767 ok_55768 ok_55769
  have h_5577 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 7, 7] 7 = true :=
    enumDegDPAux_of_vals ok_55775 ok_55776 ok_55777 ok_55778 ok_55779
  have h_557 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 5, 7] 4 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5575) (enumTryVal_of_cont h_5576) (enumTryVal_of_cont h_5577) ok_5578 ok_5579
  have h_5585 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 8, 5] 8 = true :=
    enumDegDPAux_of_vals ok_55855 ok_55856 ok_55857 ok_55858 ok_55859
  have h_558 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 5, 8] 4 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5585) ok_5586 ok_5587 ok_5588 ok_5589
  have h_55 : enumDegDPAux 8 outR inBClq embReqs 20 6 [5, 5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555) (enumTryVal_of_cont h_556) (enumTryVal_of_cont h_557) (enumTryVal_of_cont h_558) ok_559
  have h_56565 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 6, 5] 16 = true :=
    enumDegDPAux_of_vals ok_565655 ok_565656 ok_565657 ok_565658 ok_565659
  have h_56566 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 6, 6] 15 = true :=
    enumDegDPAux_of_vals ok_565665 ok_565666 ok_565667 ok_565668 ok_565669
  have h_56567 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 6, 7] 13 = true :=
    enumDegDPAux_of_vals ok_565675 ok_565676 ok_565677 ok_565678 ok_565679
  have h_5656 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 5, 6] 10 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_56565) (enumTryVal_of_cont h_56566) (enumTryVal_of_cont h_56567) ok_56568 ok_56569
  have h_56575 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 7, 5] 15 = true :=
    enumDegDPAux_of_vals ok_565755 ok_565756 ok_565757 ok_565758 ok_565759
  have h_56576 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 7, 6] 14 = true :=
    enumDegDPAux_of_vals ok_565765 ok_565766 ok_565767 ok_565768 ok_565769
  have h_5657 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 5, 7] 9 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_56575) (enumTryVal_of_cont h_56576) ok_56577 ok_56578 ok_56579
  have h_565 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 6, 5] 6 = true :=
    enumDegDPAux_of_vals ok_5655 (enumTryVal_of_cont h_5656) (enumTryVal_of_cont h_5657) ok_5658 ok_5659
  have h_56656 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 5, 6] 14 = true :=
    enumDegDPAux_of_vals ok_566565 ok_566566 ok_566567 ok_566568 ok_566569
  have h_56657 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 5, 7] 13 = true :=
    enumDegDPAux_of_vals ok_566575 ok_566576 ok_566577 ok_566578 ok_566579
  have h_5665 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 6, 5] 10 = true :=
    enumDegDPAux_of_vals ok_56655 (enumTryVal_of_cont h_56656) (enumTryVal_of_cont h_56657) ok_56658 ok_56659
  have h_56665 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 6, 5] 14 = true :=
    enumDegDPAux_of_vals ok_566655 ok_566656 ok_566657 ok_566658 ok_566659
  have h_56666 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 6, 6] 13 = true :=
    enumDegDPAux_of_vals ok_566665 ok_566666 ok_566667 ok_566668 ok_566669
  have h_56667 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 6, 7] 11 = true :=
    enumDegDPAux_of_vals ok_566675 ok_566676 ok_566677 ok_566678 ok_566679
  have h_5666 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 6, 6] 9 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_56665) (enumTryVal_of_cont h_56666) (enumTryVal_of_cont h_56667) ok_56668 ok_56669
  have h_56675 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 7, 5] 12 = true :=
    enumDegDPAux_of_vals ok_566755 ok_566756 ok_566757 ok_566758 ok_566759
  have h_56676 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 7, 6] 11 = true :=
    enumDegDPAux_of_vals ok_566765 ok_566766 ok_566767 ok_566768 ok_566769
  have h_5667 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 6, 7] 7 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_56675) (enumTryVal_of_cont h_56676) ok_56677 ok_56678 ok_56679
  have h_5668 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 6, 8] 7 = true :=
    enumDegDPAux_of_vals ok_56685 ok_56686 ok_56687 ok_56688 ok_56689
  have h_5669 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 6, 9] 7 = true :=
    enumDegDPAux_of_vals ok_56695 ok_56696 ok_56697 ok_56698 ok_56699
  have h_566 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 6, 6] 5 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5665) (enumTryVal_of_cont h_5666) (enumTryVal_of_cont h_5667) (enumTryVal_of_cont h_5668) (enumTryVal_of_cont h_5669)
  have h_56757 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 5, 7] 10 = true :=
    enumDegDPAux_of_vals ok_567575 ok_567576 ok_567577 ok_567578 ok_567579
  have h_5675 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 7, 5] 8 = true :=
    enumDegDPAux_of_vals ok_56755 ok_56756 (enumTryVal_of_cont h_56757) ok_56758 ok_56759
  have h_5676 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 7, 6] 7 = true :=
    enumDegDPAux_of_vals ok_56765 ok_56766 ok_56767 ok_56768 ok_56769
  have h_567 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 6, 7] 3 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5675) (enumTryVal_of_cont h_5676) ok_5677 ok_5678 ok_5679
  have h_56 : enumDegDPAux 8 outR inBClq embReqs 20 6 [5, 6] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_565) (enumTryVal_of_cont h_566) (enumTryVal_of_cont h_567) ok_568 ok_569
  have h_5757 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 5, 7] 8 = true :=
    enumDegDPAux_of_vals ok_57575 ok_57576 ok_57577 ok_57578 ok_57579
  have h_575 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 7, 5] 6 = true :=
    enumDegDPAux_of_vals ok_5755 ok_5756 (enumTryVal_of_cont h_5757) ok_5758 ok_5759
  have h_57 : enumDegDPAux 8 outR inBClq embReqs 20 6 [5, 7] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_575) ok_576 ok_577 ok_578 ok_579
  have h_5 : enumDegDPAux 8 outR inBClq embReqs 20 7 [5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55) (enumTryVal_of_cont h_56) (enumTryVal_of_cont h_57) ok_58 ok_59
  exact enumDegDPAux_of_vals (enumTryVal_of_cont h_5) ok_6 ok_7 ok_8 ok_9

end H9D08
