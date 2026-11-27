import H9Deg07_0
import H9Deg07_1
import H9Deg07_2
import H9Deg07_3
import H9Deg07_4
import H9Deg07_5
import H9Deg07_6
import H9Deg07_7

namespace H9D07
open DampedB2Core H9CircularDP

theorem ok_dp : checkDegDP 7 outR inB embs = true := by
  change enumDegDPAux 7 outR inBClq embReqs 10 7 [] 0 = true
  have h_5555 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 5, 5] 12 = true :=
    enumDegDPAux_of_vals ok_55555 ok_55556 ok_55557 ok_55558 ok_55559
  have h_5556 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 5, 6] 11 = true :=
    enumDegDPAux_of_vals ok_55565 ok_55566 ok_55567 ok_55568 ok_55569
  have h_5557 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 5, 7] 10 = true :=
    enumDegDPAux_of_vals ok_55575 ok_55576 ok_55577 ok_55578 ok_55579
  have h_5558 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 5, 8] 10 = true :=
    enumDegDPAux_of_vals ok_55585 ok_55586 ok_55587 ok_55588 ok_55589
  have h_555 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 5, 5] 6 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5555) (enumTryVal_of_cont h_5556) (enumTryVal_of_cont h_5557) (enumTryVal_of_cont h_5558) ok_5559
  have h_5565 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 6, 5] 11 = true :=
    enumDegDPAux_of_vals ok_55655 ok_55656 ok_55657 ok_55658 ok_55659
  have h_5566 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 6, 6] 10 = true :=
    enumDegDPAux_of_vals ok_55665 ok_55666 ok_55667 ok_55668 ok_55669
  have h_5567 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 6, 7] 8 = true :=
    enumDegDPAux_of_vals ok_55675 ok_55676 ok_55677 ok_55678 ok_55679
  have h_5568 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 6, 8] 8 = true :=
    enumDegDPAux_of_vals ok_55685 ok_55686 ok_55687 ok_55688 ok_55689
  have h_5569 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 6, 9] 8 = true :=
    enumDegDPAux_of_vals ok_55695 ok_55696 ok_55697 ok_55698 ok_55699
  have h_556 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 5, 6] 5 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5565) (enumTryVal_of_cont h_5566) (enumTryVal_of_cont h_5567) (enumTryVal_of_cont h_5568) (enumTryVal_of_cont h_5569)
  have h_5575 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 7, 5] 10 = true :=
    enumDegDPAux_of_vals ok_55755 ok_55756 ok_55757 ok_55758 ok_55759
  have h_5576 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 7, 6] 9 = true :=
    enumDegDPAux_of_vals ok_55765 ok_55766 ok_55767 ok_55768 ok_55769
  have h_5577 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 7, 7] 7 = true :=
    enumDegDPAux_of_vals ok_55775 ok_55776 ok_55777 ok_55778 ok_55779
  have h_5578 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 7, 8] 7 = true :=
    enumDegDPAux_of_vals ok_55785 ok_55786 ok_55787 ok_55788 ok_55789
  have h_5579 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 7, 9] 7 = true :=
    enumDegDPAux_of_vals ok_55795 ok_55796 ok_55797 ok_55798 ok_55799
  have h_557 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 5, 7] 4 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5575) (enumTryVal_of_cont h_5576) (enumTryVal_of_cont h_5577) (enumTryVal_of_cont h_5578) (enumTryVal_of_cont h_5579)
  have h_5585 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 8, 5] 8 = true :=
    enumDegDPAux_of_vals ok_55855 ok_55856 ok_55857 ok_55858 ok_55859
  have h_5586 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 8, 6] 4 = true :=
    enumDegDPAux_of_vals ok_55865 ok_55866 ok_55867 ok_55868 ok_55869
  have h_558 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 5, 8] 4 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5585) (enumTryVal_of_cont h_5586) ok_5587 ok_5588 ok_5589
  have h_559 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 5, 9] 4 = true :=
    enumDegDPAux_of_vals ok_5595 ok_5596 ok_5597 ok_5598 ok_5599
  have h_55 : enumDegDPAux 7 outR inBClq embReqs 10 5 [5, 5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555) (enumTryVal_of_cont h_556) (enumTryVal_of_cont h_557) (enumTryVal_of_cont h_558) (enumTryVal_of_cont h_559)
  have h_5656 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 5, 6] 10 = true :=
    enumDegDPAux_of_vals ok_56565 ok_56566 ok_56567 ok_56568 ok_56569
  have h_5657 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 5, 7] 9 = true :=
    enumDegDPAux_of_vals ok_56575 ok_56576 ok_56577 ok_56578 ok_56579
  have h_5658 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 5, 8] 9 = true :=
    enumDegDPAux_of_vals ok_56585 ok_56586 ok_56587 ok_56588 ok_56589
  have h_565 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 6, 5] 6 = true :=
    enumDegDPAux_of_vals ok_5655 (enumTryVal_of_cont h_5656) (enumTryVal_of_cont h_5657) (enumTryVal_of_cont h_5658) ok_5659
  have h_5665 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 6, 5] 10 = true :=
    enumDegDPAux_of_vals ok_56655 ok_56656 ok_56657 ok_56658 ok_56659
  have h_5666 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 6, 6] 9 = true :=
    enumDegDPAux_of_vals ok_56665 ok_56666 ok_56667 ok_56668 ok_56669
  have h_5667 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 6, 7] 7 = true :=
    enumDegDPAux_of_vals ok_56675 ok_56676 ok_56677 ok_56678 ok_56679
  have h_5668 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 6, 8] 7 = true :=
    enumDegDPAux_of_vals ok_56685 ok_56686 ok_56687 ok_56688 ok_56689
  have h_5669 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 6, 9] 7 = true :=
    enumDegDPAux_of_vals ok_56695 ok_56696 ok_56697 ok_56698 ok_56699
  have h_566 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 6, 6] 5 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5665) (enumTryVal_of_cont h_5666) (enumTryVal_of_cont h_5667) (enumTryVal_of_cont h_5668) (enumTryVal_of_cont h_5669)
  have h_5675 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 7, 5] 8 = true :=
    enumDegDPAux_of_vals ok_56755 ok_56756 ok_56757 ok_56758 ok_56759
  have h_5676 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 7, 6] 9 = true :=
    enumDegDPAux_of_vals ok_56765 ok_56766 ok_56767 ok_56768 ok_56769
  have h_5677 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 7, 7] 6 = true :=
    enumDegDPAux_of_vals ok_56775 ok_56776 ok_56777 ok_56778 ok_56779
  have h_5678 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 7, 8] 6 = true :=
    enumDegDPAux_of_vals ok_56785 ok_56786 ok_56787 ok_56788 ok_56789
  have h_5679 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 7, 9] 6 = true :=
    enumDegDPAux_of_vals ok_56795 ok_56796 ok_56797 ok_56798 ok_56799
  have h_567 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 6, 7] 3 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5675) (enumTryVal_of_cont h_5676) (enumTryVal_of_cont h_5677) (enumTryVal_of_cont h_5678) (enumTryVal_of_cont h_5679)
  have h_5685 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 8, 5] 3 = true :=
    enumDegDPAux_of_vals ok_56855 ok_56856 ok_56857 ok_56858 ok_56859
  have h_5686 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 8, 6] 3 = true :=
    enumDegDPAux_of_vals ok_56865 ok_56866 ok_56867 ok_56868 ok_56869
  have h_5687 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 8, 7] 4 = true :=
    enumDegDPAux_of_vals ok_56875 ok_56876 ok_56877 ok_56878 ok_56879
  have h_5688 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 8, 8] 4 = true :=
    enumDegDPAux_of_vals ok_56885 ok_56886 ok_56887 ok_56888 ok_56889
  have h_5689 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 8, 9] 4 = true :=
    enumDegDPAux_of_vals ok_56895 ok_56896 ok_56897 ok_56898 ok_56899
  have h_568 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 6, 8] 3 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5685) (enumTryVal_of_cont h_5686) (enumTryVal_of_cont h_5687) (enumTryVal_of_cont h_5688) (enumTryVal_of_cont h_5689)
  have h_5695 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 9, 5] 3 = true :=
    enumDegDPAux_of_vals ok_56955 ok_56956 ok_56957 ok_56958 ok_56959
  have h_5696 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 9, 6] 3 = true :=
    enumDegDPAux_of_vals ok_56965 ok_56966 ok_56967 ok_56968 ok_56969
  have h_5697 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 9, 7] 3 = true :=
    enumDegDPAux_of_vals ok_56975 ok_56976 ok_56977 ok_56978 ok_56979
  have h_569 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 6, 9] 3 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5695) (enumTryVal_of_cont h_5696) (enumTryVal_of_cont h_5697) ok_5698 ok_5699
  have h_56 : enumDegDPAux 7 outR inBClq embReqs 10 5 [5, 6] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_565) (enumTryVal_of_cont h_566) (enumTryVal_of_cont h_567) (enumTryVal_of_cont h_568) (enumTryVal_of_cont h_569)
  have h_5757 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 5, 7] 8 = true :=
    enumDegDPAux_of_vals ok_57575 ok_57576 ok_57577 ok_57578 ok_57579
  have h_575 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 7, 5] 6 = true :=
    enumDegDPAux_of_vals ok_5755 ok_5756 (enumTryVal_of_cont h_5757) ok_5758 ok_5759
  have h_5766 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 6, 6] 7 = true :=
    enumDegDPAux_of_vals ok_57665 ok_57666 ok_57667 ok_57668 ok_57669
  have h_5767 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 6, 7] 5 = true :=
    enumDegDPAux_of_vals ok_57675 ok_57676 ok_57677 ok_57678 ok_57679
  have h_5768 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 6, 8] 5 = true :=
    enumDegDPAux_of_vals ok_57685 ok_57686 ok_57687 ok_57688 ok_57689
  have h_576 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 7, 6] 5 = true :=
    enumDegDPAux_of_vals ok_5765 (enumTryVal_of_cont h_5766) (enumTryVal_of_cont h_5767) (enumTryVal_of_cont h_5768) ok_5769
  have h_5776 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 7, 6] 6 = true :=
    enumDegDPAux_of_vals ok_57765 ok_57766 ok_57767 ok_57768 ok_57769
  have h_577 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 7, 7] 3 = true :=
    enumDegDPAux_of_vals ok_5775 (enumTryVal_of_cont h_5776) ok_5777 ok_5778 ok_5779
  have h_578 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 7, 8] 3 = true :=
    enumDegDPAux_of_vals ok_5785 ok_5786 ok_5787 ok_5788 ok_5789
  have h_57 : enumDegDPAux 7 outR inBClq embReqs 10 5 [5, 7] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_575) (enumTryVal_of_cont h_576) (enumTryVal_of_cont h_577) (enumTryVal_of_cont h_578) ok_579
  have h_58 : enumDegDPAux 7 outR inBClq embReqs 10 5 [5, 8] 0 = true :=
    enumDegDPAux_of_vals ok_585 ok_586 ok_587 ok_588 ok_589
  have h_5 : enumDegDPAux 7 outR inBClq embReqs 10 6 [5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55) (enumTryVal_of_cont h_56) (enumTryVal_of_cont h_57) (enumTryVal_of_cont h_58) ok_59
  have h_6666 : enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 6, 6, 6] 8 = true :=
    enumDegDPAux_of_vals ok_66665 ok_66666 ok_66667 ok_66668 ok_66669
  have h_6667 : enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 6, 6, 7] 6 = true :=
    enumDegDPAux_of_vals ok_66675 ok_66676 ok_66677 ok_66678 ok_66679
  have h_666 : enumDegDPAux 7 outR inBClq embReqs 10 4 [6, 6, 6] 4 = true :=
    enumDegDPAux_of_vals ok_6665 (enumTryVal_of_cont h_6666) (enumTryVal_of_cont h_6667) ok_6668 ok_6669
  have h_6676 : enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 6, 7, 6] 8 = true :=
    enumDegDPAux_of_vals ok_66765 ok_66766 ok_66767 ok_66768 ok_66769
  have h_667 : enumDegDPAux 7 outR inBClq embReqs 10 4 [6, 6, 7] 2 = true :=
    enumDegDPAux_of_vals ok_6675 (enumTryVal_of_cont h_6676) ok_6677 ok_6678 ok_6679
  have h_66 : enumDegDPAux 7 outR inBClq embReqs 10 5 [6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_665 (enumTryVal_of_cont h_666) (enumTryVal_of_cont h_667) ok_668 ok_669
  have h_6 : enumDegDPAux 7 outR inBClq embReqs 10 6 [6] 0 = true :=
    enumDegDPAux_of_vals ok_65 (enumTryVal_of_cont h_66) ok_67 ok_68 ok_69
  exact enumDegDPAux_of_vals (enumTryVal_of_cont h_5) (enumTryVal_of_cont h_6) ok_7 ok_8 ok_9

end H9D07
