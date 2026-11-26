import H9Deg11_0
import H9Deg11_1
import H9Deg11_2
import H9Deg11_3

/-!
# H9Deg11: Witness-Free Circular FST DP Discharging Shard for Degree `11`

Combines the 4 prefix-parallel Circular FST DP shards (`H9Deg11_0..3`) covering all `949`
canonical positive-charge link words using `9` H9 canonical dihedral embedding patterns
(down from `209`). Zero `B2Node` trees, zero gauges, zero `native_decide`, zero `sorry`.
-/

namespace H9D11
open DampedB2Core H9CircularDP

theorem ok_dp : checkDegDP 11 outR inB embs = true := by
  change enumDegDPAux 11 outR inB embReqs 50 11 [] 0 = true
  have h5555 : enumDegDPAux 11 outR inB embReqs 50 7 [5, 5, 5, 5] 12 = true :=
    enumDegDPAux_of_vals ok_5555_5 ok_5555_6 ok_5555_789.1 ok_5555_789.2.1 ok_5555_789.2.2
  have h555 : enumDegDPAux 11 outR inB embReqs 50 8 [5, 5, 5] 6 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h5555)
      ok_555_6 ok_555_789.1 ok_555_789.2.1 ok_555_789.2.2
  have h55 : enumDegDPAux 11 outR inB embReqs 50 9 [5, 5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h555)
      ok_55_6 ok_55_789.1 ok_55_789.2.1 ok_55_789.2.2
  have h5 : enumDegDPAux 11 outR inB embReqs 50 10 [5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h55)
      ok_5_6789.1 ok_5_6789.2.1 ok_5_6789.2.2.1 ok_5_6789.2.2.2
  exact enumDegDPAux_of_vals (enumTryVal_of_cont h5)
    ok_top_6789.1 ok_top_6789.2.1 ok_top_6789.2.2.1 ok_top_6789.2.2.2

end H9D11
