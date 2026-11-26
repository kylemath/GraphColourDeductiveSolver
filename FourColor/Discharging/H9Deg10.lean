import H9Deg10_0
import H9Deg10_1
import H9Deg10_2
import H9Deg10_3
import H9Deg10_4
import H9Deg10_5

/-!
# H9Deg10: Witness-Free Circular FST DP Discharging Shard for Degree `10`

Combines the 6 prefix-parallel Circular FST DP shards (`H9Deg10_0..5`) covering all `1,911`
canonical positive-charge link words using `33` H9 canonical dihedral embedding patterns
(down from `528`). Zero `B2Node` trees, zero gauges, zero `native_decide`, zero `sorry`.
-/

namespace H9D10
open DampedB2Core H9CircularDP

theorem ok_dp : checkDegDP 10 outR inB embs = true := by
  change enumDegDPAux 10 outR inB embReqs 40 10 [] 0 = true
  have h5555 : enumDegDPAux 10 outR inB embReqs 40 6 [5, 5, 5, 5] 12 = true :=
    enumDegDPAux_of_vals ok_5555_5 ok_5555_6 ok_5555_789.1 ok_5555_789.2.1 ok_5555_789.2.2
  have h5556 : enumDegDPAux 10 outR inB embReqs 40 6 [5, 5, 5, 6] 11 = true :=
    enumDegDPAux_of_vals ok_5556_5 ok_5556_6 ok_5556_789.1 ok_5556_789.2.1 ok_5556_789.2.2
  have h555 : enumDegDPAux 10 outR inB embReqs 40 7 [5, 5, 5] 6 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h5555) (enumTryVal_of_cont h5556)
      ok_555_789.1 ok_555_789.2.1 ok_555_789.2.2
  have h556 : enumDegDPAux 10 outR inB embReqs 40 7 [5, 5, 6] 5 = true :=
    enumDegDPAux_of_vals ok_556_5 ok_556_6 ok_556_789.1 ok_556_789.2.1 ok_556_789.2.2
  have h55 : enumDegDPAux 10 outR inB embReqs 40 8 [5, 5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h555) (enumTryVal_of_cont h556)
      ok_55_789.1 ok_55_789.2.1 ok_55_789.2.2
  have h5 : enumDegDPAux 10 outR inB embReqs 40 9 [5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h55)
      ok_5_6789.1 ok_5_6789.2.1 ok_5_6789.2.2.1 ok_5_6789.2.2.2
  exact enumDegDPAux_of_vals (enumTryVal_of_cont h5)
    ok_top_6789.1 ok_top_6789.2.1 ok_top_6789.2.2.1 ok_top_6789.2.2.2

end H9D10
