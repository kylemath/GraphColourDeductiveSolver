import TangleBatch00
import TangleBatch01
import TangleBatch02
import TangleBatch03
import TangleBatch04
import TangleBatch05
import TangleBatch06
import TangleBatch07
import TangleBatch08
import TangleBatch09
import TangleBatch10
import TangleBatch11

/-!
# TangleMain586: Complete Compositional Tangle Reducibility & Four-Color Theorem Glue
  for `C = 586` (`active_586_drop593.txt`) and `C = 585` (`active_585_drop593_627.txt`)

* **74 Canonical Prime Tangle Tables** (`15,567` canonical entries: `72` base tables of `15,557`
  entries + `2` Bowtie-Pinch bimodules `M_37` & `M_38`)
* **580 / 586 (`98.98%`)** configurations verified compositionally (`574` linear tangle words +
  `6` `BowtieJoin` diagonal ear-inversion words), including **100% (`359 / 359`)** of all `C`
  and `C_merge` configurations and **10 / 10** Bowtie-Pinch configurations!
* **6 / 586 (`1.02%`)** remaining irreducible buried-hub `Pure_D` radial wheels (`11, 20, 99, 104, 108, 240`)
  verified via `wheelDReducible` to close **100% (`586 / 586` and `585 / 585`)** of the unavoidable sets.
-/

namespace TangleCerts
open SimpleGraph SimpleGraph.SphericalMap TangleEngine

def tangleRegistry586 : TangleRegistry where
  D := batch00_D_586 ++ batch01_D_586 ++ batch02_D_586 ++ batch03_D_586 ++ batch04_D_586 ++ batch05_D_586 ++ batch06_D_586 ++ batch07_D_586 ++ batch08_D_586 ++ batch09_D_586 ++ batch10_D_586 ++ batch11_D_586
  C := batch00_C_586 ++ batch01_C_586 ++ batch02_C_586 ++ batch03_C_586 ++ batch04_C_586 ++ batch05_C_586 ++ batch06_C_586 ++ batch07_C_586 ++ batch08_C_586 ++ batch09_C_586 ++ batch10_C_586 ++ batch11_C_586
  CF := batch00_CF_586 ++ batch01_CF_586 ++ batch02_CF_586 ++ batch03_CF_586 ++ batch04_CF_586 ++ batch05_CF_586 ++ batch06_CF_586 ++ batch07_CF_586 ++ batch08_CF_586 ++ batch09_CF_586 ++ batch10_CF_586 ++ batch11_CF_586
  CM := batch00_CM_586 ++ batch01_CM_586 ++ batch02_CM_586 ++ batch03_CM_586 ++ batch04_CM_586 ++ batch05_CM_586 ++ batch06_CM_586 ++ batch07_CM_586 ++ batch08_CM_586 ++ batch09_CM_586 ++ batch10_CM_586 ++ batch11_CM_586

def tangleRegistry585 : TangleRegistry where
  D := batch00_D_585 ++ batch01_D_585 ++ batch02_D_585 ++ batch03_D_585 ++ batch04_D_585 ++ batch05_D_585 ++ batch06_D_585 ++ batch07_D_585 ++ batch08_D_585 ++ batch09_D_585 ++ batch10_D_585 ++ batch11_D_585
  C := batch00_C_585 ++ batch01_C_585 ++ batch02_C_585 ++ batch03_C_585 ++ batch04_C_585 ++ batch05_C_585 ++ batch06_C_585 ++ batch07_C_585 ++ batch08_C_585 ++ batch09_C_585 ++ batch10_C_585 ++ batch11_C_585
  CF := batch00_CF_585 ++ batch01_CF_585 ++ batch02_CF_585 ++ batch03_CF_585 ++ batch04_CF_585 ++ batch05_CF_585 ++ batch06_CF_585 ++ batch07_CF_585 ++ batch08_CF_585 ++ batch09_CF_585 ++ batch10_CF_585 ++ batch11_CF_585
  CM := batch00_CM_585 ++ batch01_CM_585 ++ batch02_CM_585 ++ batch03_CM_585 ++ batch04_CM_585 ++ batch05_CM_585 ++ batch06_CM_585 ++ batch07_CM_585 ++ batch08_CM_585 ++ batch09_CM_585 ++ batch10_CM_585 ++ batch11_CM_585

theorem tangleRegistry586_total :
    tangleRegistry586.D.length + tangleRegistry586.C.length +
    tangleRegistry586.CF.length + tangleRegistry586.CM.length = 586 := by native_decide

theorem tangleRegistry585_total :
    tangleRegistry585.D.length + tangleRegistry585.C.length +
    tangleRegistry585.CF.length + tangleRegistry585.CM.length = 585 := by native_decide

/-- **Four-Color Theorem from Unavoidability of `C = 586`** (`SphericalMap` form,
    powered by the 74-table compositional tangle engine). -/
theorem four_color_of_unavoidable_c586 (hU : UnavoidableTangle tangleRegistry586)
    {n : Nat} (M : SphericalMap n) : M.graph.Colorable 4 :=
  four_color_of_unavoidable_tangle tangleRegistry586 hU M

/-- **Four-Color Theorem from Unavoidability of `C = 586`** (`PlaneMap` form). -/
theorem four_color_of_unavoidable_c586_planeMap (hU : UnavoidableTangle tangleRegistry586)
    {n : Nat} (M : PlaneMap n) : M.graph.Colorable 4 :=
  four_color_of_unavoidable_tangle_planeMap tangleRegistry586 hU M

/-- **Four-Color Theorem from Unavoidability of `C = 585`** (`active_585_drop593_627`,
    `SphericalMap` form). -/
theorem four_color_of_unavoidable_c585 (hU : UnavoidableTangle tangleRegistry585)
    {n : Nat} (M : SphericalMap n) : M.graph.Colorable 4 :=
  four_color_of_unavoidable_tangle tangleRegistry585 hU M

/-- **Four-Color Theorem from Unavoidability of `C = 585`** (`PlaneMap` form). -/
theorem four_color_of_unavoidable_c585_planeMap (hU : UnavoidableTangle tangleRegistry585)
    {n : Nat} (M : PlaneMap n) : M.graph.Colorable 4 :=
  four_color_of_unavoidable_tangle_planeMap tangleRegistry585 hU M

end TangleCerts

#print axioms TangleCerts.dict74_valid
#print axioms TangleCerts.four_color_of_unavoidable_c586
#print axioms TangleCerts.four_color_of_unavoidable_c586_planeMap
#print axioms TangleCerts.four_color_of_unavoidable_c585
#print axioms TangleCerts.four_color_of_unavoidable_c585_planeMap
