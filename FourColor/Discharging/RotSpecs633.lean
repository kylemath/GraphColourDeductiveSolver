import GenericRotOccGlue
import DischargingData633

/-!
# RotSpecs633: Direct Projection of `rsst633Configs` to `List (ℕ × RawRot)`

Projects the single human-readable configuration table `DischargingExec.rsst633Configs` directly to
`List (ℕ × RawRot)` with zero duplicate data or hex decoding.
-/

namespace SimpleGraph.SphericalMap

def rotSpecs633 : List (ℕ × RawRot) :=
  DischargingExec.rsst633Configs.toList.map fun c =>
    (c.id, (c.rot.map Array.toList))

end SimpleGraph.SphericalMap
