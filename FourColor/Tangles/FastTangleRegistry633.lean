import TangleCore
import FastTangleCerts633
import PureTangleSoundness

/-!
# FastTangleRegistry633: Unified 633-Configuration RSST `TangleRegistry` (`249 D + 384 C`)

Constructs the complete `633`-entry `TangleRegistry` generically by structural recursion over
`FastTangleData633.allSpecs633` and `FastTangleCerts633.allSpecs633_ok`.
-/

namespace FastTangleRegistry633
open SimpleGraph SimpleGraph.SphericalMap TangleEngine
open FastTangleData633 FastTangleCerts633 PureTangleKempe PureTangleSoundness

def buildDEntries : (xs : List SpecEntry) → (∀ s ∈ xs, checkSpec s = true) → List TangleDEntry
  | [], _ => []
  | (pid, cf, none) :: rest, h =>
      mkPureDEntry pid cf (h (pid, cf, none) List.mem_cons_self) ::
        buildDEntries rest (fun s hs => h s (List.mem_cons_of_mem _ hs))
  | (_, _, some _) :: rest, h =>
      buildDEntries rest (fun s hs => h s (List.mem_cons_of_mem _ hs))

def buildCEntries : (xs : List SpecEntry) → (∀ s ∈ xs, checkSpec s = true) → List TangleCEntry
  | [], _ => []
  | (_, _, none) :: rest, h =>
      buildCEntries rest (fun s hs => h s (List.mem_cons_of_mem _ hs))
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h =>
      mkPureCEntry pid cf eqR eqI lbl (h (pid, cf, some (eqR, eqI, lbl)) List.mem_cons_self) ::
        buildCEntries rest (fun s hs => h s (List.mem_cons_of_mem _ hs))

def fastTangleRegistry633 : TangleEngine.TangleRegistry where
  D := buildDEntries allSpecs633 allSpecs633_ok
  C := buildCEntries allSpecs633 allSpecs633_ok

private theorem buildDEntries_length : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildDEntries xs h).length = (xs.filter fun s => s.2.2.isNone).length
  | [], _ => rfl
  | (_, _, none) :: rest, h => by simp [buildDEntries, buildDEntries_length rest]
  | (_, _, some _) :: rest, h => by simp [buildDEntries, buildDEntries_length rest]

private theorem buildCEntries_length : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildCEntries xs h).length = (xs.filter fun s => s.2.2.isSome).length
  | [], _ => rfl
  | (_, _, none) :: rest, h => by simp [buildCEntries, buildCEntries_length rest]
  | (_, _, some _) :: rest, h => by simp [buildCEntries, buildCEntries_length rest]

private theorem allSpecs633_d_count : (allSpecs633.filter fun s => s.2.2.isNone).length = 249 := by
  decide +kernel

private theorem allSpecs633_c_count : (allSpecs633.filter fun s => s.2.2.isSome).length = 384 := by
  decide +kernel

theorem fastTangleRegistry633_strata :
    fastTangleRegistry633.D.length = 249 ∧
    fastTangleRegistry633.C.length = 384 :=
  ⟨by rw [fastTangleRegistry633, buildDEntries_length, allSpecs633_d_count],
   by rw [fastTangleRegistry633, buildCEntries_length, allSpecs633_c_count]⟩

theorem fastTangleRegistry633_total :
    fastTangleRegistry633.D.length + fastTangleRegistry633.C.length = 633 := by
  have ⟨hD, hC⟩ := fastTangleRegistry633_strata; omega

end FastTangleRegistry633

export FastTangleRegistry633 (
  fastTangleRegistry633
  fastTangleRegistry633_strata
  fastTangleRegistry633_total
)
