import TangleCore
import FastTangleCerts585
import PureTangleSoundness

/-!
# FastTangleRegistry585: Strictly 585-Configuration RSST `TangleRegistry` (`227 D + 358 C`)

Constructs the strictly-`585` `TangleRegistry` by structural recursion over
`FastTangleCerts585.allSpecs585` and `FastTangleCerts585.allSpecs585_ok`, with ZERO dependency
on `FastTangleRegistry633`, `FastTangleCerts633`, or `PureCerts00..31`.
-/

namespace FastTangleRegistry585
open SimpleGraph SimpleGraph.SphericalMap TangleEngine
open FastTangleData633 FastTangleCerts585 PureTangleKempe PureTangleSoundness

set_option maxRecDepth 2000000

def buildDEntries585 : (xs : List SpecEntry) → (∀ s ∈ xs, checkSpec s = true) → List TangleDEntry
  | [], _ => []
  | (pid, cf, none) :: rest, h =>
      mkPureDEntry pid cf (h (pid, cf, none) List.mem_cons_self) ::
        buildDEntries585 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))
  | (_, _, some _) :: rest, h =>
      buildDEntries585 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))

def buildCEntries585 : (xs : List SpecEntry) → (∀ s ∈ xs, checkSpec s = true) → List TangleCEntry
  | [], _ => []
  | (_, _, none) :: rest, h =>
      buildCEntries585 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h =>
      mkPureCEntry pid cf eqR eqI lbl (h (pid, cf, some (eqR, eqI, lbl)) List.mem_cons_self) ::
        buildCEntries585 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))

/-- The strictly `585`-configuration RSST `TangleRegistry` (`227 D + 358 C`, `48` dropped excluded). -/
def fastTangleRegistry585 : TangleEngine.TangleRegistry where
  D := buildDEntries585 allSpecs585 allSpecs585_ok
  C := buildCEntries585 allSpecs585 allSpecs585_ok

private theorem buildDEntries585_length : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildDEntries585 xs h).length = (xs.filter fun s => s.2.2.isNone).length
  | [], _ => rfl
  | (_, _, none) :: rest, h => by simp [buildDEntries585, buildDEntries585_length rest]
  | (_, _, some _) :: rest, h => by simp [buildDEntries585, buildDEntries585_length rest]

private theorem buildCEntries585_length : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildCEntries585 xs h).length = (xs.filter fun s => s.2.2.isSome).length
  | [], _ => rfl
  | (_, _, none) :: rest, h => by simp [buildCEntries585, buildCEntries585_length rest]
  | (_, _, some _) :: rest, h => by simp [buildCEntries585, buildCEntries585_length rest]

private theorem allSpecs585_d_count :
    (allSpecs585.filter fun s => s.2.2.isNone).length = 227 := by
  decide +kernel

private theorem allSpecs585_c_count :
    (allSpecs585.filter fun s => s.2.2.isSome).length = 358 := by
  decide +kernel

theorem fastTangleRegistry585_strata :
    fastTangleRegistry585.D.length = 227 ∧
    fastTangleRegistry585.C.length = 358 :=
  ⟨by rw [fastTangleRegistry585, buildDEntries585_length, allSpecs585_d_count],
   by rw [fastTangleRegistry585, buildCEntries585_length, allSpecs585_c_count]⟩

theorem fastTangleRegistry585_total :
    fastTangleRegistry585.D.length + fastTangleRegistry585.C.length = 585 := by
  have ⟨hD, hC⟩ := fastTangleRegistry585_strata; omega

end FastTangleRegistry585

export FastTangleRegistry585 (
  fastTangleRegistry585
  fastTangleRegistry585_strata
  fastTangleRegistry585_total
)
