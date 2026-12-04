import TangleCore
import FastTangleCerts584
import PureTangleSoundness

/-!
# FastTangleRegistry584: Strictly 584-Configuration RSST `TangleRegistry` (`226 D + 358 C`)

Constructs the strictly-`584` `TangleRegistry` by structural recursion over
`FastTangleCerts584.allSpecs584` and `FastTangleCerts584.allSpecs584_ok`, with ZERO dependency
on `FastTangleRegistry633`, `FastTangleCerts633`, or `PureCerts00..31`.
-/

namespace FastTangleRegistry584
open SimpleGraph SimpleGraph.SphericalMap TangleEngine
open FastTangleData633 FastTangleCerts584 PureTangleKempe PureTangleSoundness

set_option maxRecDepth 2000000

def buildDEntries584 : (xs : List SpecEntry) → (∀ s ∈ xs, checkSpec s = true) → List TangleDEntry
  | [], _ => []
  | (pid, cf, none) :: rest, h =>
      mkPureDEntry pid cf (h (pid, cf, none) List.mem_cons_self) ::
        buildDEntries584 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))
  | (_, _, some _) :: rest, h =>
      buildDEntries584 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))

def buildCEntries584 : (xs : List SpecEntry) → (∀ s ∈ xs, checkSpec s = true) → List TangleCEntry
  | [], _ => []
  | (_, _, none) :: rest, h =>
      buildCEntries584 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h =>
      mkPureCEntry pid cf eqR eqI lbl (h (pid, cf, some (eqR, eqI, lbl)) List.mem_cons_self) ::
        buildCEntries584 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))

/-- The strictly `584`-configuration RSST `TangleRegistry` (`226 D + 358 C`, `49` dropped excluded). -/
def fastTangleRegistry584 : TangleEngine.TangleRegistry where
  D := buildDEntries584 allSpecs584 allSpecs584_ok
  C := buildCEntries584 allSpecs584 allSpecs584_ok

private theorem buildDEntries584_length : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildDEntries584 xs h).length = (xs.filter fun s => s.2.2.isNone).length
  | [], _ => rfl
  | (_, _, none) :: rest, h => by simp [buildDEntries584, buildDEntries584_length rest]
  | (_, _, some _) :: rest, h => by simp [buildDEntries584, buildDEntries584_length rest]

private theorem buildCEntries584_length : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildCEntries584 xs h).length = (xs.filter fun s => s.2.2.isSome).length
  | [], _ => rfl
  | (_, _, none) :: rest, h => by simp [buildCEntries584, buildCEntries584_length rest]
  | (_, _, some _) :: rest, h => by simp [buildCEntries584, buildCEntries584_length rest]

private theorem allSpecs584_d_count :
    (allSpecs584.filter fun s => s.2.2.isNone).length = 226 := by
  decide +kernel

private theorem allSpecs584_c_count :
    (allSpecs584.filter fun s => s.2.2.isSome).length = 358 := by
  decide +kernel

theorem fastTangleRegistry584_strata :
    fastTangleRegistry584.D.length = 226 ∧
    fastTangleRegistry584.C.length = 358 :=
  ⟨by rw [fastTangleRegistry584, buildDEntries584_length, allSpecs584_d_count],
   by rw [fastTangleRegistry584, buildCEntries584_length, allSpecs584_c_count]⟩

theorem fastTangleRegistry584_total :
    fastTangleRegistry584.D.length + fastTangleRegistry584.C.length = 584 := by
  have ⟨hD, hC⟩ := fastTangleRegistry584_strata; omega

end FastTangleRegistry584

export FastTangleRegistry584 (
  fastTangleRegistry584
  fastTangleRegistry584_strata
  fastTangleRegistry584_total
)
