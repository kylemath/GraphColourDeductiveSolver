import TangleCore
import FastTangleCerts586
import PureTangleSoundness

/-!
# FastTangleRegistry586: Strictly 586-Configuration RSST `TangleRegistry` (`227 D + 359 C`)

Constructs the strictly-`586` `TangleRegistry` by structural recursion over
`FastTangleCerts586.allSpecs586` and `FastTangleCerts586.allSpecs586_ok`, with ZERO dependency
on `FastTangleRegistry633`, `FastTangleCerts633`, or `PureCerts00..31`.
-/

namespace FastTangleRegistry586
open SimpleGraph SimpleGraph.SphericalMap TangleEngine
open FastTangleData633 FastTangleCerts586 PureTangleKempe PureTangleSoundness

set_option maxRecDepth 2000000

def buildDEntries586 : (xs : List SpecEntry) → (∀ s ∈ xs, checkSpec s = true) → List TangleDEntry
  | [], _ => []
  | (pid, cf, none) :: rest, h =>
      mkPureDEntry pid cf (h (pid, cf, none) List.mem_cons_self) ::
        buildDEntries586 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))
  | (_, _, some _) :: rest, h =>
      buildDEntries586 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))

def buildCEntries586 : (xs : List SpecEntry) → (∀ s ∈ xs, checkSpec s = true) → List TangleCEntry
  | [], _ => []
  | (_, _, none) :: rest, h =>
      buildCEntries586 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h =>
      mkPureCEntry pid cf eqR eqI lbl (h (pid, cf, some (eqR, eqI, lbl)) List.mem_cons_self) ::
        buildCEntries586 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))

/-- The strictly `586`-configuration RSST `TangleRegistry` (`227 D + 359 C`, `47` dropped excluded). -/
def fastTangleRegistry586 : TangleEngine.TangleRegistry where
  D := buildDEntries586 allSpecs586 allSpecs586_ok
  C := buildCEntries586 allSpecs586 allSpecs586_ok

private theorem buildDEntries586_length : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildDEntries586 xs h).length = (xs.filter fun s => s.2.2.isNone).length
  | [], _ => rfl
  | (_, _, none) :: rest, h => by simp [buildDEntries586, buildDEntries586_length rest]
  | (_, _, some _) :: rest, h => by simp [buildDEntries586, buildDEntries586_length rest]

private theorem buildCEntries586_length : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildCEntries586 xs h).length = (xs.filter fun s => s.2.2.isSome).length
  | [], _ => rfl
  | (_, _, none) :: rest, h => by simp [buildCEntries586, buildCEntries586_length rest]
  | (_, _, some _) :: rest, h => by simp [buildCEntries586, buildCEntries586_length rest]

private theorem allSpecs586_d_count :
    (allSpecs586.filter fun s => s.2.2.isNone).length = 227 := by
  decide +kernel

private theorem allSpecs586_c_count :
    (allSpecs586.filter fun s => s.2.2.isSome).length = 359 := by
  decide +kernel

theorem fastTangleRegistry586_strata :
    fastTangleRegistry586.D.length = 227 ∧
    fastTangleRegistry586.C.length = 359 :=
  ⟨by rw [fastTangleRegistry586, buildDEntries586_length, allSpecs586_d_count],
   by rw [fastTangleRegistry586, buildCEntries586_length, allSpecs586_c_count]⟩

theorem fastTangleRegistry586_total :
    fastTangleRegistry586.D.length + fastTangleRegistry586.C.length = 586 := by
  have ⟨hD, hC⟩ := fastTangleRegistry586_strata; omega

end FastTangleRegistry586

export FastTangleRegistry586 (
  fastTangleRegistry586
  fastTangleRegistry586_strata
  fastTangleRegistry586_total
)
