import TangleCore
import FastTangleCerts583
import PureTangleSoundness

/-!
# FastTangleRegistry583: Strictly 583-Configuration RSST `TangleRegistry` (`225 D + 358 C`)

Constructs the strictly-`583` `TangleRegistry` by structural recursion over
`FastTangleCerts583.allSpecs583` and `FastTangleCerts583.allSpecs583_ok`, with ZERO dependency
on `FastTangleRegistry633`, `FastTangleCerts633`, or `PureCerts00..31`.
-/

namespace FastTangleRegistry583
open SimpleGraph SimpleGraph.SphericalMap TangleEngine
open FastTangleData633 FastTangleCerts583 PureTangleKempe PureTangleSoundness

set_option maxRecDepth 2000000

def buildDEntries583 : (xs : List SpecEntry) → (∀ s ∈ xs, checkSpec s = true) → List TangleDEntry
  | [], _ => []
  | (pid, cf, none) :: rest, h =>
      mkPureDEntry pid cf (h (pid, cf, none) List.mem_cons_self) ::
        buildDEntries583 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))
  | (_, _, some _) :: rest, h =>
      buildDEntries583 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))

def buildCEntries583 : (xs : List SpecEntry) → (∀ s ∈ xs, checkSpec s = true) → List TangleCEntry
  | [], _ => []
  | (_, _, none) :: rest, h =>
      buildCEntries583 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h =>
      mkPureCEntry pid cf eqR eqI lbl (h (pid, cf, some (eqR, eqI, lbl)) List.mem_cons_self) ::
        buildCEntries583 rest (fun s hs => h s (List.mem_cons_of_mem _ hs))

/-- The strictly `583`-configuration RSST `TangleRegistry` (`225 D + 358 C`, `50` dropped excluded). -/
def fastTangleRegistry583 : TangleEngine.TangleRegistry where
  D := buildDEntries583 allSpecs583 allSpecs583_ok
  C := buildCEntries583 allSpecs583 allSpecs583_ok

private theorem buildDEntries583_length : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildDEntries583 xs h).length = (xs.filter fun s => s.2.2.isNone).length
  | [], _ => rfl
  | (_, _, none) :: rest, h => by simp [buildDEntries583, buildDEntries583_length rest]
  | (_, _, some _) :: rest, h => by simp [buildDEntries583, buildDEntries583_length rest]

private theorem buildCEntries583_length : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildCEntries583 xs h).length = (xs.filter fun s => s.2.2.isSome).length
  | [], _ => rfl
  | (_, _, none) :: rest, h => by simp [buildCEntries583, buildCEntries583_length rest]
  | (_, _, some _) :: rest, h => by simp [buildCEntries583, buildCEntries583_length rest]

private theorem allSpecs583_d_count :
    (allSpecs583.filter fun s => s.2.2.isNone).length = 225 := by
  decide +kernel

private theorem allSpecs583_c_count :
    (allSpecs583.filter fun s => s.2.2.isSome).length = 358 := by
  decide +kernel

theorem fastTangleRegistry583_strata :
    fastTangleRegistry583.D.length = 225 ∧
    fastTangleRegistry583.C.length = 358 :=
  ⟨by rw [fastTangleRegistry583, buildDEntries583_length, allSpecs583_d_count],
   by rw [fastTangleRegistry583, buildCEntries583_length, allSpecs583_c_count]⟩

theorem fastTangleRegistry583_total :
    fastTangleRegistry583.D.length + fastTangleRegistry583.C.length = 583 := by
  have ⟨hD, hC⟩ := fastTangleRegistry583_strata; omega

end FastTangleRegistry583

export FastTangleRegistry583 (
  fastTangleRegistry583
  fastTangleRegistry583_strata
  fastTangleRegistry583_total
)
