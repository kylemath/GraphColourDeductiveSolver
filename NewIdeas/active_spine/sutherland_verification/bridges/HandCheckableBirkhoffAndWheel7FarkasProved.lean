import HandCheckableBirkhoffAndWheel7Farkas
import UnconditionalI6CB2AndFanoE6

private theorem rangeAscAux_eq_aux : ∀ cur rem,
    HandCheckableBirkhoffAndWheel7Farkas.rangeAscAux cur rem = UnconditionalI6CB2AndFanoE6.rangeAscAux cur rem
  | _, 0 => rfl
  | cur, rem + 1 => congrArg (cur :: ·) (rangeAscAux_eq_aux (cur + 1) rem)

private theorem rangeAscAux_eq :
    HandCheckableBirkhoffAndWheel7Farkas.rangeAscAux = UnconditionalI6CB2AndFanoE6.rangeAscAux :=
  funext fun c => funext fun r => rangeAscAux_eq_aux c r

private theorem rangeNat_eq :
    HandCheckableBirkhoffAndWheel7Farkas.rangeNat = UnconditionalI6CB2AndFanoE6.rangeNat := by
  funext lo hi
  dsimp [HandCheckableBirkhoffAndWheel7Farkas.rangeNat, UnconditionalI6CB2AndFanoE6.rangeNat]
  simp only [rangeAscAux_eq]

private theorem genV4RingCols_step_eq : ∀ k prefs,
    HandCheckableBirkhoffAndWheel7Farkas.genV4RingCols.step k prefs =
      UnconditionalI6CB2AndFanoE6.genV4RingCols.step k prefs
  | 0, _ => rfl
  | k + 1, _ => genV4RingCols_step_eq k _

private theorem genV4RingCols_eq :
    HandCheckableBirkhoffAndWheel7Farkas.genV4RingCols = UnconditionalI6CB2AndFanoE6.genV4RingCols := by
  funext r
  dsimp [HandCheckableBirkhoffAndWheel7Farkas.genV4RingCols, UnconditionalI6CB2AndFanoE6.genV4RingCols]
  rw [genV4RingCols_step_eq]; try rfl

private theorem findSeed_eq (auts : List (List Nat)) (col : List Nat) : ∀ xs,
    HandCheckableBirkhoffAndWheel7Farkas.evalOrbitSchemaBWeight.findSeed auts col xs =
      UnconditionalI6CB2AndFanoE6.evalOrbitSchemaBWeight.findSeed auts col xs
  | [] => rfl
  | (_, _) :: rest => by
    dsimp [HandCheckableBirkhoffAndWheel7Farkas.evalOrbitSchemaBWeight.findSeed,
           UnconditionalI6CB2AndFanoE6.evalOrbitSchemaBWeight.findSeed]
    rw [findSeed_eq auts col rest]; try rfl

private theorem evalOrbitSchemaBWeight_eq :
    HandCheckableBirkhoffAndWheel7Farkas.evalOrbitSchemaBWeight =
      UnconditionalI6CB2AndFanoE6.evalOrbitSchemaBWeight :=
  funext fun auts => funext fun seeds => funext fun col => findSeed_eq auts col seeds

private theorem listTransitions_eq :
    HandCheckableBirkhoffAndWheel7Farkas.listTransitions = UnconditionalI6CB2AndFanoE6.listTransitions := by
  funext r th col
  dsimp [HandCheckableBirkhoffAndWheel7Farkas.listTransitions, UnconditionalI6CB2AndFanoE6.listTransitions]
  simp only [rangeNat_eq]; try rfl

private theorem listCubeCorner_eq :
    HandCheckableBirkhoffAndWheel7Farkas.listCubeCorner = UnconditionalI6CB2AndFanoE6.listCubeCorner := by
  funext r th col T lab s
  dsimp [HandCheckableBirkhoffAndWheel7Farkas.listCubeCorner, UnconditionalI6CB2AndFanoE6.listCubeCorner]
  simp only [rangeNat_eq]; try rfl

private theorem wheel7Auts_eq :
    HandCheckableBirkhoffAndWheel7Farkas.wheel7Auts = UnconditionalI6CB2AndFanoE6.wheel7Auts := by
  dsimp [HandCheckableBirkhoffAndWheel7Farkas.wheel7Auts, UnconditionalI6CB2AndFanoE6.wheel7Auts]
  simp only [rangeNat_eq]

private theorem verifyTwoConeSchemaBPure_eq :
    HandCheckableBirkhoffAndWheel7Farkas.verifyTwoConeSchemaBPure =
      UnconditionalI6CB2AndFanoE6.verifyTwoConeSchemaBPure := by
  funext r ext auts seeds
  dsimp [HandCheckableBirkhoffAndWheel7Farkas.verifyTwoConeSchemaBPure,
         UnconditionalI6CB2AndFanoE6.verifyTwoConeSchemaBPure]
  simp only [genV4RingCols_eq, evalOrbitSchemaBWeight_eq, listTransitions_eq, rangeNat_eq, listCubeCorner_eq]; try rfl

theorem HandCheckableBirkhoffAndWheel7FarkasProved.theoremProved :
    HandCheckableBirkhoffAndWheel7Farkas.Statement := by
  dsimp [HandCheckableBirkhoffAndWheel7Farkas.Statement]
  simp only [verifyTwoConeSchemaBPure_eq, wheel7Auts_eq]
  exact ⟨UnconditionalI6CB2AndFanoE6.birkhoff_diamond_9orbit_hand_checkable_twocone_farkas,
         UnconditionalI6CB2AndFanoE6.wheel7_single_orbit_twocone_farkas⟩
