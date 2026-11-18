import TangleTables74

/-! # TangleBatch01: Compositional Tangle Reducibility Certificates (49 configs) -/

namespace TangleCerts
open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap TangleEngine

def cf_9 : DCheck18.Conf :=
  { name := "3.1306806", r := 10, m := 7,
    ringAdj := #[#[0, 5], #[0, 1], #[3, 4, 5], #[5, 6], #[0, 8, 9], #[1, 2, 3], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6], #[1, 2], #[3, 4]] }
def word_9 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(5, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 1, 5],
             mTopMaps := #[#[5, 6]], mBotMaps := #[#[8, 9, 0]], mIntMaps := #[#[2, 1, 3, 4, 0]],
             rRingMap := #[6, 7, 8], rIntMap := #[3, 4, 6],
             polePairs := #[(2, 1), (3, 4)], owner := #[(1, 4), (0, 1), (0, 0), (1, 2), (1, 3), (0, 2), (2, 2)] } }
theorem emb_9 : checkWordEmbed dict74 word_9 cf_9 = true := by native_decide
theorem red_9 : tangleDReducible dict74 word_9 cf_9.r = true := by native_decide
def entry_9 : TangleDEntry :=
  mkLinearDEntry 9 dict74 word_9 cf_9 dict74_valid emb_9 red_9
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_34 : DCheck18.Conf :=
  { name := "126.363", r := 10, m := 6,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6], #[0, 8, 9], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5], #[3, 4]] }
def word_34 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 0], lIntMap := #[4, 3, 5],
             mTopMaps := #[#[0, 1, 2], #[0]], mBotMaps := #[#[6], #[4, 5, 6]], mIntMaps := #[#[3, 4, 0], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(4, 3), (0, 3), (0, 2)], owner := #[(1, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_34 : checkWordEmbed dict74 word_34 cf_34 = true := by native_decide
def ms_34 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_34 : checkMarkedWordEmbed dict74 word_34 ms_34 [] [(0, 3)] cf_34 = true := by native_decide
theorem red_34 : tangleCReducible dict74 word_34 ms_34 cf_34.r = true := by native_decide
def entry_34 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 34 dict74 word_34 ms_34 cf_34 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
      dict74_valid emb_34 memb_34 red_34 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_37 : DCheck18.Conf :=
  { name := "0.260517722", r := 9, m := 7,
    ringAdj := #[#[], #[0], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[0, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5, 6], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 1, 4, 6], #[1, 5]] }
def word_37 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[], rIdx := 2, rTau := true,
    emb := { lRingMap := #[0, 8, 7, 6, 5], lIntMap := #[5, 1, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[5, 4, 3, 2, 1, 0], rIntMap := #[1, 5, 0, 4, 2, 3],
             polePairs := #[(5, 1)], owner := #[(1, 2), (0, 1), (1, 4), (1, 5), (1, 3), (0, 0), (0, 2)] } }
theorem emb_37 : checkWordEmbed dict74 word_37 cf_37 = true := by native_decide
theorem red_37 : tangleDReducible dict74 word_37 cf_37.r = true := by native_decide
def entry_37 : TangleDEntry :=
  mkLinearDEntry 37 dict74 word_37 cf_37 dict74_valid emb_37 red_37
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_41 : DCheck18.Conf :=
  { name := "3.3686402", r := 11, m := 8,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5], #[0, 9, 10], #[1, 2, 3], #[5, 6, 7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_41 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(5, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 1, 5],
             mTopMaps := #[#[4, 5], #[5, 6, 7]], mBotMaps := #[#[9, 10, 0], #[0]], mIntMaps := #[#[2, 1, 3, 4, 0], #[4, 3, 6]],
             rRingMap := #[7, 8, 9], rIntMap := #[6, 4, 7],
             polePairs := #[(2, 1), (3, 4), (6, 4)], owner := #[(1, 4), (0, 1), (0, 0), (1, 2), (1, 3), (0, 2), (2, 2), (3, 2)] } }
theorem emb_41 : checkWordEmbed dict74 word_41 cf_41 = true := by native_decide
def ms_41 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(1, 4)], []],
    rEqR := [], rEqI := [] }
theorem memb_41 : checkMarkedWordEmbed dict74 word_41 ms_41 [] [(0, 1)] cf_41 = true := by native_decide
theorem red_41 : tangleCReducible dict74 word_41 ms_41 cf_41.r = true := by native_decide
def entry_41 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 41 dict74 word_41 ms_41 cf_41 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_41 memb_41 red_41 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_56 : DCheck18.Conf :=
  { name := "126.21786", r := 11, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_56 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(1, true), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 0], lIntMap := #[5, 4, 6],
             mTopMaps := #[#[0, 1], #[0], #[0]], mBotMaps := #[#[7], #[5, 6, 7], #[3, 4, 5]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_56 : checkWordEmbed dict74 word_56 cf_56 = true := by native_decide
theorem red_56 : tangleDReducible dict74 word_56 cf_56.r = true := by native_decide
def entry_56 : TangleDEntry :=
  mkLinearDEntry 56 dict74 word_56 cf_56 dict74_valid emb_56 red_56
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_73 : DCheck18.Conf :=
  { name := "126.431", r := 12, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[0, 11], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5, 6], #[3, 4, 6], #[4, 5]] }
def word_73 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8, 7], lIntMap := #[5, 4, 6],
             mTopMaps := #[#[7, 6], #[6], #[6, 5, 4]], mBotMaps := #[#[0], #[2, 1, 0], #[0]], mIntMaps := #[#[4, 5, 3], #[3, 4, 0], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 4), (3, 4), (3, 0), (2, 0)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_73 : checkWordEmbed dict74 word_73 cf_73 = true := by native_decide
def ms_73 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_73 : checkMarkedWordEmbed dict74 word_73 ms_73 [] [(2, 3)] cf_73 = true := by native_decide
theorem red_73 : tangleCReducible dict74 word_73 ms_73 cf_73.r = true := by native_decide
def entry_73 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 73 dict74 word_73 ms_73 cf_73 [] [(2, 3)] [0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_73 memb_73 red_73 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_92 : DCheck18.Conf :=
  { name := "182.1342980", r := 12, m := 10,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5], #[], #[0, 10, 11], #[1, 2, 3], #[5, 6], #[8, 9, 10], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7], #[0, 3, 5, 7, 8, 9], #[0, 4, 8], #[1, 2], #[3, 4, 9], #[4, 5, 9], #[4, 7, 8]] }
def word_92 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 24, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 1, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[4, 5, 6, 7, 8, 9, 10, 11, 0], rIntMap := #[2, 1, 0, 3, 4, 5, 7, 9, 8],
             polePairs := #[(2, 1)], owner := #[(1, 2), (0, 1), (0, 0), (1, 3), (1, 4), (1, 5), (0, 2), (1, 6), (1, 8), (1, 7)] } }
theorem emb_92 : checkWordEmbed dict74 word_92 cf_92 = true := by native_decide
theorem red_92 : tangleDReducible dict74 word_92 cf_92.r = true := by native_decide
def entry_92 : TangleDEntry :=
  mkLinearDEntry 92 dict74 word_92 cf_92 dict74_valid emb_92 red_92
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_100 : DCheck18.Conf :=
  { name := "126.22326", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7], #[0, 11, 12], #[9, 10, 11], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 7], #[0, 4, 6], #[4, 5, 7], #[4, 6]] }
def word_100 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, true), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11], lIntMap := #[6, 4, 7],
             mTopMaps := #[#[11, 12, 0], #[0, 1], #[0], #[0]], mBotMaps := #[#[7], #[7], #[5, 6, 7], #[3, 4, 5]], mIntMaps := #[#[4, 6, 5], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 4), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (0, 1), (1, 2), (0, 0), (0, 2)] } }
theorem emb_100 : checkWordEmbed dict74 word_100 cf_100 = true := by native_decide
def ms_100 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_100 : checkMarkedWordEmbed dict74 word_100 ms_100 [] [(0, 3)] cf_100 = true := by native_decide
theorem red_100 : tangleCReducible dict74 word_100 ms_100 cf_100.r = true := by native_decide
def entry_100 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 100 dict74 word_100 ms_100 cf_100 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_100 memb_100 red_100 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_117 : DCheck18.Conf :=
  { name := "122.207", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[0], #[7, 8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5, 6], #[3, 4, 6], #[4, 5]] }
def word_117 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 10, 9, 8, 7], lIntMap := #[5, 4, 6],
             mTopMaps := #[#[7, 6, 5], #[5], #[5, 4]], mBotMaps := #[#[0], #[2, 1, 0], #[0]], mIntMaps := #[#[4, 5, 3], #[3, 4, 0], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 4), (3, 4), (3, 0), (2, 0)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_117 : checkWordEmbed dict74 word_117 cf_117 = true := by native_decide
theorem red_117 : tangleDReducible dict74 word_117 cf_117.r = true := by native_decide
def entry_117 : TangleDEntry :=
  mkLinearDEntry 117 dict74 word_117 cf_117 dict74_valid emb_117 red_117
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_135 : DCheck18.Conf :=
  { name := "0.211701962", r := 11, m := 7,
    ringAdj := #[#[], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 1, 4, 6], #[4, 5]] }
def word_135 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[], rIdx := 2, rTau := false,
    emb := { lRingMap := #[5, 6, 7, 8, 9, 10, 0], lIntMap := #[5, 4, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5], rIntMap := #[5, 4, 0, 3, 1, 2],
             polePairs := #[(5, 4)], owner := #[(1, 2), (1, 4), (1, 5), (1, 3), (0, 1), (0, 0), (0, 2)] } }
theorem emb_135 : checkWordEmbed dict74 word_135 cf_135 = true := by native_decide
def ms_135 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [], rEqI := [(2, 4)] }
theorem memb_135 : checkMarkedWordEmbed dict74 word_135 ms_135 [] [(0, 1)] cf_135 = true := by native_decide
theorem red_135 : tangleCReducible dict74 word_135 ms_135 cf_135.r = true := by native_decide
def entry_135 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 135 dict74 word_135 ms_135 cf_135 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_135 memb_135 red_135 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_136 : DCheck18.Conf :=
  { name := "2.490806", r := 12, m := 7,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[8, 9, 10], #[0, 10, 11], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6], #[0, 4], #[3, 4]] }
def word_136 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[4]], mBotMaps := #[#[0], #[8, 9, 10, 11, 0]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4, 5]],
             rRingMap := #[6, 7, 8], rIntMap := #[3, 4, 6],
             polePairs := #[(2, 0), (3, 0), (3, 4)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (2, 3), (3, 2)] } }
theorem emb_136 : checkWordEmbed dict74 word_136 cf_136 = true := by native_decide
def ms_136 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_136 : checkMarkedWordEmbed dict74 word_136 ms_136 [] [(0, 3)] cf_136 = true := by native_decide
theorem red_136 : tangleCReducible dict74 word_136 ms_136 cf_136.r = true := by native_decide
def entry_136 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 136 dict74 word_136 ms_136 cf_136 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_136 memb_136 red_136 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_148 : DCheck18.Conf :=
  { name := "126.61682", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7], #[0, 10, 11], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_148 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[0], #[0, 1], #[0], #[0]], mBotMaps := #[#[6, 7], #[6], #[5, 6], #[3, 4, 5]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 6), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_148 : checkWordEmbed dict74 word_148 cf_148 = true := by native_decide
def ms_148 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_148 : checkMarkedWordEmbed dict74 word_148 ms_148 [] [(0, 3)] cf_148 = true := by native_decide
theorem red_148 : tangleCReducible dict74 word_148 ms_148 cf_148.r = true := by native_decide
def entry_148 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 148 dict74 word_148 ms_148 cf_148 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_148 memb_148 red_148 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_165 : DCheck18.Conf :=
  { name := "142.1324802", r := 13, m := 9,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3], #[6, 7], #[7, 8, 9], #[0, 11, 12], #[5, 6], #[9, 10, 11], #[3, 4, 5]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6, 8], #[0, 2, 6], #[0, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[2, 6]] }
def word_165 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(10, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8, 7], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[7, 6], #[6, 5]], mBotMaps := #[#[3, 2, 1, 0], #[2]], mIntMaps := #[#[4, 5, 3, 2, 0, 1], #[2, 3, 6]],
             rRingMap := #[5, 4, 3], rIntMap := #[6, 2, 8],
             polePairs := #[(4, 5), (3, 2), (6, 2)], owner := #[(1, 4), (1, 5), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2), (3, 2)] } }
theorem emb_165 : checkWordEmbed dict74 word_165 cf_165 = true := by native_decide
def ms_165 : MarkedSlotArgs :=
  { lEqR := [(4, 0), (6, 0), (0, 1), (2, 1)], lEqI := [],
    mEqT := #[[(0, 0)], []], mEqB := #[[(3, 1)], []], mEqI := #[[], []],
    rEqR := [], rEqI := [] }
theorem memb_165 : checkMarkedWordEmbed dict74 word_165 ms_165 [(0, 5), (7, 4), (9, 4), (11, 5)] [] cf_165 = true := by native_decide
theorem red_165 : tangleCReducible dict74 word_165 ms_165 cf_165.r = true := by native_decide
def entry_165 : TangleCEntryM :=
  mkLinearCEntryM 165 dict74 word_165 ms_165 cf_165 [(0, 5), (7, 4), (9, 4), (11, 5)] [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 5, 9, 10, 11, 12, 13, 14, 4, 15, 4, 16, 5, 17]
    dict74_valid emb_165 memb_165 red_165 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_174 : DCheck18.Conf :=
  { name := "186.1308120", r := 12, m := 10,
    ringAdj := #[#[0, 5], #[0, 1], #[3, 4, 5], #[5, 6, 7], #[], #[0, 10, 11], #[1, 2, 3], #[9], #[9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7, 9], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2], #[3, 4, 8, 9], #[4, 5, 7], #[3, 7]] }
def word_174 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(16, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[5, 6, 7]], mBotMaps := #[#[9, 10, 11, 0]], mIntMaps := #[#[2, 1, 3, 7, 0, 4, 5, 8]],
             rRingMap := #[7, 8, 9], rIntMap := #[3, 7, 9],
             polePairs := #[(2, 1), (3, 7)], owner := #[(1, 4), (0, 1), (0, 0), (1, 2), (1, 5), (1, 6), (0, 2), (1, 3), (1, 7), (2, 2)] } }
theorem emb_174 : checkWordEmbed dict74 word_174 cf_174 = true := by native_decide
theorem red_174 : tangleDReducible dict74 word_174 cf_174.r = true := by native_decide
def entry_174 : TangleDEntry :=
  mkLinearDEntry 174 dict74 word_174 cf_174 dict74_valid emb_174 red_174
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_185 : DCheck18.Conf :=
  { name := "126.12426", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[0], #[9, 10, 11], #[0, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_185 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[9, 8, 7], #[7], #[7, 6, 5], #[5, 4, 3]], mBotMaps := #[#[0], #[1, 0], #[0], #[0]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 0, 1],
             polePairs := #[(6, 5), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_185 : checkWordEmbed dict74 word_185 cf_185 = true := by native_decide
def ms_185 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_185 : checkMarkedWordEmbed dict74 word_185 ms_185 [] [(0, 3)] cf_185 = true := by native_decide
theorem red_185 : tangleCReducible dict74 word_185 ms_185 cf_185.r = true := by native_decide
def entry_185 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 185 dict74 word_185 ms_185 cf_185 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_185 memb_185 red_185 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_198 : DCheck18.Conf :=
  { name := "486.1028", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6, 7], #[7, 8], #[0, 11, 12], #[4, 5, 6], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_198 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, true), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[4, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[2, 3, 4]], mBotMaps := #[#[7, 8], #[7], #[6, 7], #[6]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[4, 5, 6], rIntMap := #[1, 2, 5],
             polePairs := #[(4, 6), (4, 3), (0, 3), (0, 2), (1, 2)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (5, 2), (0, 1), (0, 2)] } }
theorem emb_198 : checkWordEmbed dict74 word_198 cf_198 = true := by native_decide
def ms_198 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[(1, 2)], [], [(1, 2)], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_198 : checkMarkedWordEmbed dict74 word_198 ms_198 [(7, 2), (8, 3)] [(0, 2), (3, 4)] cf_198 = true := by native_decide
theorem red_198 : tangleCReducible dict74 word_198 ms_198 cf_198.r = true := by native_decide
def entry_198 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 198 dict74 word_198 ms_198 cf_198 [(7, 2), (8, 3)] [(0, 2), (3, 4)] [0, 1, 0, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 2, 13, 14, 15, 16]
      dict74_valid emb_198 memb_198 red_198 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_202 : DCheck18.Conf :=
  { name := "124.1324817", r := 14, m := 9,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2], #[6, 7, 8], #[8, 9, 10], #[0, 12, 13], #[2, 3, 4], #[10, 11, 12], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6, 8], #[0, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[3, 6]] }
def word_202 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(7, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 13, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1, 2], #[2, 3, 4]], mBotMaps := #[#[6, 7, 8], #[6]], mIntMaps := #[#[5, 4, 2, 3, 0, 1], #[3, 2, 6]],
             rRingMap := #[4, 5, 6], rIntMap := #[6, 3, 8],
             polePairs := #[(5, 4), (2, 3), (6, 3)], owner := #[(1, 4), (1, 5), (1, 2), (1, 3), (0, 1), (0, 0), (2, 2), (0, 2), (3, 2)] } }
theorem emb_202 : checkWordEmbed dict74 word_202 cf_202 = true := by native_decide
def ms_202 : MarkedSlotArgs :=
  { lEqR := [(4, 0), (6, 0), (0, 1), (2, 1)], lEqI := [],
    mEqT := #[[(0, 0)], []], mEqB := #[[(2, 1)], []], mEqI := #[[], []],
    rEqR := [], rEqI := [] }
theorem memb_202 : checkMarkedWordEmbed dict74 word_202 ms_202 [(0, 5), (8, 4), (10, 4), (12, 5)] [] cf_202 = true := by native_decide
theorem red_202 : tangleCReducible dict74 word_202 ms_202 cf_202.r = true := by native_decide
def entry_202 : TangleCEntryM :=
  mkLinearCEntryM 202 dict74 word_202 ms_202 cf_202 [(0, 5), (8, 4), (10, 4), (12, 5)] [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 5, 9, 10, 11, 12, 13, 14, 15, 4, 16, 4, 17, 5, 18]
    dict74_valid emb_202 memb_202 red_202 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_228 : DCheck18.Conf :=
  { name := "149.22086", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[8, 9], #[9, 10], #[0, 12, 13], #[6, 7, 8], #[10, 11, 12], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6, 8], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[2, 6]] }
def word_228 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, false), (8, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 13, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1], #[0], #[1, 2, 3, 4], #[3]], mBotMaps := #[#[9], #[8, 9], #[8], #[6, 7, 8]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[3, 0, 2, 1], #[2, 3, 6]],
             rRingMap := #[4, 5, 6], rIntMap := #[2, 6, 8],
             polePairs := #[(5, 4), (0, 4), (0, 3), (2, 3), (2, 6)], owner := #[(1, 2), (3, 3), (3, 2), (2, 2), (0, 1), (0, 0), (4, 2), (0, 2), (5, 2)] } }
theorem emb_228 : checkWordEmbed dict74 word_228 cf_228 = true := by native_decide
def ms_228 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_228 : checkMarkedWordEmbed dict74 word_228 ms_228 [] [(0, 3)] cf_228 = true := by native_decide
theorem red_228 : tangleCReducible dict74 word_228 ms_228 cf_228.r = true := by native_decide
def entry_228 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 228 dict74 word_228 ms_228 cf_228 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_228 memb_228 red_228 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_248 : DCheck18.Conf :=
  { name := "140.3682802", r := 13, m := 9,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3, 4], #[6, 7], #[7, 8], #[0, 11, 12], #[4, 5, 6], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6], #[0, 5, 7], #[0, 4, 7, 8], #[2, 3], #[4, 5, 8], #[5, 7]] }
def word_248 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (11, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 7, 8],
             mTopMaps := #[#[0], #[0, 1, 2, 3, 4]], mBotMaps := #[#[7, 8], #[6, 7]], mIntMaps := #[#[5, 7, 4], #[4, 5, 3, 2, 0, 1]],
             rRingMap := #[4, 5, 6], rIntMap := #[2, 3, 6],
             polePairs := #[(5, 7), (5, 4), (2, 3)], owner := #[(2, 4), (2, 5), (2, 3), (2, 2), (1, 2), (0, 0), (3, 2), (0, 1), (0, 2)] } }
theorem emb_248 : checkWordEmbed dict74 word_248 cf_248 = true := by native_decide
def ms_248 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[], [(2, 4)]],
    rEqR := [], rEqI := [] }
theorem memb_248 : checkMarkedWordEmbed dict74 word_248 ms_248 [] [(0, 3)] cf_248 = true := by native_decide
theorem red_248 : tangleCReducible dict74 word_248 ms_248 cf_248.r = true := by native_decide
def entry_248 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 248 dict74 word_248 ms_248 cf_248 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_248 memb_248 red_248 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_250 : DCheck18.Conf :=
  { name := "0.262728362", r := 12, m := 8,
    ringAdj := #[#[], #[0], #[0, 1, 2], #[2, 3, 4], #[6, 7, 8], #[8, 9, 10], #[4, 5, 6], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5, 7], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6], #[0, 1, 4, 7], #[3, 4], #[1, 5]] }
def word_250 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(23, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[5, 1, 7],
             mTopMaps := #[#[8, 7, 6]], mBotMaps := #[#[4, 3, 2, 1, 0]], mIntMaps := #[#[5, 1, 4, 3, 0, 2]],
             rRingMap := #[6, 5, 4], rIntMap := #[4, 3, 6],
             polePairs := #[(5, 1), (4, 3)], owner := #[(1, 4), (0, 1), (1, 5), (1, 3), (1, 2), (0, 0), (2, 2), (0, 2)] } }
theorem emb_250 : checkWordEmbed dict74 word_250 cf_250 = true := by native_decide
def ms_250 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(1, 4)]],
    rEqR := [], rEqI := [] }
theorem memb_250 : checkMarkedWordEmbed dict74 word_250 ms_250 [] [(0, 1)] cf_250 = true := by native_decide
theorem red_250 : tangleCReducible dict74 word_250 ms_250 cf_250.r = true := by native_decide
def entry_250 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 250 dict74 word_250 ms_250 cf_250 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_250 memb_250 red_250 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_263 : DCheck18.Conf :=
  { name := "196.8406", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 12], #[2, 3, 4], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2], #[4, 5]] }
def word_263 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, true), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[8], #[8, 7, 6], #[6, 5, 4], #[4]], mBotMaps := #[#[1, 0], #[0], #[0], #[2, 1]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 1, 6],
             polePairs := #[(4, 5), (4, 0), (3, 0), (2, 0), (2, 1)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (5, 2), (0, 2)] } }
theorem emb_263 : checkWordEmbed dict74 word_263 cf_263 = true := by native_decide
def ms_263 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [(2, 2)], [(0, 0)]], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [(0, 0)], rEqI := [] }
theorem memb_263 : checkMarkedWordEmbed dict74 word_263 ms_263 [(4, 2)] [(0, 2)] cf_263 = true := by native_decide
theorem red_263 : tangleCReducible dict74 word_263 ms_263 cf_263.r = true := by native_decide
def entry_263 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 263 dict74 word_263 ms_263 cf_263 [(4, 2)] [(0, 2)] [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_263 memb_263 red_263 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_276 : DCheck18.Conf :=
  { name := "124.511217", r := 14, m := 10,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2], #[6, 7, 8], #[8, 9, 10], #[0, 13], #[2, 3, 4], #[12, 13], #[4, 5, 6], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6, 8], #[0, 5, 7, 9], #[0, 4, 7], #[2, 3, 8], #[4, 5, 9], #[3, 6], #[4, 7]] }
def word_276 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (7, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[13, 12, 11, 10, 9, 8], lIntMap := #[4, 7, 9],
             mTopMaps := #[#[8], #[8, 7, 6], #[6]], mBotMaps := #[#[0, 13], #[2, 1, 0], #[4, 3, 2]], mIntMaps := #[#[4, 7, 5], #[5, 4, 2, 3, 0, 1], #[3, 2, 6]],
             rRingMap := #[6, 5, 4], rIntMap := #[3, 6, 8],
             polePairs := #[(4, 7), (4, 5), (3, 2), (3, 6)], owner := #[(2, 4), (2, 5), (2, 2), (2, 3), (0, 0), (1, 2), (3, 2), (0, 1), (4, 2), (0, 2)] } }
theorem emb_276 : checkWordEmbed dict74 word_276 cf_276 = true := by native_decide
def ms_276 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(4, 5)], []],
    rEqR := [], rEqI := [] }
theorem memb_276 : checkMarkedWordEmbed dict74 word_276 ms_276 [] [(0, 1)] cf_276 = true := by native_decide
theorem red_276 : tangleCReducible dict74 word_276 ms_276 cf_276.r = true := by native_decide
def entry_276 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 276 dict74 word_276 ms_276 cf_276 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_276 memb_276 red_276 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_291 : DCheck18.Conf :=
  { name := "128.62822", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[6], #[6, 7, 8], #[0, 12, 13], #[4, 5, 6], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7, 8], #[2, 3], #[4, 5, 8], #[5, 7]] }
def word_291 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(4, false), (0, false), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 13, 12], #[0]], mBotMaps := #[#[6, 5, 4], #[8, 7, 6], #[6], #[10, 9, 8]], mIntMaps := #[#[0, 2, 3, 6], #[0, 3, 4], #[4, 0, 5], #[5, 4, 7]],
             rRingMap := #[12, 11, 10], rIntMap := #[5, 7, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 7)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (1, 3), (4, 2), (5, 2)] } }
theorem emb_291 : checkWordEmbed dict74 word_291 cf_291 = true := by native_decide
def ms_291 : MarkedSlotArgs :=
  { lEqR := [(4, 0)], lEqI := [],
    mEqT := #[[(0, 0)], [(0, 0)], [(0, 1)], []], mEqB := #[[], [(0, 2)], [], [(2, 1)]], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_291 : checkMarkedWordEmbed dict74 word_291 ms_291 [(0, 0), (8, 4)] [(0, 3), (4, 5)] cf_291 = true := by native_decide
theorem red_291 : tangleCReducible dict74 word_291 ms_291 cf_291.r = true := by native_decide
def entry_291 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 291 dict74 word_291 ms_291 cf_291 [(0, 0), (8, 4)] [(0, 3), (4, 5)] [0, 1, 2, 0, 3, 3, 4, 5, 6, 0, 7, 8, 9, 10, 11, 12, 13, 3, 14, 15, 16, 17, 18]
      dict74_valid emb_291 memb_291 red_291 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_306 : DCheck18.Conf :=
  { name := "184.3686417", r := 14, m := 11,
    ringAdj := #[#[0, 7], #[0, 1], #[], #[5, 6, 7], #[7, 8], #[0, 12, 13], #[1, 2], #[2, 3], #[8, 9, 10], #[3, 4, 5], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 7, 9], #[0, 5, 8], #[0, 4, 8, 10], #[1, 2, 7], #[2, 3, 6, 9], #[4, 5, 10], #[3, 7], #[5, 8]] }
def word_306 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (32, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 13, 0], lIntMap := #[5, 8, 10],
             mTopMaps := #[#[0], #[0, 1, 2, 3]], mBotMaps := #[#[7, 8], #[5, 6, 7]], mIntMaps := #[#[5, 8, 4], #[4, 5, 3, 7, 0, 2, 1, 6]],
             rRingMap := #[3, 4, 5], rIntMap := #[7, 3, 9],
             polePairs := #[(5, 8), (5, 4), (7, 3)], owner := #[(2, 4), (2, 6), (2, 5), (2, 2), (1, 2), (0, 0), (2, 7), (2, 3), (0, 1), (3, 2), (0, 2)] } }
theorem emb_306 : checkWordEmbed dict74 word_306 cf_306 = true := by native_decide
def ms_306 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[], [(4, 6)]],
    rEqR := [], rEqI := [] }
theorem memb_306 : checkMarkedWordEmbed dict74 word_306 ms_306 [] [(0, 1)] cf_306 = true := by native_decide
theorem red_306 : tangleCReducible dict74 word_306 ms_306 cf_306.r = true := by native_decide
def entry_306 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 306 dict74 word_306 ms_306 cf_306 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
      dict74_valid emb_306 memb_306 red_306 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_320 : DCheck18.Conf :=
  { name := "1322.1040", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[7], #[7, 8, 9], #[0, 12, 13], #[6, 7], #[9, 10], #[10, 11, 12], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5, 8], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2, 8], #[3, 4, 7], #[4, 6], #[1, 5]] }
def word_320 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (0, false), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 6, 5, 4, 3, 2], lIntMap := #[1, 5, 8],
             mTopMaps := #[#[2], #[2, 1, 0], #[0], #[0, 13, 12], #[0]], mBotMaps := #[#[7], #[7], #[9, 8, 7], #[7], #[10, 9]], mIntMaps := #[#[1, 5, 2], #[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6]],
             rRingMap := #[12, 11, 10], rIntMap := #[4, 6, 7],
             polePairs := #[(1, 5), (1, 2), (0, 2), (0, 3), (4, 3), (4, 6)], owner := #[(2, 2), (0, 0), (1, 2), (3, 2), (4, 2), (0, 1), (5, 2), (6, 2), (0, 2)] } }
theorem emb_320 : checkWordEmbed dict74 word_320 cf_320 = true := by native_decide
def ms_320 : MarkedSlotArgs :=
  { lEqR := [(5, 0)], lEqI := [],
    mEqT := #[[(0, 0)], [(0, 1), (2, 2)], [(0, 0)], [(0, 1)], []], mEqB := #[[], [], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_320 : checkMarkedWordEmbed dict74 word_320 ms_320 [(0, 0), (2, 1)] [(0, 3), (1, 2)] cf_320 = true := by native_decide
theorem red_320 : tangleCReducible dict74 word_320 ms_320 cf_320.r = true := by native_decide
def entry_320 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 320 dict74 word_320 ms_320 cf_320 [(0, 0), (2, 1)] [(0, 3), (1, 2)] [0, 1, 1, 0, 2, 3, 4, 5, 6, 0, 7, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_320 memb_320 red_320 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_325 : DCheck18.Conf :=
  { name := "7322.442802", r := 10, m := 8,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3], #[3, 4], #[4, 5, 6], #[6, 7], #[0, 9], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3], #[0, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_325 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 6, rTau := false,
    emb := { lRingMap := #[0, 9, 8, 7, 6], lIntMap := #[5, 6, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[6, 5, 4, 3, 2, 1, 0], rIntMap := #[5, 6, 0, 4, 3, 2, 1],
             polePairs := #[(5, 6)], owner := #[(1, 2), (1, 6), (1, 5), (1, 4), (1, 3), (0, 0), (0, 1), (0, 2)] } }
theorem emb_325 : checkWordEmbed dict74 word_325 cf_325 = true := by native_decide
theorem red_325 : tangleDReducible dict74 word_325 cf_325.r = true := by native_decide
def entry_325 : TangleDEntry :=
  mkLinearDEntry 325 dict74 word_325 cf_325 dict74_valid emb_325 red_325
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_338 : DCheck18.Conf :=
  { name := "7386.126", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4], #[6, 7], #[7, 8, 9], #[0, 9, 10], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5], #[0, 4], #[2, 3]] }
def word_338 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (4, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 0, 1, 2], lIntMap := #[0, 4, 5],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[6, 7], #[4, 5, 6]], mIntMaps := #[#[0, 4, 3], #[0, 3, 2, 6]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 4), (0, 3), (0, 2)], owner := #[(0, 0), (3, 2), (2, 2), (1, 2), (0, 1), (0, 2), (2, 3)] } }
theorem emb_338 : checkWordEmbed dict74 word_338 cf_338 = true := by native_decide
def ms_338 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_338 : checkMarkedWordEmbed dict74 word_338 ms_338 [] [(3, 4)] cf_338 = true := by native_decide
theorem red_338 : tangleCReducible dict74 word_338 ms_338 cf_338.r = true := by native_decide
def entry_338 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 338 dict74 word_338 ms_338 cf_338 [] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_338 memb_338 red_338 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_357 : DCheck18.Conf :=
  { name := "7566.363", r := 12, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_357 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 0], lIntMap := #[5, 4, 6],
             mTopMaps := #[#[0, 1, 2], #[0], #[0]], mBotMaps := #[#[8], #[6, 7, 8], #[4, 5, 6]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_357 : checkWordEmbed dict74 word_357 cf_357 = true := by native_decide
def ms_357 : MarkedSlotArgs :=
  { lEqR := [(0, 1)], lEqI := [(0, 1)],
    mEqT := #[[], [], []], mEqB := #[[(0, 0)], [(2, 1)], [(2, 2)]], mEqI := #[[(0, 1)], [], [(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_357 : checkMarkedWordEmbed dict74 word_357 ms_357 [(6, 2), (8, 4)] [(0, 2), (4, 5)] cf_357 = true := by native_decide
theorem red_357 : tangleCReducible dict74 word_357 ms_357 cf_357.r = true := by native_decide
def entry_357 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 357 dict74 word_357 ms_357 cf_357 [(6, 2), (8, 4)] [(0, 2), (4, 5)] [0, 1, 0, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11, 3, 12, 13, 14]
      dict74_valid emb_357 memb_357 red_357 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_373 : DCheck18.Conf :=
  { name := "7563.1306806", r := 13, m := 9,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3, 4], #[4], #[6, 7, 8], #[8, 9], #[0, 11, 12], #[4, 5, 6], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 7], #[0, 6, 8], #[0, 5, 8], #[3, 4], #[5, 6]] }
def word_373 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(24, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[6, 5, 8],
             mTopMaps := #[#[0, 1, 2, 3, 4]], mBotMaps := #[#[6, 7, 8]], mIntMaps := #[#[5, 6, 4, 3, 0, 2, 1]],
             rRingMap := #[4, 5, 6], rIntMap := #[3, 4, 7],
             polePairs := #[(6, 5), (3, 4)], owner := #[(1, 4), (1, 6), (1, 5), (1, 3), (1, 2), (0, 1), (0, 0), (2, 2), (0, 2)] } }
theorem emb_373 : checkWordEmbed dict74 word_373 cf_373 = true := by native_decide
def ms_373 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(3, 4)]],
    rEqR := [], rEqI := [] }
theorem memb_373 : checkMarkedWordEmbed dict74 word_373 ms_373 [] [(0, 3)] cf_373 = true := by native_decide
theorem red_373 : tangleCReducible dict74 word_373 ms_373 cf_373.r = true := by native_decide
def entry_373 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 373 dict74 word_373 ms_373 cf_373 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_373 memb_373 red_373 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_375 : DCheck18.Conf :=
  { name := "7384.1306806", r := 12, m := 10,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2], #[], #[5, 6, 7], #[7, 8], #[0, 10, 11], #[2, 3], #[3, 4, 5], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7, 8], #[0, 3, 8], #[0, 6, 9], #[0, 5, 9], #[2, 3, 8], #[3, 4, 7], #[5, 6]] }
def word_375 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 14, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[6, 5, 9],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6, 7], rIntMap := #[6, 5, 0, 1, 2, 3, 4, 7, 8],
             polePairs := #[(6, 5)], owner := #[(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (0, 1), (0, 0), (1, 7), (1, 8), (0, 2)] } }
theorem emb_375 : checkWordEmbed dict74 word_375 cf_375 = true := by native_decide
theorem red_375 : tangleDReducible dict74 word_375 cf_375.r = true := by native_decide
def entry_375 : TangleDEntry :=
  mkLinearDEntry 375 dict74 word_375 cf_375 dict74_valid emb_375 red_375
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_399 : DCheck18.Conf :=
  { name := "11160.1310591", r := 13, m := 11,
    ringAdj := #[#[0, 5], #[0, 1], #[3, 4, 5], #[5, 6, 7], #[], #[], #[0, 11, 12], #[1, 2, 3], #[7, 8, 9], #[9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 7], #[0, 4, 8], #[0, 3, 5, 8, 9], #[0, 4, 6, 9, 10], #[0, 5, 10], #[1, 2], #[3, 4, 9], #[4, 5, 8, 10], #[5, 6, 9]] }
def word_399 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 17, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 1, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[5, 6, 7, 8, 9, 10, 11, 12, 0], rIntMap := #[2, 1, 0, 3, 4, 5, 6, 8, 9, 10],
             polePairs := #[(2, 1)], owner := #[(1, 2), (0, 1), (0, 0), (1, 3), (1, 4), (1, 5), (1, 6), (0, 2), (1, 7), (1, 8), (1, 9)] } }
theorem emb_399 : checkWordEmbed dict74 word_399 cf_399 = true := by native_decide
theorem red_399 : tangleDReducible dict74 word_399 cf_399.r = true := by native_decide
def entry_399 : TangleDEntry :=
  mkLinearDEntry 399 dict74 word_399 cf_399 dict74_valid emb_399 red_399
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_404 : DCheck18.Conf :=
  { name := "7322.1023", r := 11, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6], #[0, 9, 10], #[6, 7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_404 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (1, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 10, 0], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[0]], mBotMaps := #[#[6], #[6], #[5, 6], #[4, 5]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 6), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_404 : checkWordEmbed dict74 word_404 cf_404 = true := by native_decide
theorem red_404 : tangleDReducible dict74 word_404 cf_404.r = true := by native_decide
def entry_404 : TangleDEntry :=
  mkLinearDEntry 404 dict74 word_404 cf_404 dict74_valid emb_404 red_404
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_408 : DCheck18.Conf :=
  { name := "7323.442817", r := 12, m := 10,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3], #[3], #[6, 7, 8], #[8, 9], #[0, 11], #[3, 4], #[9, 10, 11], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 7, 9], #[0, 6, 8], #[0, 5, 8], #[3, 4, 9], #[5, 6], #[4, 7]] }
def word_408 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(15, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[5, 6, 8],
             mTopMaps := #[#[8, 7, 6], #[6]], mBotMaps := #[#[3, 2, 1, 0], #[4, 3]], mIntMaps := #[#[5, 6, 4, 3, 0, 2, 1], #[4, 3, 7]],
             rRingMap := #[6, 5, 4], rIntMap := #[4, 7, 9],
             polePairs := #[(5, 6), (4, 3), (4, 7)], owner := #[(1, 4), (1, 6), (1, 5), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2), (3, 2)] } }
theorem emb_408 : checkWordEmbed dict74 word_408 cf_408 = true := by native_decide
theorem red_408 : tangleDReducible dict74 word_408 cf_408.r = true := by native_decide
def entry_408 : TangleDEntry :=
  mkLinearDEntry 408 dict74 word_408 cf_408 dict74_valid emb_408 red_408
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_420 : DCheck18.Conf :=
  { name := "7326.1023", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7], #[0, 10, 11], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_420 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (0, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[0]], mBotMaps := #[#[7], #[7], #[5, 6, 7], #[4, 5]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 6), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_420 : checkWordEmbed dict74 word_420 cf_420 = true := by native_decide
theorem red_420 : tangleDReducible dict74 word_420 cf_420.r = true := by native_decide
def entry_420 : TangleDEntry :=
  mkLinearDEntry 420 dict74 word_420 cf_420 dict74_valid emb_420 red_420
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_441 : DCheck18.Conf :=
  { name := "8403.442806", r := 12, m := 10,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3, 4], #[], #[6, 7, 8], #[8, 9], #[0, 11], #[4, 5], #[5, 6], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7, 8], #[0, 3, 8], #[0, 6, 9], #[0, 5, 9], #[2, 3, 8], #[3, 4, 7], #[5, 6]] }
def word_441 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 23, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 0], lIntMap := #[6, 5, 9],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6, 7, 8], rIntMap := #[6, 5, 0, 1, 2, 3, 4, 7, 8],
             polePairs := #[(6, 5)], owner := #[(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (0, 1), (0, 0), (1, 7), (1, 8), (0, 2)] } }
theorem emb_441 : checkWordEmbed dict74 word_441 cf_441 = true := by native_decide
def ms_441 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [], rEqI := [(2, 5)] }
theorem memb_441 : checkMarkedWordEmbed dict74 word_441 ms_441 [] [(0, 3)] cf_441 = true := by native_decide
theorem red_441 : tangleCReducible dict74 word_441 ms_441 cf_441.r = true := by native_decide
def entry_441 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 441 dict74 word_441 ms_441 cf_441 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_441 memb_441 red_441 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_453 : DCheck18.Conf :=
  { name := "7562.149", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7, 8], #[0, 12], #[10, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 7], #[0, 4, 6], #[4, 5, 7], #[4, 6]] }
def word_453 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (0, true), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 12], lIntMap := #[6, 4, 7],
             mTopMaps := #[#[12, 0], #[0, 1, 2], #[0], #[0]], mBotMaps := #[#[7], #[7], #[6, 7], #[4, 5, 6]], mIntMaps := #[#[4, 6, 5], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 4), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (0, 1), (1, 2), (0, 0), (0, 2)] } }
theorem emb_453 : checkWordEmbed dict74 word_453 cf_453 = true := by native_decide
def ms_453 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [(1, 2)], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_453 : checkMarkedWordEmbed dict74 word_453 ms_453 [(7, 3)] [(0, 3), (4, 5)] cf_453 = true := by native_decide
theorem red_453 : tangleCReducible dict74 word_453 ms_453 cf_453.r = true := by native_decide
def entry_453 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 453 dict74 word_453 ms_453 cf_453 [(7, 3)] [(0, 3), (4, 5)] [0, 1, 2, 0, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 14, 15, 16, 17]
      dict74_valid emb_453 memb_453 red_453 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_468 : DCheck18.Conf :=
  { name := "8406.363", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[8, 9], #[9], #[0, 11, 12], #[6, 7, 8], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_468 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1, 2], #[0], #[0]], mBotMaps := #[#[9], #[8, 9], #[4, 5, 6, 7, 8]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2, 6]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (3, 3), (0, 2)] } }
theorem emb_468 : checkWordEmbed dict74 word_468 cf_468 = true := by native_decide
def ms_468 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[(0, 2), (2, 2)], [(0, 0)], [(0, 0)]], mEqB := #[[], [], [(0, 2)]], mEqI := #[[], [], [(0, 2)]],
    rEqR := [(0, 0), (2, 1)], rEqI := [(0, 1)] }
theorem memb_468 : checkMarkedWordEmbed dict74 word_468 ms_468 [(0, 0), (2, 0), (4, 2)] [(0, 2)] cf_468 = true := by native_decide
theorem red_468 : tangleCReducible dict74 word_468 ms_468 cf_468.r = true := by native_decide
def entry_468 : TangleCEntryM :=
  mkLinearCEntryM 468 dict74 word_468 ms_468 cf_468 [(0, 0), (2, 0), (4, 2)] [(0, 2)] [0, 1, 0, 2, 3, 4, 5, 6, 0, 7, 0, 8, 0, 9, 10, 11, 12, 13, 14, 15, 16]
    dict74_valid emb_468 memb_468 red_468 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_482 : DCheck18.Conf :=
  { name := "11762.22082", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7], #[7, 8], #[8, 9], #[0, 11, 12], #[2, 3, 4], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 3, 7], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 8], #[0, 5, 8], #[1, 2], #[5, 6]] }
def word_482 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (1, true), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5, 6], lIntMap := #[2, 1, 7],
             mTopMaps := #[#[4], #[6, 7], #[7, 8], #[8, 9], #[8]], mBotMaps := #[#[0, 1], #[0], #[0], #[0], #[11, 12, 0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[9, 10, 11], rIntMap := #[5, 6, 8],
             polePairs := #[(2, 1), (2, 0), (3, 0), (4, 0), (5, 0), (5, 6)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (4, 2), (5, 2), (0, 2), (6, 2)] } }
theorem emb_482 : checkWordEmbed dict74 word_482 cf_482 = true := by native_decide
theorem red_482 : tangleDReducible dict74 word_482 cf_482.r = true := by native_decide
def entry_482 : TangleDEntry :=
  mkLinearDEntry 482 dict74 word_482 cf_482 dict74_valid emb_482 red_482
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_494 : DCheck18.Conf :=
  { name := "126.456306", r := 14, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[11, 12], #[0, 12, 13], #[10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7, 8], #[0, 4, 6, 7], #[0, 5], #[4, 5, 8], #[4, 7]] }
def word_494 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (4, false), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[11, 10, 9, 8, 7, 6], lIntMap := #[4, 7, 8],
             mTopMaps := #[#[6], #[6], #[6, 5, 4], #[4, 3, 2]], mBotMaps := #[#[12, 11], #[0, 13, 12], #[0], #[0]], mIntMaps := #[#[4, 7, 5], #[4, 5, 0, 6], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(4, 7), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (0, 0), (1, 2), (2, 3), (0, 1), (0, 2)] } }
theorem emb_494 : checkWordEmbed dict74 word_494 cf_494 = true := by native_decide
theorem red_494 : tangleDReducible dict74 word_494 cf_494.r = true := by native_decide
def entry_494 : TangleDEntry :=
  mkLinearDEntry 494 dict74 word_494 cf_494 dict74_valid emb_494 red_494
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_507 : DCheck18.Conf :=
  { name := "8823.364", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[], #[], #[0, 10, 11], #[6, 7, 8], #[8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[2, 3, 7], #[3, 4, 6, 8], #[4, 5, 7]] }
def word_507 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[], rIdx := 19, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 11, 10, 9, 8, 7, 6], rIntMap := #[0, 2, 3, 6, 5, 4, 7, 8],
             polePairs := #[(0, 2)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (1, 5), (1, 4), (1, 3), (1, 6), (1, 7)] } }
theorem emb_507 : checkWordEmbed dict74 word_507 cf_507 = true := by native_decide
def ms_507 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [], rEqI := [(0, 2)] }
theorem memb_507 : checkMarkedWordEmbed dict74 word_507 ms_507 [] [(0, 3)] cf_507 = true := by native_decide
theorem red_507 : tangleCReducible dict74 word_507 ms_507 cf_507.r = true := by native_decide
def entry_507 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 507 dict74 word_507 ms_507 cf_507 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_507 memb_507 red_507 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_508 : DCheck18.Conf :=
  { name := "8946.363", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[9, 10], #[10], #[0, 12, 13], #[7, 8, 9], #[10, 11, 12], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6, 8], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[2, 6]] }
def word_508 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (3, false), (2, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 5, 6, 7, 8, 9], lIntMap := #[6, 2, 8],
             mTopMaps := #[#[9, 10], #[9], #[10], #[10]], mBotMaps := #[#[4], #[0, 1, 2, 3, 4], #[0], #[12, 13, 0]], mIntMaps := #[#[2, 6, 3], #[3, 2, 0, 1], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[10, 11, 12], rIntMap := #[4, 5, 7],
             polePairs := #[(6, 2), (3, 2), (3, 0), (4, 0), (4, 5)], owner := #[(2, 2), (2, 3), (0, 1), (1, 2), (3, 2), (4, 2), (0, 0), (5, 2), (0, 2)] } }
theorem emb_508 : checkWordEmbed dict74 word_508 cf_508 = true := by native_decide
def ms_508 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_508 : checkMarkedWordEmbed dict74 word_508 ms_508 [] [(0, 3)] cf_508 = true := by native_decide
theorem red_508 : tangleCReducible dict74 word_508 ms_508 cf_508.r = true := by native_decide
def entry_508 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 508 dict74 word_508 ms_508 cf_508 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_508 memb_508 red_508 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_528 : DCheck18.Conf :=
  { name := "11762.8402", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7], #[7, 8], #[8, 9, 10], #[0, 12], #[2, 3, 4], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 3, 7], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 8], #[0, 5, 8], #[1, 2], #[5, 6]] }
def word_528 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (1, true), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[5, 6, 8],
             mTopMaps := #[#[8], #[8, 7], #[7, 6], #[6, 5, 4], #[4]], mBotMaps := #[#[1, 0], #[0], #[0], #[0], #[2, 1]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 1, 7],
             polePairs := #[(5, 6), (5, 0), (4, 0), (3, 0), (2, 0), (2, 1)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (6, 2), (0, 2)] } }
theorem emb_528 : checkWordEmbed dict74 word_528 cf_528 = true := by native_decide
theorem red_528 : tangleDReducible dict74 word_528 cf_528.r = true := by native_decide
def entry_528 : TangleDEntry :=
  mkLinearDEntry 528 dict74 word_528 cf_528 dict74_valid emb_528 red_528
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_543 : DCheck18.Conf :=
  { name := "11762.22802", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7], #[7, 8], #[8, 9, 10], #[0, 12, 13], #[2, 3, 4], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 3, 7], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 8], #[0, 5, 8], #[1, 2], #[5, 6]] }
def word_543 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (1, true), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5, 6], lIntMap := #[2, 1, 7],
             mTopMaps := #[#[4], #[6, 7], #[7, 8], #[8, 9, 10], #[8]], mBotMaps := #[#[0, 1], #[0], #[0], #[0], #[12, 13, 0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[10, 11, 12], rIntMap := #[5, 6, 8],
             polePairs := #[(2, 1), (2, 0), (3, 0), (4, 0), (5, 0), (5, 6)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (4, 2), (5, 2), (0, 2), (6, 2)] } }
theorem emb_543 : checkWordEmbed dict74 word_543 cf_543 = true := by native_decide
def ms_543 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_543 : checkMarkedWordEmbed dict74 word_543 ms_543 [] [(0, 3)] cf_543 = true := by native_decide
theorem red_543 : tangleCReducible dict74 word_543 ms_543 cf_543.r = true := by native_decide
def entry_543 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 543 dict74 word_543 ms_543 cf_543 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_543 memb_543 red_543 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_577 : DCheck18.Conf :=
  { name := "439326.363", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_577 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (1, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[0, 1, 2], #[0], #[0], #[0]], mBotMaps := #[#[8], #[6, 7, 8], #[5, 6], #[4, 5]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 5), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_577 : checkWordEmbed dict74 word_577 cf_577 = true := by native_decide
theorem red_577 : tangleDReducible dict74 word_577 cf_577.r = true := by native_decide
def entry_577 : TangleDEntry :=
  mkLinearDEntry 577 dict74 word_577 cf_577 dict74_valid emb_577 red_577
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_583 : DCheck18.Conf :=
  { name := "443166.126", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4], #[6, 7], #[7, 8, 9], #[9, 10, 11], #[0, 11, 12], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7], #[0, 3, 5], #[0, 4, 6], #[0, 5], #[2, 3]] }
def word_583 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(0, false), (1, false), (4, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 0, 1, 2], lIntMap := #[0, 5, 6],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[7, 8, 9], #[6, 7], #[4, 5, 6]], mIntMaps := #[#[0, 5, 4], #[0, 4, 3], #[0, 3, 2, 7]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(0, 0), (4, 2), (3, 2), (2, 2), (1, 2), (0, 1), (0, 2), (3, 3)] } }
theorem emb_583 : checkWordEmbed dict74 word_583 cf_583 = true := by native_decide
def ms_583 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[(0, 2), (2, 2)], [(1, 1)], []], mEqI := #[[(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_583 : checkMarkedWordEmbed dict74 word_583 ms_583 [(7, 4), (9, 4)] [(0, 4)] cf_583 = true := by native_decide
theorem red_583 : tangleCReducible dict74 word_583 ms_583 cf_583.r = true := by native_decide
def entry_583 : TangleCEntryM :=
  mkLinearCEntryM 583 dict74 word_583 ms_583 cf_583 [(7, 4), (9, 4)] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 14, 0, 15, 16, 17]
    dict74_valid emb_583 memb_583 red_583 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_602 : DCheck18.Conf :=
  { name := "453722.140", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7, 8], #[8, 9, 10], #[0, 12], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_602 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (1, true), (1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[8], #[8, 7], #[7, 6], #[6, 5, 4]], mBotMaps := #[#[2, 1, 0], #[0], #[0], #[0]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 6), (5, 0), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_602 : checkWordEmbed dict74 word_602 cf_602 = true := by native_decide
def ms_602 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_602 : checkMarkedWordEmbed dict74 word_602 ms_602 [] [(0, 3)] cf_602 = true := by native_decide
theorem red_602 : tangleCReducible dict74 word_602 ms_602 cf_602.r = true := by native_decide
def entry_602 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 602 dict74 word_602 ms_602 cf_602 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_602 memb_602 red_602 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_610 : DCheck18.Conf :=
  { name := "440823.122", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[], #[10], #[0, 10, 11], #[7, 8, 9], #[9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 6, 8], #[0, 5], #[3, 4, 8], #[4, 5, 7]] }
def word_610 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(6, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 11, 0, 1, 2], lIntMap := #[0, 5, 6],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[5, 6, 7, 8, 9, 10], #[4, 5]], mIntMaps := #[#[0, 5, 3, 4, 8, 7], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 5), (0, 3), (0, 2)], owner := #[(0, 0), (3, 2), (2, 2), (1, 2), (1, 3), (0, 1), (0, 2), (1, 5), (1, 4)] } }
theorem emb_610 : checkWordEmbed dict74 word_610 cf_610 = true := by native_decide
theorem red_610 : tangleDReducible dict74 word_610 cf_610.r = true := by native_decide
def entry_610 : TangleDEntry :=
  mkLinearDEntry 610 dict74 word_610 cf_610 dict74_valid emb_610 red_610
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_613 : DCheck18.Conf :=
  { name := "439562.8168", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5, 6], #[6, 7], #[7, 8], #[10, 11, 12], #[0, 12, 13], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 8], #[0, 5, 7, 8], #[0, 6], #[5, 6]] }
def word_613 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (1, false), (1, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0]], mBotMaps := #[#[6, 5, 4], #[7, 6], #[8, 7], #[12, 11, 10, 9, 8]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[0, 5, 6, 8]],
             rRingMap := #[0, 13, 12], rIntMap := #[0, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (0, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (4, 3)] } }
theorem emb_613 : checkWordEmbed dict74 word_613 cf_613 = true := by native_decide
def ms_613 : MarkedSlotArgs :=
  { lEqR := [(0, 1)], lEqI := [(0, 1)],
    mEqT := #[[], [], [], []], mEqB := #[[(2, 1)], [], [], []], mEqI := #[[(0, 1)], [], [(0, 2)], [(0, 1), (1, 3)]],
    rEqR := [], rEqI := [] }
theorem memb_613 : checkMarkedWordEmbed dict74 word_613 ms_613 [(4, 2)] [(0, 2), (0, 5), (5, 8)] cf_613 = true := by native_decide
theorem red_613 : tangleCReducible dict74 word_613 ms_613 cf_613.r = true := by native_decide
def entry_613 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 613 dict74 word_613 ms_613 cf_613 [(4, 2)] [(0, 2), (0, 5), (5, 8)] [0, 1, 0, 2, 3, 0, 4, 5, 0, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_613 memb_613 red_613 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_628 : DCheck18.Conf :=
  { name := "26373786.122", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7], #[9, 10], #[10, 11], #[0, 11, 12], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 8], #[0, 4, 6, 8], #[0, 5, 7], #[0, 6], #[4, 5]] }
def word_628 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (4, false), (0, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 11, 12, 0, 1, 2], lIntMap := #[0, 6, 7],
             mTopMaps := #[#[0], #[0], #[0], #[0]], mBotMaps := #[#[9, 10], #[7, 8, 9], #[5, 6, 7], #[4, 5]], mIntMaps := #[#[0, 6, 5], #[0, 5, 4, 8], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 6), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(0, 0), (5, 2), (4, 2), (3, 2), (2, 2), (1, 2), (0, 1), (0, 2), (2, 3)] } }
theorem emb_628 : checkWordEmbed dict74 word_628 cf_628 = true := by native_decide
theorem red_628 : tangleDReducible dict74 word_628 cf_628.r = true := by native_decide
def entry_628 : TangleDEntry :=
  mkLinearDEntry 628 dict74 word_628 cf_628 dict74_valid emb_628 red_628
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def batch01_D_586 : List TangleDEntry := [entry_9, entry_37, entry_56, entry_92, entry_117, entry_174, entry_325, entry_375, entry_399, entry_404, entry_408, entry_420, entry_482, entry_494, entry_528, entry_577, entry_610, entry_628]
def batch01_C_586 : List TangleCEntry := []
def batch01_CF_586 : List TangleCEntryF := [entry_34, entry_41, entry_73, entry_100, entry_135, entry_136, entry_148, entry_185, entry_198, entry_228, entry_248, entry_250, entry_263, entry_276, entry_291, entry_306, entry_320, entry_338, entry_357, entry_373, entry_441, entry_453, entry_507, entry_508, entry_543, entry_602, entry_613]
def batch01_CM_586 : List TangleCEntryM := [entry_165, entry_202, entry_468, entry_583]

def batch01_D_585 : List TangleDEntry := [entry_9, entry_37, entry_56, entry_92, entry_117, entry_174, entry_325, entry_375, entry_399, entry_404, entry_408, entry_420, entry_482, entry_494, entry_528, entry_577, entry_610, entry_628]
def batch01_C_585 : List TangleCEntry := []
def batch01_CF_585 : List TangleCEntryF := [entry_34, entry_41, entry_73, entry_100, entry_135, entry_136, entry_148, entry_185, entry_198, entry_228, entry_248, entry_250, entry_263, entry_276, entry_291, entry_306, entry_320, entry_338, entry_357, entry_373, entry_441, entry_453, entry_507, entry_508, entry_543, entry_602, entry_613]
def batch01_CM_585 : List TangleCEntryM := [entry_165, entry_202, entry_468, entry_583]

end TangleCerts
