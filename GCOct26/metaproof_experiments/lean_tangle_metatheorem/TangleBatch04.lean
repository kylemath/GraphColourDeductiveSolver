import TangleTables74

/-! # TangleBatch04: Compositional Tangle Reducibility Certificates (49 configs) -/

namespace TangleCerts
open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap TangleEngine

def cf_3 : DCheck18.Conf :=
  { name := "2.126", r := 8, m := 4,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[0, 6, 7]],
    intAdj := #[#[1, 2, 3], #[0, 2], #[0, 1, 3], #[0, 2]] }
def word_3 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5, 6], lIntMap := #[2, 0, 1],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[6, 7, 0], rIntMap := #[2, 0, 3],
             polePairs := #[(2, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2)] } }
theorem emb_3 : checkWordEmbed dict74 word_3 cf_3 = true := by native_decide
def ms_3 : MarkedSlotArgs :=
  { lEqR := [(4, 0), (6, 0), (0, 1), (2, 1)], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [(0, 0), (2, 1)], rEqI := [] }
theorem memb_3 : checkMarkedWordEmbed dict74 word_3 ms_3 [(0, 0), (2, 0), (4, 2), (6, 2)] [] cf_3 = true := by native_decide
theorem red_3 : tangleCReducible dict74 word_3 ms_3 cf_3.r = true := by native_decide
def entry_3 : TangleCEntryM :=
  mkLinearCEntryM 3 dict74 word_3 ms_3 cf_3 [(0, 0), (2, 0), (4, 2), (6, 2)] [] [0, 1, 2, 3, 0, 4, 0, 5, 2, 6, 2, 7]
    dict74_valid emb_3 memb_3 red_3 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_13 : DCheck18.Conf :=
  { name := "2.453966", r := 10, m := 6,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[0, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4]] }
def word_13 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7, 8]], mBotMaps := #[#[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[8, 9, 0], rIntMap := #[4, 0, 5],
             polePairs := #[(2, 0), (3, 0), (4, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2)] } }
theorem emb_13 : checkWordEmbed dict74 word_13 cf_13 = true := by native_decide
theorem red_13 : tangleDReducible dict74 word_13 cf_13.r = true := by native_decide
def entry_13 : TangleDEntry :=
  mkLinearDEntry 13 dict74 word_13 cf_13 dict74_valid emb_13 red_13
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_44 : DCheck18.Conf :=
  { name := "182.1307280", r := 10, m := 9,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5, 6], #[], #[0, 8, 9], #[1, 2, 3], #[6, 7], #[7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2], #[3, 4, 8], #[4, 5, 7]] }
def word_44 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 9, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 1, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[4, 5, 6, 7, 8, 9, 0], rIntMap := #[2, 1, 0, 3, 4, 5, 7, 8],
             polePairs := #[(2, 1)], owner := #[(1, 2), (0, 1), (0, 0), (1, 3), (1, 4), (1, 5), (0, 2), (1, 6), (1, 7)] } }
theorem emb_44 : checkWordEmbed dict74 word_44 cf_44 = true := by native_decide
theorem red_44 : tangleDReducible dict74 word_44 cf_44.r = true := by native_decide
def entry_44 : TangleDEntry :=
  mkLinearDEntry 44 dict74 word_44 cf_44 dict74_valid emb_44 red_44
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_46 : DCheck18.Conf :=
  { name := "126.7566", r := 11, m := 6,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4]] }
def word_46 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6, 7], #[7, 8, 9]], mBotMaps := #[#[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[9, 10, 0], rIntMap := #[4, 0, 5],
             polePairs := #[(2, 0), (3, 0), (4, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2)] } }
theorem emb_46 : checkWordEmbed dict74 word_46 cf_46 = true := by native_decide
def ms_46 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_46 : checkMarkedWordEmbed dict74 word_46 ms_46 [] [(0, 3)] cf_46 = true := by native_decide
theorem red_46 : tangleCReducible dict74 word_46 ms_46 cf_46.r = true := by native_decide
def entry_46 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 46 dict74 word_46 ms_46 cf_46 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
      dict74_valid emb_46 memb_46 red_46 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_59 : DCheck18.Conf :=
  { name := "186.368", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5, 6], #[6, 7], #[0, 9, 10], #[3, 4, 5], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6], #[1, 2], #[3, 4]] }
def word_59 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[2, 3, 4, 5, 6], lIntMap := #[2, 1, 5],
             mTopMaps := #[#[5], #[6, 7], #[6]], mBotMaps := #[#[0, 1, 2], #[0], #[9, 10, 0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[3, 0, 4]],
             rRingMap := #[7, 8, 9], rIntMap := #[3, 4, 6],
             polePairs := #[(2, 1), (2, 0), (3, 0), (3, 4)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (0, 2), (4, 2)] } }
theorem emb_59 : checkWordEmbed dict74 word_59 cf_59 = true := by native_decide
def ms_59 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_59 : checkMarkedWordEmbed dict74 word_59 ms_59 [] [(2, 3)] cf_59 = true := by native_decide
theorem red_59 : tangleCReducible dict74 word_59 ms_59 cf_59.r = true := by native_decide
def entry_59 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 59 dict74 word_59 ms_59 cf_59 [] [(2, 3)] [0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_59 memb_59 red_59 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_61 : DCheck18.Conf :=
  { name := "3.1324817", r := 12, m := 8,
    ringAdj := #[#[0, 6], #[0, 1], #[4, 5, 6], #[6, 7, 8], #[0, 10, 11], #[1, 2], #[8, 9, 10], #[2, 3, 4]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5, 7], #[0, 4, 6], #[0, 3, 6], #[1, 2, 7], #[3, 4], #[2, 5]] }
def word_61 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(5, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 10, 11, 0], lIntMap := #[4, 3, 6],
             mTopMaps := #[#[0, 1], #[1, 2]], mBotMaps := #[#[4, 5, 6], #[4]], mIntMaps := #[#[4, 3, 1, 2, 0], #[2, 1, 5]],
             rRingMap := #[2, 3, 4], rIntMap := #[5, 2, 7],
             polePairs := #[(4, 3), (1, 2), (5, 2)], owner := #[(1, 4), (1, 2), (1, 3), (0, 1), (0, 0), (2, 2), (0, 2), (3, 2)] } }
theorem emb_61 : checkWordEmbed dict74 word_61 cf_61 = true := by native_decide
def ms_61 : MarkedSlotArgs :=
  { lEqR := [(4, 0), (6, 0), (0, 1), (2, 1)], lEqI := [],
    mEqT := #[[(0, 0)], []], mEqB := #[[(2, 1)], []], mEqI := #[[], []],
    rEqR := [], rEqI := [] }
theorem memb_61 : checkMarkedWordEmbed dict74 word_61 ms_61 [(0, 4), (6, 3), (8, 3), (10, 4)] [] cf_61 = true := by native_decide
theorem red_61 : tangleCReducible dict74 word_61 ms_61 cf_61.r = true := by native_decide
def entry_61 : TangleCEntryM :=
  mkLinearCEntryM 61 dict74 word_61 ms_61 cf_61 [(0, 4), (6, 3), (8, 3), (10, 4)] [] [0, 1, 2, 3, 4, 5, 6, 7, 4, 8, 9, 10, 11, 12, 3, 13, 3, 14, 4, 15]
    dict74_valid emb_61 memb_61 red_61 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_78 : DCheck18.Conf :=
  { name := "2.745566", r := 12, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[0], #[8, 9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_78 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (2, false), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[8, 7, 6], #[6], #[6, 5, 4], #[4, 3, 2]], mBotMaps := #[#[0], #[0], #[0], #[0]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(6, 5), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_78 : checkWordEmbed dict74 word_78 cf_78 = true := by native_decide
theorem red_78 : tangleDReducible dict74 word_78 cf_78.r = true := by native_decide
def entry_78 : TangleDEntry :=
  mkLinearDEntry 78 dict74 word_78 cf_78 dict74_valid emb_78 red_78
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_98 : DCheck18.Conf :=
  { name := "2.260517966", r := 12, m := 8,
    ringAdj := #[#[], #[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6, 7], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 1, 5, 7], #[1, 6]] }
def word_98 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[], rIdx := 15, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[6, 1, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[8, 7, 6, 5, 4, 3, 2, 1, 0], rIntMap := #[6, 1, 0, 2, 5, 4, 3],
             polePairs := #[(6, 1)], owner := #[(1, 2), (0, 1), (1, 3), (1, 6), (1, 5), (1, 4), (0, 0), (0, 2)] } }
theorem emb_98 : checkWordEmbed dict74 word_98 cf_98 = true := by native_decide
theorem red_98 : tangleDReducible dict74 word_98 cf_98.r = true := by native_decide
def entry_98 : TangleDEntry :=
  mkLinearDEntry 98 dict74 word_98 cf_98 dict74_valid emb_98 red_98
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_103 : DCheck18.Conf :=
  { name := "486.22086", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[5, 6], #[6, 7, 8], #[8, 9], #[0, 11, 12], #[3, 4, 5], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2], #[4, 5]] }
def word_103 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (0, false), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1], lIntMap := #[1, 2, 6],
             mTopMaps := #[#[1, 0], #[0], #[0], #[0, 12, 11]], mBotMaps := #[#[5], #[8, 7, 6], #[9, 8], #[8]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 4, 7],
             polePairs := #[(1, 2), (0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (4, 2), (0, 2), (5, 2)] } }
theorem emb_103 : checkWordEmbed dict74 word_103 cf_103 = true := by native_decide
def ms_103 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_103 : checkMarkedWordEmbed dict74 word_103 ms_103 [] [(0, 2), (0, 4)] cf_103 = true := by native_decide
theorem red_103 : tangleCReducible dict74 word_103 ms_103 cf_103.r = true := by native_decide
def entry_103 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 103 dict74 word_103 ms_103 cf_103 [] [(0, 2), (0, 4)] [0, 1, 0, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_103 memb_103 red_103 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_120 : DCheck18.Conf :=
  { name := "122.8406", r := 11, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5, 6], #[6, 7, 8], #[0, 10], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_120 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 10]], mBotMaps := #[#[6, 5, 4], #[8, 7, 6], #[6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[10, 9, 8], rIntMap := #[5, 4, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_120 : checkWordEmbed dict74 word_120 cf_120 = true := by native_decide
theorem red_120 : tangleDReducible dict74 word_120 cf_120.r = true := by native_decide
def entry_120 : TangleDEntry :=
  mkLinearDEntry 120 dict74 word_120 cf_120 dict74_valid emb_120 red_120
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_139 : DCheck18.Conf :=
  { name := "126.207", r := 12, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[0], #[8, 9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5, 6], #[3, 4, 6], #[4, 5]] }
def word_139 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[5, 4, 6],
             mTopMaps := #[#[8, 7, 6], #[6], #[6, 5, 4]], mBotMaps := #[#[0], #[2, 1, 0], #[0]], mIntMaps := #[#[4, 5, 3], #[3, 4, 0], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 4), (3, 4), (3, 0), (2, 0)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_139 : checkWordEmbed dict74 word_139 cf_139 = true := by native_decide
def ms_139 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[(0, 2)], [], [(0, 2)]], mEqB := #[[], [], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_139 : checkMarkedWordEmbed dict74 word_139 ms_139 [(6, 2), (8, 3)] [(0, 2), (3, 4)] cf_139 = true := by native_decide
theorem red_139 : tangleCReducible dict74 word_139 ms_139 cf_139.r = true := by native_decide
def entry_139 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 139 dict74 word_139 ms_139 cf_139 [(6, 2), (8, 3)] [(0, 2), (3, 4)] [0, 1, 0, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11, 2, 12, 13, 14]
      dict74_valid emb_139 memb_139 red_139 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_152 : DCheck18.Conf :=
  { name := "140.22082", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[7], #[7, 8], #[0, 10, 11], #[5, 6, 7], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_152 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (2, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1], #[0], #[0]], mBotMaps := #[#[7], #[7], #[3, 4, 5, 6, 7]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2, 6]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (3, 3), (0, 2)] } }
theorem emb_152 : checkWordEmbed dict74 word_152 cf_152 = true := by native_decide
def ms_152 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_152 : checkMarkedWordEmbed dict74 word_152 ms_152 [] [(0, 3)] cf_152 = true := by native_decide
theorem red_152 : tangleCReducible dict74 word_152 ms_152 cf_152.r = true := by native_decide
def entry_152 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 152 dict74 word_152 ms_152 cf_152 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_152 memb_152 red_152 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_169 : DCheck18.Conf :=
  { name := "128.442819", r := 13, m := 10,
    ringAdj := #[#[0, 9], #[0, 1, 2], #[2, 3], #[8, 9], #[9, 10], #[0, 12], #[3, 4], #[10, 11, 12], #[4, 5, 6], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6, 8, 9], #[0, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[3, 6, 9], #[3, 8]] }
def word_169 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(10, false), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[9, 8], #[8], #[8]], mBotMaps := #[#[3, 2, 1, 0], #[4, 3], #[6, 5, 4]], mIntMaps := #[#[4, 5, 3, 2, 0, 1], #[3, 2, 6], #[3, 6, 8]],
             rRingMap := #[8, 7, 6], rIntMap := #[3, 8, 9],
             polePairs := #[(4, 5), (3, 2), (3, 6), (3, 8)], owner := #[(1, 4), (1, 5), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2), (3, 2), (4, 2)] } }
theorem emb_169 : checkWordEmbed dict74 word_169 cf_169 = true := by native_decide
def ms_169 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_169 : checkMarkedWordEmbed dict74 word_169 ms_169 [] [(2, 6)] cf_169 = true := by native_decide
theorem red_169 : tangleCReducible dict74 word_169 ms_169 cf_169.r = true := by native_decide
def entry_169 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 169 dict74 word_169 ms_169 cf_169 [] [(2, 6)] [0, 1, 2, 3, 4, 5, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_169 memb_169 red_169 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_178 : DCheck18.Conf :=
  { name := "2.211701962", r := 12, m := 8,
    ringAdj := #[#[], #[0, 1], #[1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 1, 5, 7], #[5, 6]] }
def word_178 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[], rIdx := 7, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 10, 11, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6], rIntMap := #[6, 5, 0, 4, 1, 2, 3],
             polePairs := #[(6, 5)], owner := #[(1, 2), (1, 4), (1, 5), (1, 6), (1, 3), (0, 1), (0, 0), (0, 2)] } }
theorem emb_178 : checkWordEmbed dict74 word_178 cf_178 = true := by native_decide
def ms_178 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [], rEqI := [(2, 4)] }
theorem memb_178 : checkMarkedWordEmbed dict74 word_178 ms_178 [] [(0, 1)] cf_178 = true := by native_decide
theorem red_178 : tangleCReducible dict74 word_178 ms_178 cf_178.r = true := by native_decide
def entry_178 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 178 dict74 word_178 ms_178 cf_178 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_178 memb_178 red_178 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_188 : DCheck18.Conf :=
  { name := "126.454806", r := 13, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[10, 11], #[0, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7], #[0, 5], #[4, 5]] }
def word_188 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(4, false), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[11, 10, 9, 8, 7, 6], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[6], #[6, 5, 4], #[4, 3, 2]], mBotMaps := #[#[0, 12, 11], #[0], #[0]], mIntMaps := #[#[4, 5, 0, 6], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (1, 3), (0, 2)] } }
theorem emb_188 : checkWordEmbed dict74 word_188 cf_188 = true := by native_decide
def ms_188 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_188 : checkMarkedWordEmbed dict74 word_188 ms_188 [] [(0, 4)] cf_188 = true := by native_decide
theorem red_188 : tangleCReducible dict74 word_188 ms_188 cf_188.r = true := by native_decide
def entry_188 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 188 dict74 word_188 ms_188 cf_188 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_188 memb_188 red_188 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_203 : DCheck18.Conf :=
  { name := "126.26408", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[8, 9], #[0, 12], #[6, 7, 8], #[9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7, 8], #[3, 4], #[4, 5, 8], #[5, 7]] }
def word_203 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (1, true), (8, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 0], lIntMap := #[5, 7, 8],
             mTopMaps := #[#[0], #[0, 1], #[0], #[0]], mBotMaps := #[#[8, 9], #[8], #[5, 6, 7, 8], #[3, 4, 5]], mIntMaps := #[#[5, 7, 4], #[4, 5, 0], #[0, 4, 3, 6], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 7), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (3, 3), (0, 1), (0, 2)] } }
theorem emb_203 : checkWordEmbed dict74 word_203 cf_203 = true := by native_decide
def ms_203 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_203 : checkMarkedWordEmbed dict74 word_203 ms_203 [] [(0, 4)] cf_203 = true := by native_decide
theorem red_203 : tangleCReducible dict74 word_203 ms_203 cf_203.r = true := by native_decide
def entry_203 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 203 dict74 word_203 ms_203 cf_203 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_203 memb_203 red_203 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_215 : DCheck18.Conf :=
  { name := "188.1324817", r := 14, m := 10,
    ringAdj := #[#[0, 8], #[0, 1], #[3], #[6, 7, 8], #[8, 9, 10], #[0, 12, 13], #[1, 2, 3], #[3, 4], #[10, 11, 12], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 7, 9], #[0, 5, 8], #[0, 4, 8], #[1, 2], #[2, 3, 9], #[4, 5], #[3, 7]] }
def word_215 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (19, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[3, 4, 5, 6, 7, 8], lIntMap := #[3, 7, 9],
             mTopMaps := #[#[6], #[8, 9, 10, 11, 12, 13, 0, 1]], mBotMaps := #[#[3], #[3]], mIntMaps := #[#[3, 7, 2], #[2, 3, 1, 0, 5, 4, 8]],
             rRingMap := #[1, 2, 3], rIntMap := #[1, 2, 6],
             polePairs := #[(3, 7), (3, 2), (1, 2)], owner := #[(2, 3), (2, 2), (1, 2), (0, 0), (2, 5), (2, 4), (3, 2), (0, 1), (2, 6), (0, 2)] } }
theorem emb_215 : checkWordEmbed dict74 word_215 cf_215 = true := by native_decide
def ms_215 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [(4, 4), (6, 4), (0, 5), (2, 5)]], mEqB := #[[], []], mEqI := #[[], []],
    rEqR := [], rEqI := [] }
theorem memb_215 : checkMarkedWordEmbed dict74 word_215 ms_215 [(0, 5), (8, 4), (10, 4), (12, 5)] [] cf_215 = true := by native_decide
theorem red_215 : tangleCReducible dict74 word_215 ms_215 cf_215.r = true := by native_decide
def entry_215 : TangleCEntryM :=
  mkLinearCEntryM 215 dict74 word_215 ms_215 cf_215 [(0, 5), (8, 4), (10, 4), (12, 5)] [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 10, 11, 12, 13, 14, 15, 16, 4, 17, 4, 18, 5, 19]
    dict74_valid emb_215 memb_215 red_215 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_231 : DCheck18.Conf :=
  { name := "257.431", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[7, 8], #[8, 9], #[0, 13], #[3, 4, 5], #[9, 10, 11], #[5, 6, 7], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5, 7], #[0, 2, 4, 6], #[0, 3, 6, 8], #[1, 2, 7], #[3, 4, 8], #[2, 5], #[4, 6]] }
def word_231 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (0, false), (1, true), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10, 9], lIntMap := #[6, 4, 8],
             mTopMaps := #[#[9, 8], #[8], #[8, 7], #[7], #[7]], mBotMaps := #[#[0], #[2, 1, 0], #[0], #[3, 2], #[5, 4, 3]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1], #[2, 1, 5]],
             rRingMap := #[7, 6, 5], rIntMap := #[2, 5, 7],
             polePairs := #[(6, 4), (3, 4), (3, 0), (2, 0), (2, 1), (2, 5)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 1), (5, 2), (0, 0), (6, 2), (0, 2)] } }
theorem emb_231 : checkWordEmbed dict74 word_231 cf_231 = true := by native_decide
def ms_231 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[(1, 2)], [(0, 0)], [(0, 1)], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_231 : checkMarkedWordEmbed dict74 word_231 ms_231 [(8, 3)] [(0, 3), (1, 2)] cf_231 = true := by native_decide
theorem red_231 : tangleCReducible dict74 word_231 ms_231 cf_231.r = true := by native_decide
def entry_231 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 231 dict74 word_231 ms_231 cf_231 [(8, 3)] [(0, 3), (1, 2)] [0, 1, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 15, 16, 17, 18, 19]
      dict74_valid emb_231 memb_231 red_231 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_253 : DCheck18.Conf :=
  { name := "122.62822", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5], #[5, 6, 7], #[0, 11, 12], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_253 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, false), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12, 11], #[0]], mBotMaps := #[#[5, 4], #[7, 6, 5], #[5], #[9, 8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_253 : checkWordEmbed dict74 word_253 cf_253 = true := by native_decide
def ms_253 : MarkedSlotArgs :=
  { lEqR := [(4, 0)], lEqI := [],
    mEqT := #[[(0, 0)], [(0, 0)], [(0, 1)], []], mEqB := #[[], [(0, 2)], [], [(2, 1)]], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_253 : checkMarkedWordEmbed dict74 word_253 ms_253 [(0, 0), (7, 4)] [(0, 3), (4, 5)] cf_253 = true := by native_decide
theorem red_253 : tangleCReducible dict74 word_253 ms_253 cf_253.r = true := by native_decide
def entry_253 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 253 dict74 word_253 ms_253 cf_253 [(0, 0), (7, 4)] [(0, 3), (4, 5)] [0, 1, 2, 0, 3, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 3, 12, 13, 14, 15, 16]
      dict74_valid emb_253 memb_253 red_253 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_268 : DCheck18.Conf :=
  { name := "140.61682", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[7], #[7, 8], #[0, 11, 12], #[5, 6, 7], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7, 8], #[2, 3], #[4, 5, 8], #[5, 7]] }
def word_268 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (2, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 7, 8],
             mTopMaps := #[#[0], #[0, 1], #[0], #[0]], mBotMaps := #[#[7, 8], #[7], #[7], #[3, 4, 5, 6, 7]], mIntMaps := #[#[5, 7, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2, 6]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 7), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (4, 3), (0, 1), (0, 2)] } }
theorem emb_268 : checkWordEmbed dict74 word_268 cf_268 = true := by native_decide
def ms_268 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_268 : checkMarkedWordEmbed dict74 word_268 ms_268 [] [(0, 3)] cf_268 = true := by native_decide
theorem red_268 : tangleCReducible dict74 word_268 ms_268 cf_268.r = true := by native_decide
def entry_268 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 268 dict74 word_268 ms_268 cf_268 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_268 memb_268 red_268 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_280 : DCheck18.Conf :=
  { name := "2.1368980", r := 14, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[6, 7, 8], #[8, 9, 10], #[0, 12, 13], #[4, 5, 6], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_280 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(3, true), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6, 7, 8], #[8, 9, 10], #[8]], mBotMaps := #[#[0], #[0], #[12, 13, 0]], mIntMaps := #[#[0, 2, 3, 6], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[10, 11, 12], rIntMap := #[4, 5, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (1, 3), (4, 2)] } }
theorem emb_280 : checkWordEmbed dict74 word_280 cf_280 = true := by native_decide
def ms_280 : MarkedSlotArgs :=
  { lEqR := [(0, 1)], lEqI := [(0, 1)],
    mEqT := #[[], [], []], mEqB := #[[(0, 0)], [(0, 0)], [(2, 1)]], mEqI := #[[(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_280 : checkMarkedWordEmbed dict74 word_280 ms_280 [(0, 0)] [(0, 2), (0, 4)] cf_280 = true := by native_decide
theorem red_280 : tangleCReducible dict74 word_280 ms_280 cf_280.r = true := by native_decide
def entry_280 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 280 dict74 word_280 ms_280 cf_280 [(0, 0)] [(0, 2), (0, 4)] [0, 1, 0, 2, 0, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_280 memb_280 red_280 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_294 : DCheck18.Conf :=
  { name := "196.61686", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7, 8], #[8, 9], #[0, 12, 13], #[2, 3, 4], #[9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7, 8], #[1, 2], #[4, 5, 8], #[5, 7]] }
def word_294 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (0, false), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 13, 0], lIntMap := #[5, 7, 8],
             mTopMaps := #[#[0], #[0, 1], #[0], #[0], #[1, 2]], mBotMaps := #[#[8, 9], #[8], #[6, 7, 8], #[4, 5, 6], #[4]], mIntMaps := #[#[5, 7, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[2, 3, 4], rIntMap := #[1, 2, 6],
             polePairs := #[(5, 7), (5, 4), (0, 4), (0, 3), (0, 2), (1, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (6, 2), (0, 1), (0, 2)] } }
theorem emb_294 : checkWordEmbed dict74 word_294 cf_294 = true := by native_decide
def ms_294 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_294 : checkMarkedWordEmbed dict74 word_294 ms_294 [] [(0, 2)] cf_294 = true := by native_decide
theorem red_294 : tangleCReducible dict74 word_294 ms_294 cf_294.r = true := by native_decide
def entry_294 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 294 dict74 word_294 ms_294 cf_294 [] [(0, 2)] [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_294 memb_294 red_294 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_309 : DCheck18.Conf :=
  { name := "483.23356", r := 14, m := 10,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[], #[5, 6, 7], #[7, 8], #[0, 12, 13], #[3, 4], #[4, 5], #[10, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 4, 7], #[0, 3, 5, 8, 9], #[0, 4, 8], #[1, 2, 7], #[2, 3, 6], #[4, 5, 9], #[4, 8]] }
def word_309 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (1, true), (0, false)], rIdx := 1, rTau := true,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 12], lIntMap := #[8, 4, 9],
             mTopMaps := #[#[12, 13, 0], #[0, 1], #[0]], mBotMaps := #[#[7], #[7], #[5, 6, 7]], mIntMaps := #[#[4, 8, 5], #[4, 5, 0], #[0, 4, 3]],
             rRingMap := #[1, 2, 3, 4, 5], rIntMap := #[3, 0, 2, 1, 7, 6],
             polePairs := #[(8, 4), (5, 4), (0, 4), (0, 3)], owner := #[(2, 2), (4, 3), (4, 2), (3, 2), (0, 1), (1, 2), (4, 5), (4, 4), (0, 0), (0, 2)] } }
theorem emb_309 : checkWordEmbed dict74 word_309 cf_309 = true := by native_decide
def ms_309 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_309 : checkMarkedWordEmbed dict74 word_309 ms_309 [] [(0, 5)] cf_309 = true := by native_decide
theorem red_309 : tangleCReducible dict74 word_309 ms_309 cf_309.r = true := by native_decide
def entry_309 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 309 dict74 word_309 ms_309 cf_309 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_309 memb_309 red_309 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_328 : DCheck18.Conf :=
  { name := "7322.363", r := 10, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6], #[0, 8, 9], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_328 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 0], lIntMap := #[5, 4, 6],
             mTopMaps := #[#[0, 1, 2], #[0], #[0]], mBotMaps := #[#[6], #[5, 6], #[4, 5]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_328 : checkWordEmbed dict74 word_328 cf_328 = true := by native_decide
theorem red_328 : tangleDReducible dict74 word_328 cf_328.r = true := by native_decide
def entry_328 : TangleDEntry :=
  mkLinearDEntry 328 dict74 word_328 cf_328 dict74_valid emb_328 red_328
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_329 : DCheck18.Conf :=
  { name := "7322.453720", r := 11, m := 7,
    ringAdj := #[#[0, 5], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5], #[0, 4, 6], #[0, 5]] }
def word_329 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (37, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 10, 9, 8, 7], lIntMap := #[5, 0, 6],
             mTopMaps := #[#[7, 6, 5], #[5, 4, 3], #[3, 2]], mBotMaps := #[#[0], #[0], #[0]], mIntMaps := #[#[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 0), (4, 0), (3, 0), (2, 0)], owner := #[(0, 1), (4, 2), (3, 2), (2, 2), (1, 2), (0, 0), (0, 2)] } }
theorem emb_329 : checkWordEmbed dict74 word_329 cf_329 = true := by native_decide
def ms_329 : MarkedSlotArgs :=
  { lEqR := [(2, 0), (4, 0), (0, 1)], lEqI := [],
    mEqT := #[[(0, 1)], [(0, 0)], []], mEqB := #[[(0, 0)], [(0, 0)], [(0, 0)]], mEqI := #[[], [], []],
    rEqR := [(2, 1)], rEqI := [] }
theorem memb_329 : checkMarkedWordEmbed dict74 word_329 ms_329 [(0, 0), (5, 0), (7, 5), (9, 5)] [] cf_329 = true := by native_decide
theorem red_329 : tangleCReducible dict74 word_329 ms_329 cf_329.r = true := by native_decide
def entry_329 : TangleCEntryM :=
  mkLinearCEntryM 329 dict74 word_329 ms_329 cf_329 [(0, 0), (5, 0), (7, 5), (9, 5)] [] [0, 1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10, 0, 11, 5, 12, 5, 13]
    dict74_valid emb_329 memb_329 red_329 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_341 : DCheck18.Conf :=
  { name := "7566.123", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8], #[0, 10], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_341 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(0, false), (2, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 10]], mBotMaps := #[#[8, 7, 6], #[8], #[8]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[10, 9, 8], rIntMap := #[5, 4, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_341 : checkWordEmbed dict74 word_341 cf_341 = true := by native_decide
def ms_341 : MarkedSlotArgs :=
  { lEqR := [(0, 1)], lEqI := [(0, 1)],
    mEqT := #[[], [], []], mEqB := #[[(2, 1)], [(0, 2)], [(0, 0)]], mEqI := #[[(0, 1)], [], [(0, 2)]],
    rEqR := [(2, 1)], rEqI := [(0, 1)] }
theorem memb_341 : checkMarkedWordEmbed dict74 word_341 ms_341 [(6, 2), (8, 4)] [(0, 2), (4, 5)] cf_341 = true := by native_decide
theorem red_341 : tangleCReducible dict74 word_341 ms_341 cf_341.r = true := by native_decide
def entry_341 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 341 dict74 word_341 ms_341 cf_341 [(6, 2), (8, 4)] [(0, 2), (4, 5)] [0, 1, 0, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11, 3, 12, 13]
      dict74_valid emb_341 memb_341 red_341 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_344 : DCheck18.Conf :=
  { name := "7326.460802", r := 12, m := 8,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 11], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3], #[0, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_344 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 10, rTau := true,
    emb := { lRingMap := #[0, 11, 10, 9, 8, 7], lIntMap := #[5, 6, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[7, 6, 5, 4, 3, 2, 1, 0], rIntMap := #[6, 5, 0, 1, 2, 3, 4],
             polePairs := #[(5, 6)], owner := #[(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (0, 0), (0, 1), (0, 2)] } }
theorem emb_344 : checkWordEmbed dict74 word_344 cf_344 = true := by native_decide
def ms_344 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [], rEqI := [(2, 3)] }
theorem memb_344 : checkMarkedWordEmbed dict74 word_344 ms_344 [] [(0, 1)] cf_344 = true := by native_decide
theorem red_344 : tangleCReducible dict74 word_344 ms_344 cf_344.r = true := by native_decide
def entry_344 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 344 dict74 word_344 ms_344 cf_344 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_344 memb_344 red_344 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_360 : DCheck18.Conf :=
  { name := "7322.431", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[0, 11], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_360 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11], #[0]], mBotMaps := #[#[6, 5], #[7, 6], #[6], #[9, 8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_360 : checkWordEmbed dict74 word_360 cf_360 = true := by native_decide
theorem red_360 : tangleDReducible dict74 word_360 cf_360.r = true := by native_decide
def entry_360 : TangleDEntry :=
  mkLinearDEntry 360 dict74 word_360 cf_360 dict74_valid emb_360 red_360
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_379 : DCheck18.Conf :=
  { name := "7562.22086", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7, 8], #[8, 9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_379 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (0, false), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[0, 1], #[0], #[0], #[0]], mBotMaps := #[#[8], #[6, 7, 8], #[5, 6], #[3, 4, 5]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 5), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_379 : checkWordEmbed dict74 word_379 cf_379 = true := by native_decide
def ms_379 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_379 : checkMarkedWordEmbed dict74 word_379 ms_379 [] [(0, 3), (0, 5)] cf_379 = true := by native_decide
theorem red_379 : tangleCReducible dict74 word_379 ms_379 cf_379.r = true := by native_decide
def entry_379 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 379 dict74 word_379 ms_379 cf_379 [] [(0, 3), (0, 5)] [0, 1, 2, 0, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_379 memb_379 red_379 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_387 : DCheck18.Conf :=
  { name := "28986.368", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[], #[6, 7], #[7, 8], #[0, 10, 11], #[4, 5], #[5, 6], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 4, 7], #[0, 3, 5, 8], #[0, 4, 8], #[1, 2, 7], #[2, 3, 6], #[4, 5]] }
def word_387 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (1, false)], rIdx := 1, rTau := true,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 4, 8],
             mTopMaps := #[#[0, 1, 2], #[0]], mBotMaps := #[#[7], #[6, 7]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3]],
             rRingMap := #[2, 3, 4, 5, 6], rIntMap := #[3, 0, 2, 1, 7, 6],
             polePairs := #[(5, 4), (0, 4), (0, 3)], owner := #[(1, 2), (3, 3), (3, 2), (2, 2), (0, 1), (0, 0), (3, 5), (3, 4), (0, 2)] } }
theorem emb_387 : checkWordEmbed dict74 word_387 cf_387 = true := by native_decide
theorem red_387 : tangleDReducible dict74 word_387 cf_387.r = true := by native_decide
def entry_387 : TangleDEntry :=
  mkLinearDEntry 387 dict74 word_387 cf_387 dict74_valid emb_387 red_387
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_393 : DCheck18.Conf :=
  { name := "7566.372", r := 14, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8], #[0, 12, 13], #[10, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 7], #[0, 4, 6], #[4, 5, 7], #[4, 6]] }
def word_393 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, true), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12], lIntMap := #[6, 4, 7],
             mTopMaps := #[#[12, 13, 0], #[0, 1, 2], #[0], #[0]], mBotMaps := #[#[8], #[8], #[6, 7, 8], #[4, 5, 6]], mIntMaps := #[#[4, 6, 5], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 4), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (0, 1), (1, 2), (0, 0), (0, 2)] } }
theorem emb_393 : checkWordEmbed dict74 word_393 cf_393 = true := by native_decide
def ms_393 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [(0, 2), (2, 2)], [(2, 1)]], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_393 : checkMarkedWordEmbed dict74 word_393 ms_393 [(8, 3), (6, 3)] [(0, 3)] cf_393 = true := by native_decide
theorem red_393 : tangleCReducible dict74 word_393 ms_393 cf_393.r = true := by native_decide
def entry_393 : TangleCEntryM :=
  mkLinearCEntryM 393 dict74 word_393 ms_393 cf_393 [(8, 3), (6, 3)] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 0, 14, 15, 16, 17, 18]
    dict74_valid emb_393 memb_393 red_393 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_411 : DCheck18.Conf :=
  { name := "7563.136", r := 12, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6], #[8, 9, 10], #[0, 10, 11], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6], #[0, 4], #[3, 4]] }
def word_411 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(3, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 10], lIntMap := #[4, 3, 6],
             mTopMaps := #[#[10, 11, 0, 1, 2], #[0]], mBotMaps := #[#[6], #[4, 5, 6]], mIntMaps := #[#[3, 4, 0, 5], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(4, 3), (0, 3), (0, 2)], owner := #[(1, 2), (3, 2), (2, 2), (0, 1), (0, 0), (1, 3), (0, 2)] } }
theorem emb_411 : checkWordEmbed dict74 word_411 cf_411 = true := by native_decide
def ms_411 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_411 : checkMarkedWordEmbed dict74 word_411 ms_411 [] [(0, 3)] cf_411 = true := by native_decide
theorem red_411 : tangleCReducible dict74 word_411 ms_411 cf_411.r = true := by native_decide
def entry_411 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 411 dict74 word_411 ms_411 cf_411 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_411 memb_411 red_411 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_425 : DCheck18.Conf :=
  { name := "7349.122", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[10], #[0, 10, 11], #[8, 9, 10], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6, 7], #[0, 3, 5, 6], #[0, 4], #[3, 4, 7], #[3, 6]] }
def word_425 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, true), (3, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 6, 7, 8, 9, 10], lIntMap := #[6, 3, 7],
             mTopMaps := #[#[10], #[10, 11, 0, 1, 2], #[0]], mBotMaps := #[#[5], #[5], #[4, 5]], mIntMaps := #[#[3, 6, 4], #[3, 4, 0, 5], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 3), (4, 3), (0, 3), (0, 2)], owner := #[(2, 2), (4, 2), (3, 2), (0, 1), (1, 2), (2, 3), (0, 0), (0, 2)] } }
theorem emb_425 : checkWordEmbed dict74 word_425 cf_425 = true := by native_decide
def ms_425 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_425 : checkMarkedWordEmbed dict74 word_425 ms_425 [] [(0, 4)] cf_425 = true := by native_decide
theorem red_425 : tangleCReducible dict74 word_425 ms_425 cf_425.r = true := by native_decide
def entry_425 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 425 dict74 word_425 ms_425 cf_425 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_425 memb_425 red_425 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_426 : DCheck18.Conf :=
  { name := "7384.136", r := 11, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4], #[], #[7, 8, 9], #[0, 9, 10], #[4, 5], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6, 7], #[0, 3, 5, 7], #[0, 4], #[2, 3, 7], #[3, 4, 6]] }
def word_426 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(6, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0]], mBotMaps := #[#[9, 8, 7, 6, 5, 4]], mIntMaps := #[#[0, 2, 4, 3, 6, 7]],
             rRingMap := #[0, 10, 9], rIntMap := #[0, 4, 5],
             polePairs := #[(0, 2), (0, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 3), (1, 2), (2, 2), (1, 4), (1, 5)] } }
theorem emb_426 : checkWordEmbed dict74 word_426 cf_426 = true := by native_decide
def ms_426 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [(0, 2)],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[]],
    rEqR := [], rEqI := [] }
theorem memb_426 : checkMarkedWordEmbed dict74 word_426 ms_426 [] [(0, 1)] cf_426 = true := by native_decide
theorem red_426 : tangleCReducible dict74 word_426 ms_426 cf_426.r = true := by native_decide
def entry_426 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 426 dict74 word_426 ms_426 cf_426 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_426 memb_426 red_426 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_438 : DCheck18.Conf :=
  { name := "7340.1306802", r := 13, m := 9,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[7, 8], #[8, 9], #[0, 11, 12], #[5, 6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 7], #[0, 6, 8], #[0, 5, 8], #[3, 4], #[5, 6]] }
def word_438 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(22, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[6, 5, 8],
             mTopMaps := #[#[0, 1, 2, 3, 4, 5]], mBotMaps := #[#[7, 8]], mIntMaps := #[#[5, 6, 4, 3, 0, 2, 1]],
             rRingMap := #[5, 6, 7], rIntMap := #[3, 4, 7],
             polePairs := #[(6, 5), (3, 4)], owner := #[(1, 4), (1, 6), (1, 5), (1, 3), (1, 2), (0, 1), (0, 0), (2, 2), (0, 2)] } }
theorem emb_438 : checkWordEmbed dict74 word_438 cf_438 = true := by native_decide
theorem red_438 : tangleDReducible dict74 word_438 cf_438.r = true := by native_decide
def entry_438 : TangleDEntry :=
  mkLinearDEntry 438 dict74 word_438 cf_438 dict74_valid emb_438 red_438
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_451 : DCheck18.Conf :=
  { name := "7347.124", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[], #[0, 11], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7], #[4, 5, 6]] }
def word_451 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false)], rIdx := 2, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0]], mBotMaps := #[#[7, 6, 5]], mIntMaps := #[#[0, 2, 3]],
             rRingMap := #[0, 11, 10, 9, 8, 7], rIntMap := #[0, 3, 4, 6, 5, 7],
             polePairs := #[(0, 2), (0, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (2, 4), (2, 3), (2, 5)] } }
theorem emb_451 : checkWordEmbed dict74 word_451 cf_451 = true := by native_decide
def ms_451 : MarkedSlotArgs :=
  { lEqR := [(4, 0)], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_451 : checkMarkedWordEmbed dict74 word_451 ms_451 [(1, 0)] [(0, 3)] cf_451 = true := by native_decide
theorem red_451 : tangleCReducible dict74 word_451 ms_451 cf_451.r = true := by native_decide
def entry_451 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 451 dict74 word_451 ms_451 cf_451 [(1, 0)] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_451 memb_451 red_451 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_456 : DCheck18.Conf :=
  { name := "7562.1028", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7, 8], #[0, 11, 12], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_456 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, true), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[0]], mBotMaps := #[#[7, 8], #[7], #[6, 7], #[4, 5, 6]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 6), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_456 : checkWordEmbed dict74 word_456 cf_456 = true := by native_decide
def ms_456 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_456 : checkMarkedWordEmbed dict74 word_456 ms_456 [] [(0, 3)] cf_456 = true := by native_decide
theorem red_456 : tangleCReducible dict74 word_456 ms_456 cf_456.r = true := by native_decide
def entry_456 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 456 dict74 word_456 ms_456 cf_456 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_456 memb_456 red_456 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_472 : DCheck18.Conf :=
  { name := "482.2408", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6], #[6, 7], #[0, 11, 12], #[4, 5, 6], #[7, 8], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7, 8], #[1, 2], #[3, 4, 7], #[4, 6, 8], #[4, 7]] }
def word_472 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (0, true), (1, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2], lIntMap := #[1, 2, 5],
             mTopMaps := #[#[2, 1, 0], #[0], #[0, 12, 11], #[0], #[0]], mBotMaps := #[#[6], #[7, 6], #[6], #[8, 7], #[9, 8]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6], #[4, 6, 7]],
             rRingMap := #[11, 10, 9], rIntMap := #[4, 7, 8],
             polePairs := #[(1, 2), (0, 2), (0, 3), (4, 3), (4, 6), (4, 7)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (0, 2), (4, 2), (5, 2), (6, 2)] } }
theorem emb_472 : checkWordEmbed dict74 word_472 cf_472 = true := by native_decide
theorem red_472 : tangleDReducible dict74 word_472 cf_472.r = true := by native_decide
def entry_472 : TangleDEntry :=
  mkLinearDEntry 472 dict74 word_472 cf_472 dict74_valid emb_472 red_472
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_497 : DCheck18.Conf :=
  { name := "7326.454806", r := 14, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[11, 12], #[0, 12, 13], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 8], #[0, 5, 7, 8], #[0, 6], #[5, 6]] }
def word_497 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(4, false), (0, true), (0, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[12, 11, 10, 9, 8, 7], lIntMap := #[5, 6, 8],
             mTopMaps := #[#[7], #[7, 6, 5], #[5, 4, 3], #[3, 2]], mBotMaps := #[#[0, 13, 12], #[0], #[0], #[0]], mIntMaps := #[#[5, 6, 0, 7], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 6), (5, 0), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (1, 3), (0, 2)] } }
theorem emb_497 : checkWordEmbed dict74 word_497 cf_497 = true := by native_decide
def ms_497 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[(0, 2)], [(0, 0)], [(0, 0)], [(0, 0)]], mEqI := #[[], [(0, 2)], [(0, 1)], [(0, 2)]],
    rEqR := [(2, 1)], rEqI := [(0, 1)] }
theorem memb_497 : checkMarkedWordEmbed dict74 word_497 ms_497 [(0, 0)] [(0, 2), (0, 4)] cf_497 = true := by native_decide
theorem red_497 : tangleCReducible dict74 word_497 ms_497 cf_497.r = true := by native_decide
def entry_497 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 497 dict74 word_497 ms_497 cf_497 [(0, 0)] [(0, 2), (0, 4)] [0, 1, 0, 2, 0, 3, 4, 5, 6, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_497 memb_497 red_497 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_512 : DCheck18.Conf :=
  { name := "7568.11296", r := 14, m := 10,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[8, 9, 10], #[10, 11], #[0], #[6, 7, 8], #[11, 12], #[0, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7], #[0, 4, 6, 8], #[0, 5, 8, 9], #[3, 4], #[5, 6, 9], #[6, 8]] }
def word_512 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (3, true), (1, true), (2, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[6, 7, 8, 9, 10], #[10, 11], #[10], #[11, 12]], mBotMaps := #[#[0], #[0], #[0], #[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4, 7], #[0, 4, 5], #[5, 0, 6], #[6, 5, 8]],
             rRingMap := #[12, 13, 0], rIntMap := #[8, 6, 9],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (5, 6), (8, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (2, 3), (5, 2), (6, 2)] } }
theorem emb_512 : checkWordEmbed dict74 word_512 cf_512 = true := by native_decide
def ms_512 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_512 : checkMarkedWordEmbed dict74 word_512 ms_512 [] [(0, 3), (0, 5)] cf_512 = true := by native_decide
theorem red_512 : tangleCReducible dict74 word_512 ms_512 cf_512.r = true := by native_decide
def entry_512 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 512 dict74 word_512 ms_512 cf_512 [] [(0, 3), (0, 5)] [0, 1, 2, 0, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_512 memb_512 red_512 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_514 : DCheck18.Conf :=
  { name := "39782.207", r := 13, m := 10,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[], #[7], #[7, 8, 9], #[0], #[4, 5, 6], #[6, 7], #[9, 10, 11], #[0, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 4, 7], #[0, 3, 5, 8], #[0, 4, 8, 9], #[1, 2, 7], #[2, 3, 6], #[4, 5, 9], #[5, 8]] }
def word_514 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (2, true)], rIdx := 2, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9], lIntMap := #[8, 5, 9],
             mTopMaps := #[#[9, 8, 7], #[7], #[7]], mBotMaps := #[#[0], #[2, 1, 0], #[0]], mIntMaps := #[#[5, 8, 4], #[4, 5, 0], #[0, 4, 3]],
             rRingMap := #[7, 6, 5, 4, 3, 2], rIntMap := #[3, 0, 2, 1, 7, 6],
             polePairs := #[(8, 5), (4, 5), (4, 0), (3, 0)], owner := #[(2, 2), (4, 3), (4, 2), (3, 2), (1, 2), (0, 1), (4, 5), (4, 4), (0, 0), (0, 2)] } }
theorem emb_514 : checkWordEmbed dict74 word_514 cf_514 = true := by native_decide
theorem red_514 : tangleDReducible dict74 word_514 cf_514.r = true := by native_decide
def entry_514 : TangleDEntry :=
  mkLinearDEntry 514 dict74 word_514 cf_514 dict74_valid emb_514 red_514
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_537 : DCheck18.Conf :=
  { name := "7354.124", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[], #[0, 12], #[8, 9, 10], #[10, 11, 12], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6, 8], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7, 8], #[4, 5, 6], #[3, 6]] }
def word_537 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (6, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0, 12, 11, 10, 9, 8]], mBotMaps := #[#[6, 5], #[5]], mIntMaps := #[#[0, 2, 3], #[3, 0, 6, 4, 5, 7]],
             rRingMap := #[8, 7, 6], rIntMap := #[6, 3, 8],
             polePairs := #[(0, 2), (0, 3), (6, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 3), (2, 4), (2, 2), (2, 5), (3, 2)] } }
theorem emb_537 : checkWordEmbed dict74 word_537 cf_537 = true := by native_decide
def ms_537 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[], [(1, 3)]],
    rEqR := [], rEqI := [] }
theorem memb_537 : checkMarkedWordEmbed dict74 word_537 ms_537 [] [(0, 4)] cf_537 = true := by native_decide
theorem red_537 : tangleCReducible dict74 word_537 ms_537 cf_537.r = true := by native_decide
def entry_537 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 537 dict74 word_537 ms_537 cf_537 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_537 memb_537 red_537 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_549 : DCheck18.Conf :=
  { name := "8403.1031", r := 14, m := 10,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[], #[8], #[0, 12, 13], #[6, 7], #[7, 8], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6, 7], #[0, 3, 5, 7, 8], #[0, 4, 8, 9], #[2, 3, 7], #[3, 4, 6], #[4, 5, 9], #[5, 8]] }
def word_549 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(2, false), (0, true), (9, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 13, 0], lIntMap := #[5, 8, 9],
             mTopMaps := #[#[0], #[0, 1, 2], #[0]], mBotMaps := #[#[8], #[8], #[4, 5, 6, 7, 8]], mIntMaps := #[#[5, 8, 4], #[4, 5, 0], #[0, 4, 2, 3, 7, 6]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 8), (5, 4), (0, 4), (0, 2)], owner := #[(2, 2), (4, 2), (3, 2), (3, 3), (1, 2), (0, 0), (3, 5), (3, 4), (0, 1), (0, 2)] } }
theorem emb_549 : checkWordEmbed dict74 word_549 cf_549 = true := by native_decide
def ms_549 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], [(0, 3)]],
    rEqR := [], rEqI := [] }
theorem memb_549 : checkMarkedWordEmbed dict74 word_549 ms_549 [] [(0, 3)] cf_549 = true := by native_decide
theorem red_549 : tangleCReducible dict74 word_549 ms_549 cf_549.r = true := by native_decide
def entry_549 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 549 dict74 word_549 ms_549 cf_549 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_549 memb_549 red_549 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_555 : DCheck18.Conf :=
  { name := "7322.165", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[0, 11], #[10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 7], #[0, 4, 6], #[4, 5, 7], #[4, 6]] }
def word_555 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, false), (1, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11], #[11, 10]], mBotMaps := #[#[6, 5], #[8, 7, 6], #[6], #[6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[4, 5, 6]],
             rRingMap := #[10, 9, 8], rIntMap := #[6, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (6, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_555 : checkWordEmbed dict74 word_555 cf_555 = true := by native_decide
theorem red_555 : tangleDReducible dict74 word_555 cf_555.r = true := by native_decide
def entry_555 : TangleDEntry :=
  mkLinearDEntry 555 dict74 word_555 cf_555 dict74_valid emb_555 red_555
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_580 : DCheck18.Conf :=
  { name := "439562.7326", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5, 6], #[6, 7], #[7, 8, 9], #[9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7], #[0, 6]] }
def word_580 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (1, false), (0, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0]], mBotMaps := #[#[6, 5, 4], #[7, 6], #[9, 8, 7], #[10, 9]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[0, 5, 6]],
             rRingMap := #[0, 11, 10], rIntMap := #[0, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (0, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_580 : checkWordEmbed dict74 word_580 cf_580 = true := by native_decide
theorem red_580 : tangleDReducible dict74 word_580 cf_580.r = true := by native_decide
def entry_580 : TangleDEntry :=
  mkLinearDEntry 580 dict74 word_580 cf_580 dict74_valid emb_580 red_580
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_586 : DCheck18.Conf :=
  { name := "453726.363", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7, 8, 9], #[9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_586 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[0, 1, 2], #[0], #[0], #[0]], mBotMaps := #[#[9], #[7, 8, 9], #[6, 7], #[4, 5, 6]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 5), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_586 : checkWordEmbed dict74 word_586 cf_586 = true := by native_decide
def ms_586 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_586 : checkMarkedWordEmbed dict74 word_586 ms_586 [] [(0, 3)] cf_586 = true := by native_decide
theorem red_586 : tangleCReducible dict74 word_586 ms_586 cf_586.r = true := by native_decide
def entry_586 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 586 dict74 word_586 ms_586 cf_586 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_586 memb_586 red_586 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_606 : DCheck18.Conf :=
  { name := "439396.363", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5], #[7, 8, 9], #[9], #[0, 11, 12], #[5, 6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7], #[0, 4, 6, 8], #[0, 5, 8], #[3, 4], #[5, 6]] }
def word_606 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (3, false), (2, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0, 12, 11]], mBotMaps := #[#[5], #[9, 8, 7, 6, 5], #[9], #[9]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4, 7], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[11, 10, 9], rIntMap := #[6, 5, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (6, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (2, 3), (5, 2)] } }
theorem emb_606 : checkWordEmbed dict74 word_606 cf_606 = true := by native_decide
theorem red_606 : tangleDReducible dict74 word_606 cf_606.r = true := by native_decide
def entry_606 : TangleDEntry :=
  mkLinearDEntry 606 dict74 word_606 cf_606 dict74_valid emb_606 red_606
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_618 : DCheck18.Conf :=
  { name := "460940.126", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[7], #[7, 8, 9], #[11, 12], #[0, 12, 13], #[5, 6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7], #[0, 3, 5, 8], #[0, 4, 6, 8], #[0, 5], #[2, 3], #[4, 5]] }
def word_618 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(3, false), (2, false), (8, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[11, 12, 13, 0, 1, 2], lIntMap := #[0, 5, 6],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[7, 8, 9, 10, 11], #[7], #[4, 5, 6, 7]], mIntMaps := #[#[0, 5, 4, 8], #[0, 4, 3], #[0, 3, 2, 7]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(0, 0), (4, 2), (3, 2), (2, 2), (1, 2), (0, 1), (0, 2), (3, 3), (1, 3)] } }
theorem emb_618 : checkWordEmbed dict74 word_618 cf_618 = true := by native_decide
def ms_618 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], []],
    rEqR := [], rEqI := [(0, 2)] }
theorem memb_618 : checkMarkedWordEmbed dict74 word_618 ms_618 [] [(0, 1)] cf_618 = true := by native_decide
theorem red_618 : tangleCReducible dict74 word_618 ms_618 cf_618.r = true := by native_decide
def entry_618 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 618 dict74 word_618 ms_618 cf_618 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_618 memb_618 red_618 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_632 : DCheck18.Conf :=
  { name := "26359322.-7322", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[7, 8], #[8, 9], #[9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7, 8], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7], #[0, 6, 8], #[0, 7]] }
def word_632 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (1, false), (1, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0], #[0]], mBotMaps := #[#[6, 5], #[7, 6], #[8, 7], #[9, 8], #[10, 9]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[0, 5, 6], #[0, 6, 7]],
             rRingMap := #[0, 11, 10], rIntMap := #[0, 7, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2)] } }
theorem emb_632 : checkWordEmbed dict74 word_632 cf_632 = true := by native_decide
theorem red_632 : tangleDReducible dict74 word_632 cf_632.r = true := by native_decide
def entry_632 : TangleDEntry :=
  mkLinearDEntry 632 dict74 word_632 cf_632 dict74_valid emb_632 red_632
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def batch04_D_586 : List TangleDEntry := [entry_13, entry_44, entry_78, entry_98, entry_120, entry_328, entry_360, entry_387, entry_438, entry_472, entry_514, entry_555, entry_580, entry_606, entry_632]
def batch04_C_586 : List TangleCEntry := []
def batch04_CF_586 : List TangleCEntryF := [entry_46, entry_59, entry_103, entry_139, entry_152, entry_169, entry_178, entry_188, entry_203, entry_231, entry_253, entry_268, entry_280, entry_294, entry_309, entry_341, entry_344, entry_379, entry_411, entry_425, entry_426, entry_451, entry_456, entry_497, entry_512, entry_537, entry_549, entry_586, entry_618]
def batch04_CM_586 : List TangleCEntryM := [entry_3, entry_61, entry_215, entry_329, entry_393]

def batch04_D_585 : List TangleDEntry := [entry_13, entry_44, entry_78, entry_98, entry_120, entry_328, entry_360, entry_387, entry_438, entry_472, entry_514, entry_555, entry_580, entry_606, entry_632]
def batch04_C_585 : List TangleCEntry := []
def batch04_CF_585 : List TangleCEntryF := [entry_46, entry_59, entry_103, entry_139, entry_152, entry_169, entry_178, entry_188, entry_203, entry_231, entry_253, entry_268, entry_280, entry_294, entry_309, entry_341, entry_344, entry_379, entry_411, entry_425, entry_426, entry_451, entry_456, entry_497, entry_512, entry_537, entry_549, entry_586, entry_618]
def batch04_CM_585 : List TangleCEntryM := [entry_3, entry_61, entry_215, entry_329, entry_393]

end TangleCerts
