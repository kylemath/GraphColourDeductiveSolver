namespace HandCheckableBirkhoffAndWheel7Farkas

def rangeAscAux : Nat → Nat → List Nat
  | _, 0 => []
  | cur, rem + 1 => cur :: rangeAscAux (cur + 1) rem

def rangeNat (lo hi : Nat) : List Nat :=
  if hi < lo then [] else rangeAscAux lo (hi - lo + 1)

def listGetNat (xs : List Nat) (i : Nat) : Nat :=
  match xs.drop i with
  | x :: _ => x
  | [] => 0

def genV4RingCols (r : Nat) : List (List Nat) :=
  let rec step : Nat → List (List Nat) → List (List Nat)
    | 0, prefs => prefs
    | k + 1, prefs =>
        let nexts := prefs.foldr (fun p acc =>
          let last := listGetNat p (p.length - 1)
          ([0, 1, 2, 3].filter (fun c => c != last)).map (fun c => p ++ [c]) ++ acc) []
        step k nexts
  (step (r - 1) [[0]]).filter (fun c => listGetNat c (r - 1) != 0)

def tau12Col (col : List Nat) : List Nat :=
  col.map (fun x => if x == 1 then 2 else if x == 2 then 1 else x)

def applyRingAut (perm col : List Nat) : List Nat :=
  let b := listGetNat col (listGetNat perm 0)
  perm.map (fun idx => (listGetNat col idx) ^^^ b)

def listTransitions (r theta : Nat) (col : List Nat) : List Nat :=
  (rangeNat 0 (r - 1)).filter (fun v =>
    let d := (listGetNat col v) ^^^ (listGetNat col ((v + 1) % r))
    d != 0 && d != theta)

def listArcOf (T : List Nat) (v : Nat) : Nat :=
  let cnt := (T.filter (fun t => t < v)).length
  (cnt + T.length - 1) % T.length

def catalanArcRegions : Nat → List (List Nat × Nat)
  | 0 => [([], 0)]
  | 1 => [([0, 1], 1)]
  | 2 => [([0, 1, 0, 2], 2), ([0, 1, 2, 1], 2)]
  | _ => [
      ([0, 1, 0, 2, 0, 3], 3),
      ([0, 1, 0, 2, 3, 2], 3),
      ([0, 1, 2, 1, 0, 3], 3),
      ([0, 1, 2, 1, 3, 1], 3),
      ([0, 1, 2, 3, 2, 1], 3)
    ]

def listCubeCorner (r theta : Nat) (col T lab : List Nat) (s : Nat) : List Nat :=
  if T.isEmpty then col
  else
    let g0 := listGetNat lab (listArcOf T 0)
    let b0 := (g0 != 0) && (((s >>> (g0 - 1)) &&& 1) == 1)
    (rangeNat 0 (r - 1)).map (fun v =>
      let gv := listGetNat lab (listArcOf T v)
      let bv := (gv != 0) && (((s >>> (gv - 1)) &&& 1) == 1)
      let cv := listGetNat col v
      if bv != b0 then cv ^^^ theta else cv)

def extendsBirkhoffDiamond (col : List Nat) : Bool :=
  let r0 := listGetNat col 0; let r1 := listGetNat col 1; let r2 := listGetNat col 2
  let r3 := listGetNat col 3; let r4 := listGetNat col 4; let r5 := listGetNat col 5
  let colors := [0, 1, 2, 3]
  colors.any (fun u1 =>
    u1 != r0 && u1 != r1 &&
    colors.any (fun u3 =>
      u3 != u1 && u3 != r3 && u3 != r4 &&
      colors.any (fun u0 => u0 != u1 && u0 != u3 && u0 != r4 && u0 != r5 && u0 != r0) &&
      colors.any (fun u2 => u2 != u1 && u2 != u3 && u2 != r1 && u2 != r2 && u2 != r3)))

def cf0Auts : List (List Nat) := [
  [0, 1, 2, 3, 4, 5],
  [1, 0, 5, 4, 3, 2],
  [3, 4, 5, 0, 1, 2],
  [4, 3, 2, 1, 0, 5]
]

def cf0NineOrbitSeeds : List (List Nat × Int) := [
  ([0, 1, 0, 1, 0, 1], 1),
  ([0, 1, 0, 1, 0, 3], 1),
  ([0, 1, 0, 2, 1, 3], -1),
  ([0, 1, 0, 3, 0, 2], 4),
  ([0, 1, 0, 3, 1, 2], -2),
  ([0, 1, 0, 3, 2, 1], 1),
  ([0, 1, 2, 0, 1, 2], 1),
  ([0, 1, 2, 0, 3, 2], -1),
  ([0, 3, 0, 3, 0, 1], 9)
]

def evalOrbitSchemaBWeight (auts : List (List Nat)) (seeds : List (List Nat × Int)) (col : List Nat) : Int :=
  let rec findSeed : List (List Nat × Int) → Int
    | [] => 0
    | (rep, w) :: rest =>
        if auts.any (fun p => applyRingAut p rep == col) then w
        else if auts.any (fun p => tau12Col (applyRingAut p rep) == col) then -w
        else findSeed rest
  findSeed seeds

def verifyTwoConeSchemaBPure
    (r : Nat) (extendsFn : List Nat → Bool)
    (auts : List (List Nat)) (seeds : List (List Nat × Int)) : Nat × Nat × Nat × Bool :=
  let cols := genV4RingCols r
  let s0Cols := cols.filter extendsFn
  let u0Cols := cols.filter (fun c => !(extendsFn c))
  let w1Of (c : List Nat) : Int := evalOrbitSchemaBWeight auts seeds c
  let zeroOnS0 := s0Cols.all (fun c => w1Of c == 0)
  let antiSym := cols.all (fun c => w1Of (tau12Col c) == -(w1Of c))
  let checkTheta (theta : Nat) (signW : Int) : Nat × Bool :=
    let cubes := u0Cols.foldr (fun c accC =>
      let T := listTransitions r theta c
      (catalanArcRegions (T.length / 2)).foldr (fun (lab, K) accM =>
        let corners := (rangeNat 0 ((1 <<< K) - 1)).map (fun s => listCubeCorner r theta c T lab s)
        if corners.any extendsFn then accM
        else corners :: accM) accC) []
    let allPos := cubes.all (fun q =>
      let sumW := q.foldr (fun c s => s + signW * w1Of c) (0 : Int)
      decide (1 ≤ sumW))
    (cubes.length, allPos)
  let (nQ1, okQ1) := checkTheta 1 1
  let (_, okQ2) := checkTheta 2 (-1)
  (cols.length, s0Cols.length, nQ1, zeroOnS0 && antiSym && okQ1 && okQ2)

def extendsWheel7 (col : List Nat) : Bool :=
  let colors := [0, 1, 2, 3]
  colors.any (fun c0 =>
    let allowed (i : Nat) : List Nat :=
      let a := listGetNat col i
      let b := listGetNat col ((i + 1) % 7)
      colors.filter (fun c => c != c0 && c != a && c != b)
    let a0 := allowed 0
    a0.any (fun c1 =>
      let dp := [1, 2, 3, 4, 5, 6].foldl (fun cur i =>
        (allowed i).filter (fun nxt => cur.any (fun prev => prev != nxt))) [c1]
      dp.any (fun last => last != c1)))

def wheel7Auts : List (List Nat) :=
  (rangeNat 0 6).foldr (fun sh acc =>
    let rot := (rangeNat 0 6).map (fun t => (sh + t) % 7)
    let rev := (rangeNat 0 6).map (fun t => (sh + 7 - t) % 7)
    rot :: rev :: acc) []

def Statement : Prop :=
  verifyTwoConeSchemaBPure 6 extendsBirkhoffDiamond cf0Auts cf0NineOrbitSeeds = (183, 96, 93, true) ∧
  verifyTwoConeSchemaBPure 7 extendsWheel7 wheel7Auts [([0, 1, 0, 1, 2, 3, 2], 1)] = (546, 504, 14, true)

end HandCheckableBirkhoffAndWheel7Farkas
