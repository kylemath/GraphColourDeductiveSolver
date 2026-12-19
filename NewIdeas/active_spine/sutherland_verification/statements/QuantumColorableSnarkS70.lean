namespace QuantumColorableSnarkS70

def s70Edges : Array (Nat × Nat) := #[(0, 1), (0, 5), (0, 29), (1, 6), (1, 7), (2, 4), (2, 5), (2, 11), (3, 5), (3, 6), (3, 38), (4, 6), (4, 30), (7, 8), (7, 12), (8, 13), (8, 14), (9, 11), (9, 12), (9, 18), (10, 12), (10, 13), (10, 45), (11, 13), (14, 15), (14, 19), (15, 20), (15, 21), (16, 18), (16, 19), (16, 25), (17, 19), (17, 20), (17, 52), (18, 20), (21, 22), (21, 26), (22, 27), (22, 28), (23, 25), (23, 26), (23, 32), (24, 26), (24, 27), (24, 59), (25, 27), (28, 29), (28, 33), (29, 34), (30, 32), (30, 33), (31, 33), (31, 34), (31, 66), (32, 34), (35, 36), (35, 40), (35, 64), (36, 41), (36, 42), (37, 39), (37, 40), (37, 46), (38, 40), (38, 41), (39, 41), (39, 65), (42, 43), (42, 47), (43, 48), (43, 49), (44, 46), (44, 47), (44, 53), (45, 47), (45, 48), (46, 48), (49, 50), (49, 54), (50, 55), (50, 56), (51, 53), (51, 54), (51, 60), (52, 54), (52, 55), (53, 55), (56, 57), (56, 61), (57, 62), (57, 63), (58, 60), (58, 61), (58, 67), (59, 61), (59, 62), (60, 62), (63, 64), (63, 68), (64, 69), (65, 67), (65, 68), (66, 68), (66, 69), (67, 69)]

def s70VertTriples : Array (Nat × Nat × Nat) := #[(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (5, 11, 12), (1, 6, 8), (3, 9, 11), (4, 13, 14), (13, 15, 16), (17, 18, 19), (20, 21, 22), (7, 17, 23), (14, 18, 20), (15, 21, 23), (16, 24, 25), (24, 26, 27), (28, 29, 30), (31, 32, 33), (19, 28, 34), (25, 29, 31), (26, 32, 34), (27, 35, 36), (35, 37, 38), (39, 40, 41), (42, 43, 44), (30, 39, 45), (36, 40, 42), (37, 43, 45), (38, 46, 47), (2, 46, 48), (12, 49, 50), (51, 52, 53), (41, 49, 54), (47, 50, 51), (48, 52, 54), (55, 56, 57), (55, 58, 59), (60, 61, 62), (10, 63, 64), (60, 65, 66), (56, 61, 63), (58, 64, 65), (59, 67, 68), (67, 69, 70), (71, 72, 73), (22, 74, 75), (62, 71, 76), (68, 72, 74), (69, 75, 76), (70, 77, 78), (77, 79, 80), (81, 82, 83), (33, 84, 85), (73, 81, 86), (78, 82, 84), (79, 85, 86), (80, 87, 88), (87, 89, 90), (91, 92, 93), (44, 94, 95), (83, 91, 96), (88, 92, 94), (89, 95, 96), (90, 97, 98), (57, 97, 99), (66, 100, 101), (53, 102, 103), (93, 100, 104), (98, 101, 102), (99, 103, 104)]

def edgeHasVert (ei w : Nat) : Bool :=
  let (u, v) := s70Edges[ei]!
  u == w || v == w

def checkSimpleCubic : Bool :=
  s70Edges.size == 105 &&
  s70VertTriples.size == 70 &&
  (List.range 105).all (fun i =>
    let (u, v) := s70Edges[i]!
    u < v && v < 70 &&
    (List.range 105).all fun j => if i < j then s70Edges[i]! != s70Edges[j]! else true) &&
  (List.range 70).all (fun w =>
    let (e1, e2, e3) := s70VertTriples[w]!
    e1 < e2 && e2 < e3 && e3 < 105 &&
    edgeHasVert e1 w && edgeHasVert e2 w && edgeHasVert e3 w &&
    ((List.range 105).filter fun i => edgeHasVert i w).length == 3)

def otherEnd (w ei : Nat) : Nat :=
  let (u, v) := s70Edges[ei]!
  if u == w then v else u

def adjOfVert (w : Nat) : List (Nat × Nat) :=
  let (e1, e2, e3) := s70VertTriples[w]!
  [(otherEnd w e1, e1), (otherEnd w e2, e2), (otherEnd w e3, e3)]

def bfsCountSkip (skipEdge : Nat) : Nat :=
  let rec loop (fuel : Nat) (queue : List Nat) (vis : List Nat) : Nat :=
    match fuel with
    | 0 => vis.length
    | fuel' + 1 =>
      match queue with
      | [] => vis.length
      | u :: rest =>
        let (q', vis') := (adjOfVert u).foldl (fun (qAcc, vAcc) (nb, ei) =>
          if ei == skipEdge || vAcc.elem nb then (qAcc, vAcc)
          else (qAcc ++ [nb], nb :: vAcc)) (rest, vis)
        loop fuel' q' vis'
  loop 75 [0] [0]

def checkBridgeless : Bool :=
  (List.range 105).all fun skip => bfsCountSkip skip == 70

def shortestCycleThroughEdge (ei : Nat) : Nat :=
  let (src, dst) := s70Edges[ei]!
  let rec bfs (fuel : Nat) (layer : List Nat) (vis : List Nat) (dist : Nat) : Nat :=
    match fuel with
    | 0 => 99
    | fuel' + 1 =>
      if layer.elem dst then dist + 1
      else
        let (nextLayer, vis') := layer.foldl (fun (nl, vAcc) u =>
          (adjOfVert u).foldl (fun (nl2, vAcc2) (nb, ej) =>
            if ej == ei || vAcc2.elem nb then (nl2, vAcc2)
            else (nb :: nl2, nb :: vAcc2)) (nl, vAcc)) ([], vis)
        match nextLayer with
        | [] => 99
        | _ => bfs fuel' nextLayer vis' (dist + 1)
  bfs 10 [src] [src] 0

def computeGirth70 : Nat :=
  (List.range 105).foldl (fun best ei => Nat.min best (shortestCycleThroughEdge ei)) 99

def blockBVerts : List (Nat × Nat × Nat) := [(0, 1, 8), (0, 2, 11), (3, 4, 12), (5, 6, 10), (3, 7, 9), (1, 4, 5), (2, 6, 7)]

def blockBPrevNbrs : Array (List Nat) := #[[], [0], [0], [], [1, 3], [1, 4], [2, 5], [2, 3, 6], [0, 1], [3, 7], [5, 6], [0, 2], [3, 4]]

def validTriple (c1 c2 c3 : Nat) : Bool :=
  c1 < 3 && c2 < 3 && c3 < 3 && c1 != c2 && c2 != c3 && c3 != c1

def checkAllBlockBColorings : Bool :=
  let rec dfs (rem : Nat) (k : Nat) (assign : List Nat) : Bool :=
    match rem with
    | 0 =>
      (assign.getD 8 99 == assign.getD 9 99) != (assign.getD 11 99 == assign.getD 12 99)
    | rem' + 1 =>
      let prevs := blockBPrevNbrs[k]!
      ([0, 1, 2]).all fun col =>
        let ok := prevs.all fun nb => assign.getD nb 99 != col
        if ok then dfs rem' (k + 1) (assign ++ [col]) else true
  dfs 13 0 []

def r5BlockMaps : Array (Array Nat) := #[
  #[0, 1, 3, 5, 6, 8, 9, 11, 2, 12, 10, 4, 7],
  #[13, 14, 15, 17, 18, 20, 21, 23, 4, 7, 22, 16, 19],
  #[24, 25, 26, 28, 29, 31, 32, 34, 16, 19, 33, 27, 30],
  #[35, 36, 37, 39, 40, 42, 43, 45, 27, 30, 44, 38, 41],
  #[46, 47, 48, 49, 50, 51, 52, 54, 38, 41, 53, 2, 12]
]

def verifyBlockEmbeddingAndSeam : Bool :=
  (List.range 5).all fun c =>
    let m := r5BlockMaps[c]!
    let mn := r5BlockMaps[(c + 1) % 5]!
    m.size == 13 &&
    m[11]! == mn[8]! && m[12]! == mn[9]! &&
    blockBVerts.all fun (a, b, c_e) =>
      let ga := m[a]!; let gb := m[b]!; let gc := m[c_e]!
      (List.range 70).any fun w =>
        let (x, y, z) := s70VertTriples[w]!
        (ga == x || ga == y || ga == z) &&
        (gb == x || gb == y || gb == z) &&
        (gc == x || gc == y || gc == z)

def scaleD  : Int := 1000000000000000000
def scaleDA : Int := 1000000000
def cLo     : Int := -809016994374947425
def cHi     : Int := -809016994374947424
def sLo     : Int := 587785252292473129
def sHi     : Int := 587785252292473130

def Statement : Prop :=
  checkSimpleCubic = true ∧
  checkBridgeless = true ∧
  computeGirth70 = 5 ∧
  checkAllBlockBColorings = true ∧
  verifyBlockEmbeddingAndSeam = true ∧
  (∀ x0 x1 x2 x3 x4 : Bool,
    !(x1 == !x0 && x2 == !x1 && x3 == !x2 && x4 == !x3 && x0 == !x4) = true) ∧
  (cHi == cLo + 1 ∧ -scaleD < cLo ∧ cHi * 2 < -scaleD ∧
   4 * cLo * cLo + 2 * scaleD * cLo - scaleD * scaleD > 0 ∧
   4 * cHi * cHi + 2 * scaleD * cHi - scaleD * scaleD < 0 ∧
   sHi == sLo + 1 ∧ scaleD < sLo * 2 ∧ sHi * 4 < 3 * scaleD ∧
   16 * (sLo^4) - 20 * (scaleD^2) * (sLo^2) + 5 * (scaleD^4) > 0 ∧
   16 * (sHi^4) - 20 * (scaleD^2) * (sHi^2) + 5 * (scaleD^4) < 0)

end QuantumColorableSnarkS70
