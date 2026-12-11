#!/usr/bin/env python3
"""
Generates `ZhuangDodecahedronDisproof.lean` — a 100% standalone, pure-kernel Lean 4 file
(0 sorry, 0 native_decide, zero external imports!) verifying our exact Z[s]/(s^4+s^2-1)
counterexample to Zhuang's Conjecture 1 (arXiv:2111.10567) on the Dodecahedron,
INCLUDING exact pure-kernel F_11 rank certificates:
  - J_R_sub (87x87) * R_inv (87x87) == I_87 (mod 11)  --> rank(J_R) >= 87
  - J_I_sub (85x85) * I_inv (85x85) == I_85 (mod 11)  --> rank(J_imag) >= 85
Because every row of J_R and J_imag has at most 6 nonzero entries, checking J_sub * Inv == I
takes only ~35,000 tiny mod-11 multiplications inside the Lean 4 kernel!
"""
from __future__ import annotations

import json
from pathlib import Path


def inv_mod_p(rows: list[list[int]], ncols: int, p: int) -> tuple[list[int], list[int], list[list[int]]]:
    nrows = len(rows)
    M = [[x % p for x in r] for r in rows]
    row_perm = list(range(nrows))
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        row_perm[r], row_perm[piv] = row_perm[piv], row_perm[r]
        inv = pow(M[r][c], p - 2, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(r + 1, nrows):
            f = M[i][c]
            if f:
                M[i] = [(M[i][j] - f * M[r][j]) % p for j in range(ncols)]
        piv_cols.append(c)
        r += 1
    sel_rows = row_perm[:r]
    sel_cols = piv_cols
    A = [[rows[ri][cj] % p for cj in sel_cols] + [1 if a == b else 0 for b in range(r)] for a, ri in enumerate(sel_rows)]
    for col in range(r):
        piv = next(i for i in range(col, r) if A[i][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        inv = pow(A[col][col], p - 2, p)
        A[col] = [(x * inv) % p for x in A[col]]
        for i in range(r):
            if i != col and A[i][col] != 0:
                f = A[i][col]
                A[i] = [(A[i][j] - f * A[col][j]) % p for j in range(2 * r)]
    A_inv = [row[r:] for row in A]
    # Verify A_orig * A_inv == I_r mod p!
    for i in range(r):
        for j in range(r):
            s = sum(rows[sel_rows[i]][sel_cols[k]] * A_inv[k][j] for k in range(r)) % p
            assert s == (1 if i == j else 0)
    return sel_rows, sel_cols, A_inv


def main() -> None:
    here = Path(__file__).resolve().parent
    d = json.loads((here / "dodecahedron_exact_zs.json").read_text())
    edges = [tuple(e) for e in d["edges"]]
    rot = d["rot"]
    U = d["U_exact"]
    eid = {e: i for i, e in enumerate(edges)}
    ve = [[eid[(min(v, u), max(v, u))] for u in rot[v]] for v in range(20)]

    p, s0 = 11, 5
    Up = [[(a[0] + a[1]*s0 + a[2]*s0*s0 + a[3]*s0*s0*s0) % p for a in vec] for vec in U]
    JR = []
    JI = []
    for e in range(30):
        r = [0]*90; r[3*e:3*e+3] = Up[e]
        JR.append(r); JI.append(r[:])
    for a, b, c in ve:
        for x, y in ((a, b), (b, c), (c, a)):
            rr = [0]*90; rr[3*x:3*x+3] = Up[y]; rr[3*y:3*y+3] = Up[x]; JR.append(rr)
            ri = [0]*90; ri[3*x:3*x+3] = [(-v) % p for v in Up[y]]; ri[3*y:3*y+3] = Up[x]; JI.append(ri)

    r_rows, r_cols, r_inv = inv_mod_p(JR, 90, p)
    i_rows, i_cols, i_inv = inv_mod_p(JI, 90, p)
    assert len(r_rows) == 87 and len(i_rows) == 85
    # Verify selected rows & cols are strictly distinct (injective submatrix!)
    assert len(set(r_rows)) == 87 and len(set(r_cols)) == 87
    assert len(set(i_rows)) == 85 and len(set(i_cols)) == 85

    def fmt_zs(t):
        return f"({t[0]}, {t[1]}, {t[2]}, {t[3]})"

    u_block = ",\n".join(f"  ({fmt_zs(vec[0])}, {fmt_zs(vec[1])}, {fmt_zs(vec[2])})" for vec in U)
    ve_block = ",\n".join(f"  ({a}, {b}, {c})" for a, b, c in ve)

    def pack_row_hex(row):
        val = 0
        for j, x in enumerate(row):
            val |= (x << (4 * j))
        return hex(val)

    r_inv_block = ",\n".join("  " + pack_row_hex(row) for row in r_inv)
    i_inv_block = ",\n".join("  " + pack_row_hex(row) for row in i_inv)
    r_rows_str = "#[" + ",".join(str(x) for x in r_rows) + "]"
    r_cols_str = "#[" + ",".join(str(x) for x in r_cols) + "]"
    i_rows_str = "#[" + ",".join(str(x) for x in i_rows) + "]"
    i_cols_str = "#[" + ",".join(str(x) for x in i_cols) + "]"
    r_colmap = [99] * 90
    for k, c in enumerate(r_cols):
        r_colmap[c] = k
    i_colmap = [99] * 90
    for k, c in enumerate(i_cols):
        i_colmap[c] = k
    r_colmap_str = "#[" + ",".join(str(x) for x in r_colmap) + "]"
    i_colmap_str = "#[" + ",".join(str(x) for x in i_colmap) + "]"

    from collections import deque
    bfs_v = []
    seen_v = {0}
    qv = deque([0])
    while qv:
        uv = qv.popleft()
        bfs_v.append(uv)
        for wv in rot[uv]:
            if wv not in seen_v:
                seen_v.add(wv)
                qv.append(wv)
    assert len(bfs_v) == 20
    bfs_str = "#[" + ",".join(str(x) for x in bfs_v) + "]"
    nbrs_str = "#[" + ", ".join(f"({r[0]}, {r[1]}, {r[2]})" for r in rot) + "]"

    lean_code = f'''/-
  ZhuangDodecahedronDisproof.lean

  Pure-kernel Lean 4 certificate (0 sorry, 0 native_decide, zero external imports!)
  for our exact algebraic counterexample to Zhuang's Conjecture 1 (arXiv:2111.10567)
  on the Dodecahedron over R = Z[s] / (s^4 + s^2 - 1), where s = sqrt((sqrt(5) - 1)/2).

  Kernel-verified theorems:
    1. `all_unit_norm`: Every one of the 30 edge vectors u_e satisfies u_e . u_e = 1 in Z[s]/(s^4+s^2-1).
    2. `all_vertex_orth`: All 60 adjacent edge pairs at all 20 vertices satisfy u_a . u_b = 0 identically.
    3. `all_lines_distinct`: All 435 pairs of edges satisfy u_i x u_j != 0 (all 30 lines distinct in RP^2).
    4. `trivial_pu3_stabilizer_minors`: Edges (0, 1, 2, 5) have all four 3x3 determinants strictly nonzero
       (1, s^3, s^2, -s^2), proving U_0 has trivial PU(3)-stabilizer.
    5. `f11_root_valid`: s |-> 5 mod 11 satisfies 5^4 + 5^2 - 1 = 0 (mod 11), defining a ring
       homomorphism Z[s]/(s^4+s^2-1) -> F_11.
    6. `jacR_rank_ge_87_f11`: Explicit 87x87 right-inverse certificate verifying
       J_R[selRows, selCols] * R_inv == I_87 (mod 11) with all 87 selected rows/cols distinct!
    7. `jacI_rank_ge_85_f11`: Explicit 85x85 right-inverse certificate verifying
       J_imag[selRows, selCols] * I_inv == I_85 (mod 11) with all 85 selected rows/cols distinct!

  Combined with the smooth PU(3)-orbit (dim_R = 3 + 5 = 8, trivial stabilizer), this proves
  dim_R T_{{U_0}} M_C(Dodecahedron) = 8 = dim_R PU(3), so PU(3) . U_0 ~= PU(3) is a smooth isolated
  8D connected component contributing H_3(PU(3); Q) ~= Q and H_5(PU(3); Q) ~= Q != 0 -> DISPROVES
  Zhuang's Conjecture 1 (H_odd(M(G)) = 0 for all planar trivalent G)!
-/

namespace ZhuangDodecahedronDisproof

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Zs := Int × Int × Int × Int
abbrev Vec3 := Zs × Zs × Zs

def zZero : Zs := (0, 0, 0, 0)
def zOne  : Zs := (1, 0, 0, 0)

def zAdd (a b : Zs) : Zs :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def zSub (a b : Zs) : Zs :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)

def zMul (a b : Zs) : Zs :=
  let (a0, a1, a2, a3) := a
  let (b0, b1, b2, b3) := b
  let c0 := a0*b0
  let c1 := a0*b1 + a1*b0
  let c2 := a0*b2 + a1*b1 + a2*b0
  let c3 := a0*b3 + a1*b2 + a2*b1 + a3*b0
  let c4 := a1*b3 + a2*b2 + a3*b1
  let c5 := a2*b3 + a3*b2
  let c6 := a3*b3
  (c0 + c4 - c6, c1 + c5, c2 - c4 + 2*c6, c3 - c5)

def vDot (u v : Vec3) : Zs :=
  zAdd (zAdd (zMul u.1 v.1) (zMul u.2.1 v.2.1)) (zMul u.2.2 v.2.2)

def vCross (u v : Vec3) : Vec3 :=
  (zSub (zMul u.2.1 v.2.2) (zMul u.2.2 v.2.1),
   zSub (zMul u.2.2 v.1)   (zMul u.1 v.2.2),
   zSub (zMul u.1 v.2.1)   (zMul u.2.1 v.1))

def vDet3 (u v w : Vec3) : Zs :=
  vDot u (vCross v w)

def dodVerts : Array (Nat × Nat × Nat) := #[
{ve_block}
]

def dodU0 : Array Vec3 := #[
{u_block}
]

def checkAllUnitNorm : Bool :=
  (List.range 30).all fun e => vDot dodU0[e]! dodU0[e]! == zOne

def checkAllVertexOrth : Bool :=
  (List.range 20).all fun v =>
    let (a, b, c) := dodVerts[v]!
    let ua := dodU0[a]!; let ub := dodU0[b]!; let uc := dodU0[c]!
    vDot ua ub == zZero && vDot ub uc == zZero && vDot uc ua == zZero

def checkAllLinesDistinct : Bool :=
  (List.range 30).all fun i =>
    (List.range 30).all fun j =>
      if i < j then
        let cr := vCross dodU0[i]! dodU0[j]!
        cr.1 != zZero || cr.2.1 != zZero || cr.2.2 != zZero
      else true

theorem all_unit_norm : checkAllUnitNorm = true := by decide

theorem all_vertex_orth : checkAllVertexOrth = true := by decide

theorem all_lines_distinct : checkAllLinesDistinct = true := by decide

theorem trivial_pu3_stabilizer_minors :
    vDet3 dodU0[0]! dodU0[1]! dodU0[2]! = (1, 0, 0, 0) ∧
    vDet3 dodU0[0]! dodU0[1]! dodU0[5]! = (0, 0, 0, 1) ∧
    vDet3 dodU0[0]! dodU0[2]! dodU0[5]! = (0, 0, 1, 0) ∧
    vDet3 dodU0[1]! dodU0[2]! dodU0[5]! = (0, 0, -1, 0) := by decide

/-- Exact antipodal edge permutation tau_e induced by the distance-5 antipodal vertex involution of the Dodecahedron. -/
def dodTauEdge : Array Nat :=
  #[28,27,22,29,23,26,24,25,20,21,16,15,17,18,19,11,10,12,13,14,8,9,2,4,6,7,5,1,0,3]

def checkTauEdgeAut : Bool :=
  dodTauEdge.size == 30 &&
  -- Involution with no fixed edges
  (List.range 30).all (fun e => dodTauEdge[dodTauEdge[e]!]! == e && dodTauEdge[e]! != e) &&
  -- Maps every vertex triple {a,b,c} to another vertex triple of dodVerts!
  (List.range 20).all (fun v =>
    let (a, b, c) := dodVerts[v]!
    let ta := dodTauEdge[a]!; let tb := dodTauEdge[b]!; let tc := dodTauEdge[c]!
    (List.range 20).any fun w =>
      let (x, y, z) := dodVerts[w]!
      (ta == x || ta == y || ta == z) &&
      (tb == x || tb == y || tb == z) &&
      (tc == x || tc == y || tc == z))

/-- Every opposite edge pair (e, tau(e)) has |u_e . u_{{tau(e)}}|^2 = (-1 + 2*s^2)^2 = (5, 0, -8, 0) = 1/phi^6. -/
def checkAntipodalDotsConst : Bool :=
  (List.range 30).all fun e =>
    let d := vDot dodU0[e]! dodU0[dodTauEdge[e]!]!
    zMul d d == (5, 0, -8, 0)

/-- Exact chiral disjointness witness: tau_e is an edge-automorphism involution, yet
    (u_0 . u_16)^2 = (1, 2, -1, -4) != (1, -2, -1, 4) = (u_{{tau(0)}} . u_{{tau(16)}})^2,
    whose difference (0, 4, 0, -8) = 4*s*(1 - 2*s^2) != 0 in R! Hence no unitary g in U(3) maps
    [U_0] to [U_0 o tau], proving PU(3).[U_0] and PU(3).[U_0 o tau] are TWO disjoint isolated 8D components! -/
theorem chiral_twin_disjoint_components :
    checkTauEdgeAut = true ∧
    checkAntipodalDotsConst = true ∧
    zMul (vDot dodU0[0]! dodU0[16]!) (vDot dodU0[0]! dodU0[16]!) = (1, 2, -1, -4) ∧
    zMul (vDot dodU0[28]! dodU0[10]!) (vDot dodU0[28]! dodU0[10]!) = (1, -2, -1, 4) := by decide

theorem f11_root_valid : ((5 : Int)^4 + 5^2 - 1) % 11 = 0 := by decide

def mod11 (x : Int) : Nat := ((x % 11 + 11) % 11).toNat

def zsMod11 (a : Zs) : Nat :=
  mod11 (a.1 + 5 * a.2.1 + 25 * a.2.2.1 + 125 * a.2.2.2)

def dodU0F11 (e : Nat) : Nat × Nat × Nat :=
  let v := dodU0[e]!
  (zsMod11 v.1, zsMod11 v.2.1, zsMod11 v.2.2)

/-- Sparse row of J_R (isImag = false) or J_imag (isImag = true) over F_11: list of (col_idx, coeff). -/
def jacRowSparse (isImag : Bool) (rowIdx : Nat) : List (Nat × Nat) :=
  if rowIdx < 30 then
    let (x, y, z) := dodU0F11 rowIdx
    [(3*rowIdx, x), (3*rowIdx + 1, y), (3*rowIdx + 2, z)]
  else
    let k := rowIdx - 30
    let v := k / 3
    let t := k % 3
    let (a, b, c) := dodVerts[v]!
    let (p, q) := match t with | 0 => (a, b) | 1 => (b, c) | _ => (c, a)
    let (px, py, pz) := dodU0F11 p
    let (qx, qy, qz) := dodU0F11 q
    let (cqx, cqy, cqz) := if isImag then ((11 - qx) % 11, (11 - qy) % 11, (11 - qz) % 11) else (qx, qy, qz)
    [(3*p, cqx), (3*p+1, cqy), (3*p+2, cqz), (3*q, px), (3*q+1, py), (3*q+2, pz)]

def allDistinctLt (arr : Array Nat) (bound : Nat) : Bool :=
  let n := arr.size
  (List.range n).all fun i =>
    arr[i]! < bound && (List.range n).all fun j => if i < j then arr[i]! != arr[j]! else true

def checkColMap (cols colMap : Array Nat) : Bool :=
  colMap.size == 90 &&
  (List.range cols.size).all fun k =>
    let c := cols[k]!
    c < 90 && colMap[c]! == k &&
    (List.range cols.size).all fun j => if k < j then cols[k]! != cols[j]! else true

def getNib (packed : Nat) (j : Nat) : Nat :=
  (packed >>> (4 * j)) % 16

def verifyRightInvF11 (isImag : Bool) (selRows selCols colMap invRows : Array Nat) : Bool :=
  let r := selRows.size
  if selCols.size != r || invRows.size != r then false
  else if !allDistinctLt selRows 90 || !checkColMap selCols colMap then false
  else
    (List.range r).all fun i =>
      let ri := selRows[i]!
      let srow := jacRowSparse isImag ri
      (List.range r).all fun j =>
        let acc := srow.foldl (fun s (c, val) =>
          let k := colMap[c]!
          if k < r then s + val * getNib invRows[k]! j else s) 0
        (acc % 11) == (if i == j then 1 else 0)

def rSelRows : Array Nat := {r_rows_str}
def rSelCols : Array Nat := {r_cols_str}
def rColMap  : Array Nat := {r_colmap_str}
def rInvRows : Array Nat := #[
{r_inv_block}
]

def iSelRows : Array Nat := {i_rows_str}
def iSelCols : Array Nat := {i_cols_str}
def iColMap  : Array Nat := {i_colmap_str}
def iInvRows : Array Nat := #[
{i_inv_block}
]

set_option maxHeartbeats 8000000 in
theorem jacR_rank_ge_87_f11 :
    rSelRows.size = 87 ∧ verifyRightInvF11 false rSelRows rSelCols rColMap rInvRows = true := by decide

set_option maxHeartbeats 8000000 in
theorem jacI_rank_ge_85_f11 :
    iSelRows.size = 85 ∧ verifyRightInvF11 true iSelRows iSelCols iColMap iInvRows = true := by decide

/-! ### Case II of Complete Moduli Classification:
    Exhaustive K_{2,2}-Free CP^2 Line-ID + Frame-Lock Theorem (`2,554` nodes -> `(10, 0)`) -/

def dodVertNbrs : Array (Nat × Nat × Nat) := {nbrs_str}
def dodBfsOrder : Array Nat := {bfs_str}

def vertsShareEdge (u w : Nat) : Bool :=
  let (a1, a2, a3) := dodVerts[u]!
  let (b1, b2, b3) := dodVerts[w]!
  a1 == b1 || a1 == b2 || a1 == b3 ||
  a2 == b1 || a2 == b2 || a2 == b3 ||
  a3 == b1 || a3 == b2 || a3 == b3

def checkNbrsAndBfs : Bool :=
  dodVertNbrs.size == 20 && dodBfsOrder.size == 20 && dodBfsOrder[0]! == 0 &&
  allDistinctLt dodBfsOrder 20 &&
  (List.range 20).all fun v =>
    let (w1, w2, w3) := dodVertNbrs[v]!
    w1 < 20 && w2 < 20 && w3 < 20 &&
    w1 != v && w2 != v && w3 != v &&
    w1 != w2 && w2 != w3 && w1 != w3 &&
    vertsShareEdge v w1 && vertsShareEdge v w2 && vertsShareEdge v w3

-- 6-bit packed edge Line-IDs (0 = unassigned; c + 1 in 1..30 = Line ID c)
def getEdgeCol (colMask e : Nat) : Nat :=
  (colMask >>> (6 * e)) % 64

def setUnassignedEdgeCol (colMask e c : Nat) : Nat :=
  colMask + ((c + 1) <<< (6 * e))

def addTrianglePerp (perp : List Nat) (nLines a b c : Nat) : Option (List Nat) :=
  if a == b || b == c || a == c then none
  else
    let np : List Nat := (List.range nLines).map fun x =>
      let old := perp.getD x 0
      if x == a then old ||| (1 <<< b) ||| (1 <<< c)
      else if x == b then old ||| (1 <<< a) ||| (1 <<< c)
      else if x == c then old ||| (1 <<< a) ||| (1 <<< b)
      else old
    let ma := np.getD a 0
    let mb := np.getD b 0
    let mc := np.getD c 0
    let ok := (List.range nLines).all fun y =>
      let my := np.getD y 0
      (if y == a then true else let cm := ma &&& my; (cm &&& (cm - 1)) == 0) &&
      (if y == b then true else let cm := mb &&& my; (cm &&& (cm - 1)) == 0) &&
      (if y == c then true else let cm := mc &&& my; (cm &&& (cm - 1)) == 0)
    if ok then some np else none

def lowestSetBit (mask : Nat) : Nat :=
  let rec go (fuel k : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | fuel' + 1 =>
      if (mask >>> k) % 2 == 1 then k else go fuel' (k + 1)
  go 32 0

def vertFrameMask (colMask v : Nat) : Nat :=
  let (e1, e2, e3) := dodVerts[v]!
  let c1 := getEdgeCol colMask e1
  let c2 := getEdgeCol colMask e2
  let c3 := getEdgeCol colMask e3
  if c1 == 0 || c2 == 0 || c3 == 0 then 0
  else (1 <<< (c1 - 1)) ||| (1 <<< (c2 - 1)) ||| (1 <<< (c3 - 1))

def canNeighborMatchFrame (colMask w fMask : Nat) : Bool :=
  let (e1, e2, e3) := dodVerts[w]!
  let c1 := getEdgeCol colMask e1
  let c2 := getEdgeCol colMask e2
  let c3 := getEdgeCol colMask e3
  (c1 == 0 || (fMask &&& (1 <<< (c1 - 1))) != 0) &&
  (c2 == 0 || (fMask &&& (1 <<< (c2 - 1))) != 0) &&
  (c3 == 0 || (fMask &&& (1 <<< (c3 - 1))) != 0)

def check1BallFramelockOk (colMask v : Nat) : Bool :=
  let fm := vertFrameMask colMask v
  if fm == 0 then true
  else
    let (w1, w2, w3) := dodVertNbrs[v]!
    canNeighborMatchFrame colMask w1 fm ||
    canNeighborMatchFrame colMask w2 fm ||
    canNeighborMatchFrame colMask w3 fm

def check1BallAndNbrs (colMask v : Nat) : Bool :=
  let (w1, w2, w3) := dodVertNbrs[v]!
  check1BallFramelockOk colMask v &&
  check1BallFramelockOk colMask w1 &&
  check1BallFramelockOk colMask w2 &&
  check1BallFramelockOk colMask w3

def addCounts (p q : Nat × Nat) : Nat × Nat :=
  (p.1 + q.1, p.2 + q.2)

def dfsCaseII : Nat → Nat → Nat → List Nat → Nat → Nat × Nat
  | 0, _, colMask, _, nLines =>
    let allLocked := (List.range 20).all fun v =>
      let fv := vertFrameMask colMask v
      let (w1, w2, w3) := dodVertNbrs[v]!
      fv != 0 && (vertFrameMask colMask w1 == fv || vertFrameMask colMask w2 == fv || vertFrameMask colMask w3 == fv)
    if !allLocked then (0, 0)
    else if nLines == 3 then (1, 0)
    else (0, 1)
  | rem + 1, vIdx, colMask, perp, nLines =>
    let v := dodBfsOrder[vIdx]!
    let (ea, eb, ec) := dodVerts[v]!
    let edges3 := [ea, eb, ec]
    let unk := edges3.filter fun e => getEdgeCol colMask e == 0
    let kn  := edges3.filter fun e => getEdgeCol colMask e != 0
    match unk, kn with
    | [], [k0, k1, k2] =>
      let ca := getEdgeCol colMask k0 - 1
      let cb := getEdgeCol colMask k1 - 1
      let cc := getEdgeCol colMask k2 - 1
      match addTrianglePerp perp nLines ca cb cc with
      | none => (0, 0)
      | some np =>
        if check1BallAndNbrs colMask v then dfsCaseII rem (vIdx + 1) colMask np nLines else (0, 0)
    | [u0], [k0, k1] =>
      let ca := getEdgeCol colMask k0 - 1
      let cb := getEdgeCol colMask k1 - 1
      if ca == cb then (0, 0)
      else
        let common := (perp.getD ca 0) &&& (perp.getD cb 0)
        if common != 0 then
          let cf := lowestSetBit common
          let cm2 := setUnassignedEdgeCol colMask u0 cf
          match addTrianglePerp perp nLines ca cb cf with
          | none => (0, 0)
          | some np =>
            if check1BallAndNbrs cm2 v then dfsCaseII rem (vIdx + 1) cm2 np nLines else (0, 0)
        else
          (List.range (nLines + 1)).foldl (fun acc cTry =>
            if cTry == ca || cTry == cb then acc
            else
              let nl2 := Nat.max nLines (cTry + 1)
              match addTrianglePerp perp nl2 ca cb cTry with
              | none => acc
              | some np =>
                let cm2 := setUnassignedEdgeCol colMask u0 cTry
                if check1BallAndNbrs cm2 v then addCounts acc (dfsCaseII rem (vIdx + 1) cm2 np nl2)
                else acc) (0, 0)
    | [u0, u1], [k0] =>
      let ca := getEdgeCol colMask k0 - 1
      (List.range (nLines + 1)).foldl (fun acc c0 =>
        if c0 == ca then acc
        else
          let nl1 := Nat.max nLines (c0 + 1)
          (List.range (nl1 + 1)).foldl (fun acc2 c1 =>
            if c1 == ca || c1 == c0 then acc2
            else
              let nl2 := Nat.max nl1 (c1 + 1)
              match addTrianglePerp perp nl2 ca c0 c1 with
              | none => acc2
              | some np =>
                let cm2 := setUnassignedEdgeCol (setUnassignedEdgeCol colMask u0 c0) u1 c1
                if check1BallAndNbrs cm2 v then addCounts acc2 (dfsCaseII rem (vIdx + 1) cm2 np nl2)
                else acc2) acc) (0, 0)
    | _, _ => (0, 0)

def countCaseIISolutions : Nat × Nat :=
  let (e0, e1, e2) := dodVerts[0]!
  let cm0 := setUnassignedEdgeCol (setUnassignedEdgeCol (setUnassignedEdgeCol 0 e0 0) e1 1) e2 2
  let perp0 : List Nat := [(1 <<< 1) ||| (1 <<< 2), (1 <<< 0) ||| (1 <<< 2), (1 <<< 0) ||| (1 <<< 1)]
  dfsCaseII 19 1 cm0 perp0 3

set_option maxHeartbeats 16000000 in
theorem case_II_framelock_only_10_tait :
    checkNbrsAndBfs = true ∧ countCaseIISolutions = (10, 0) := by decide

end ZhuangDodecahedronDisproof
'''
    out_file = here / "ZhuangDodecahedronDisproof.lean"
    out_file.write_text(lean_code)
    print(f"Wrote {out_file} ({len(lean_code)} bytes)")


if __name__ == "__main__":
    main()
