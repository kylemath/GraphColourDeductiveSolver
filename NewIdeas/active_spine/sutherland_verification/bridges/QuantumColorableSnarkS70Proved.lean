import QuantumColorableSnarkS70
import QuantumSnarkS70

private theorem s70Edges_eq : QuantumColorableSnarkS70.s70Edges = QuantumSnarkS70.s70Edges := rfl
private theorem adjOfVert_eq : QuantumColorableSnarkS70.adjOfVert = QuantumSnarkS70.adjOfVert := rfl
private theorem blockBPrevNbrs_eq : QuantumColorableSnarkS70.blockBPrevNbrs = QuantumSnarkS70.blockBPrevNbrs := rfl

private theorem bfsCountSkip_loop_eq (skip : Nat) : ∀ fuel q vis,
    QuantumColorableSnarkS70.bfsCountSkip.loop skip fuel q vis =
      QuantumSnarkS70.bfsCountSkip.loop skip fuel q vis
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, u :: rest, vis => by
    dsimp [QuantumColorableSnarkS70.bfsCountSkip.loop, QuantumSnarkS70.bfsCountSkip.loop]
    rw [adjOfVert_eq]
    exact bfsCountSkip_loop_eq skip fuel _ _

private theorem bfsCountSkip_eq :
    QuantumColorableSnarkS70.bfsCountSkip = QuantumSnarkS70.bfsCountSkip :=
  funext fun skip => bfsCountSkip_loop_eq skip 75 [0] [0]

private theorem checkBridgeless_eq :
    QuantumColorableSnarkS70.checkBridgeless = QuantumSnarkS70.checkBridgeless := by
  dsimp [QuantumColorableSnarkS70.checkBridgeless, QuantumSnarkS70.checkBridgeless]
  simp only [bfsCountSkip_eq]

private theorem shortestCycle_bfs_eq (ei dst : Nat) : ∀ fuel layer vis dist,
    QuantumColorableSnarkS70.shortestCycleThroughEdge.bfs ei dst fuel layer vis dist =
      QuantumSnarkS70.shortestCycleThroughEdge.bfs ei dst fuel layer vis dist
  | 0, _, _, _ => rfl
  | fuel + 1, layer, vis, dist => by
    dsimp [QuantumColorableSnarkS70.shortestCycleThroughEdge.bfs,
           QuantumSnarkS70.shortestCycleThroughEdge.bfs]
    rw [adjOfVert_eq]
    split
    · rfl
    · generalize (List.foldl
        (fun (nl, vAcc) u =>
          List.foldl
            (fun (nl2, vAcc2) (nb, ej) =>
              if (ej == ei || vAcc2.elem nb) = true then (nl2, vAcc2) else (nb :: nl2, nb :: vAcc2))
            (nl, vAcc) (QuantumSnarkS70.adjOfVert u))
        ([], vis) layer) = p
      cases p with
      | mk nl vis' =>
        cases nl with
        | nil => rfl
        | cons _ _ => exact shortestCycle_bfs_eq ei dst fuel _ _ (dist + 1)

private theorem shortestCycleThroughEdge_eq :
    QuantumColorableSnarkS70.shortestCycleThroughEdge = QuantumSnarkS70.shortestCycleThroughEdge := by
  funext ei
  dsimp [QuantumColorableSnarkS70.shortestCycleThroughEdge, QuantumSnarkS70.shortestCycleThroughEdge]
  rw [s70Edges_eq]
  cases QuantumSnarkS70.s70Edges[ei]! with
  | mk src dst => exact shortestCycle_bfs_eq ei dst 10 [src] [src] 0

private theorem computeGirth70_eq :
    QuantumColorableSnarkS70.computeGirth70 = QuantumSnarkS70.computeGirth70 := by
  dsimp [QuantumColorableSnarkS70.computeGirth70, QuantumSnarkS70.computeGirth70]
  simp only [shortestCycleThroughEdge_eq]

private theorem blockB_dfs_eq : ∀ rem k assign,
    QuantumColorableSnarkS70.checkAllBlockBColorings.dfs rem k assign =
      QuantumSnarkS70.checkAllBlockBColorings.dfs rem k assign
  | 0, _, _ => rfl
  | rem + 1, k, assign => by
    dsimp [QuantumColorableSnarkS70.checkAllBlockBColorings.dfs,
           QuantumSnarkS70.checkAllBlockBColorings.dfs, List.all]
    rw [blockBPrevNbrs_eq,
        blockB_dfs_eq rem (k + 1) (assign ++ [0]),
        blockB_dfs_eq rem (k + 1) (assign ++ [1]),
        blockB_dfs_eq rem (k + 1) (assign ++ [2])]

private theorem checkAllBlockBColorings_eq :
    QuantumColorableSnarkS70.checkAllBlockBColorings = QuantumSnarkS70.checkAllBlockBColorings :=
  blockB_dfs_eq 13 0 []

theorem QuantumColorableSnarkS70Proved.theoremProved :
    QuantumColorableSnarkS70.Statement := by
  have hsc : QuantumColorableSnarkS70.checkSimpleCubic = QuantumSnarkS70.checkSimpleCubic := rfl
  have hvb : QuantumColorableSnarkS70.verifyBlockEmbeddingAndSeam = QuantumSnarkS70.verifyBlockEmbeddingAndSeam := rfl
  dsimp [QuantumColorableSnarkS70.Statement]
  rw [hsc, checkBridgeless_eq, computeGirth70_eq, checkAllBlockBColorings_eq, hvb]
  exact ⟨QuantumSnarkS70.s70_simple_cubic,
         QuantumSnarkS70.s70_bridgeless,
         QuantumSnarkS70.s70_girth_eq_5,
         QuantumSnarkS70.blockB_exhaustive_parity_flip,
         QuantumSnarkS70.r5_embedding_valid,
         QuantumSnarkS70.odd_5cycle_bool_contradiction,
         QuantumSnarkS70.trig_4pi5_interval_certified⟩
