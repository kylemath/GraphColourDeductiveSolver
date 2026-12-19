import DihedralD6GroupRingOrthogonalProjectors
import K6KalmanStinespringObservability

open DihedralD6GroupRingOrthogonalProjectors

private def toZD6 (x : ZD6) : K6KalmanStinespringObservability.ZD6 :=
  ⟨x.r0, x.r1, x.r2, x.r3, x.r4, x.r5, x.s0, x.s1, x.s2, x.s3, x.s4, x.s5⟩

private theorem toZD6_inj {a b : ZD6}
    (h : toZD6 a = toZD6 b) : a = b := by
  cases a; cases b; cases h; rfl

private theorem toZD6_add (x y : ZD6) :
    toZD6 (zd6Add x y) = K6KalmanStinespringObservability.zd6Add (toZD6 x) (toZD6 y) := rfl

private theorem toZD6_scale (c : Int) (x : ZD6) :
    toZD6 (zd6Scale c x) = K6KalmanStinespringObservability.zd6Scale c (toZD6 x) := rfl

private theorem toZD6_mul (x y : ZD6) :
    toZD6 (zd6Mul x y) = K6KalmanStinespringObservability.zd6Mul (toZD6 x) (toZD6 y) := rfl

private theorem toZD6_allEight :
    allEightProjectors.map toZD6 = K6KalmanStinespringObservability.allEightProjectors := rfl

private theorem beq_zd6_eq (a b : ZD6) :
    (a == b) = (toZD6 a == toZD6 b) := by
  change decide (a = b) = decide (toZD6 a = toZD6 b)
  by_cases h : a = b
  · subst h; rw [decide_eq_true rfl, decide_eq_true rfl]
  · have h2 : toZD6 a ≠ toZD6 b := fun heq => h (toZD6_inj heq)
    rw [decide_eq_false h, decide_eq_false h2]

private theorem foldl_toZD6 : ∀ (xs : List ZD6) (acc : ZD6),
    toZD6 (xs.foldl zd6Add acc) =
      (xs.map toZD6).foldl K6KalmanStinespringObservability.zd6Add (toZD6 acc)
  | [], _ => rfl
  | x :: xs, acc => foldl_toZD6 xs (zd6Add acc x)

private theorem all_map_toZD6 (f : K6KalmanStinespringObservability.ZD6 → Bool) :
    ∀ (xs : List ZD6), xs.all (fun p => f (toZD6 p)) = (xs.map toZD6).all f
  | [] => rfl
  | x :: xs => congrArg (f (toZD6 x) && ·) (all_map_toZD6 f xs)

private theorem list_all_congr {α : Type} (f g : α → Bool) (h : ∀ x, f x = g x) :
    ∀ (xs : List α), xs.all f = xs.all g
  | [] => rfl
  | x :: xs => by dsimp [List.all]; rw [h x, list_all_congr f g h xs]

private theorem map_get? : ∀ (xs : List ZD6) (i : Nat),
    (xs.map toZD6)[i]? = match xs[i]? with | some p => some (toZD6 p) | none => none
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => map_get? xs i

private theorem orth_cell_eq (i j : Nat) :
    (if i == j then true
     else match allEightProjectors[i]?, allEightProjectors[j]? with
          | some pi, some pj => zd6Mul pi pj == zd6Zero
          | _, _ => false) =
    (if i == j then true
     else match K6KalmanStinespringObservability.allEightProjectors[i]?,
                K6KalmanStinespringObservability.allEightProjectors[j]? with
          | some pi, some pj => K6KalmanStinespringObservability.zd6Mul pi pj == K6KalmanStinespringObservability.zd6Zero
          | _, _ => false) := by
  rw [← toZD6_allEight, map_get? allEightProjectors i, map_get? allEightProjectors j]
  split
  · rfl
  · cases allEightProjectors[i]? <;> cases allEightProjectors[j]?
    · rfl
    · rfl
    · rfl
    · dsimp only; rw [beq_zd6_eq, toZD6_mul]; rfl

theorem DihedralD6GroupRingOrthogonalProjectorsProved.theoremProved :
    DihedralD6GroupRingOrthogonalProjectors.Statement := by
  have h1 := K6KalmanStinespringObservability.d6_generators_relations
  have h2 := K6KalmanStinespringObservability.d6_eight_projectors_partition_of_unity
  have h3 := K6KalmanStinespringObservability.d6_eight_projectors_scaled_idempotent
  have h4 := K6KalmanStinespringObservability.d6_eight_projectors_pairwise_orthogonal
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_,
    K6KalmanStinespringObservability.kalman_stinespring_finsler_positivity_law⟩
  · apply toZD6_inj; simp only [toZD6_mul]; exact h1.1
  · apply toZD6_inj; simp only [toZD6_mul]; exact h1.2.1
  · apply toZD6_inj; simp only [toZD6_mul]; exact h1.2.2
  · apply toZD6_inj; rw [foldl_toZD6, toZD6_allEight, toZD6_scale]; exact h2
  · simp only [beq_zd6_eq, toZD6_mul, toZD6_scale]
    rw [all_map_toZD6 (fun p => K6KalmanStinespringObservability.zd6Mul p p == K6KalmanStinespringObservability.zd6Scale 12 p), toZD6_allEight]
    exact h3
  · have hfn :
      (fun (i : Nat) => ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).all fun (j : Nat) =>
        if i == j then true
        else match allEightProjectors[i]?, allEightProjectors[j]? with
             | some pi, some pj => zd6Mul pi pj == zd6Zero
             | _, _ => false) =
      (fun (i : Nat) => ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).all fun (j : Nat) =>
        if i == j then true
        else match K6KalmanStinespringObservability.allEightProjectors[i]?,
                   K6KalmanStinespringObservability.allEightProjectors[j]? with
             | some pi, some pj => K6KalmanStinespringObservability.zd6Mul pi pj == K6KalmanStinespringObservability.zd6Zero
             | _, _ => false) := by
      funext i; congr 1; funext j; exact orth_cell_eq i j
    exact Eq.mpr (congrArg (fun f => ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).all f = true) hfn) h4
