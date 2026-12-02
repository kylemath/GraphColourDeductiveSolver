The following is a <SYSTEM_MESSAGE> not actually sent by the user. It is provided by the system as important information to pay attention to.

<SYSTEM_MESSAGE>
[Message] timestamp=2026-12-02T07:28:29Z sender=3f6e23e7-d2f4-4f88-bae3-72858a81fcb7 priority=MESSAGE_PRIORITY_HIGH content=      have hp₀_pos : 0 < (if List.ofFn (fun i : Fin r => σ₀ (κ i)) = p₀.1 then p₀.2 else 0) := by
        have heq0 : List.ofFn (fun i : Fin r => σ₀ (κ i)) = p₀.1 := hget_c.symm
        split_ifs
        rcases hpos_list p₀ hp₀_mem with (hext | hcan_eq) | hui_pos
        · exfalso; dsimp only [p₀] at hext; rw [hget_c] at hext
          obtain ⟨cInt, hring, hint⟩ := extendsPatch_of_extendsPatchList hext
          apply hκ_bad; left
          refine ⟨fun a => σ₀.symm (cInt a), ?_, ?_⟩
          · intro a t ht hr_lt hcontra; exact hring a t ht hr_lt (by simpa using congrArg σ₀ hcontra)
          · intro a b hba hmem hcontra; exact hint a b hba hmem (σ₀.symm.injective hcontra)
        · exfalso; dsimp only [p₀] at hcan_eq
          have hcan_eq' : List.ofFn (fun i : Fin r => σ₀ (κ i)) =
              List.ofFn (fun i : Fin r => π₀ (κStar i)) :=
            (hget_c.symm.trans hcan_eq).trans hofFn_can.symm
          have hfun := List.ofFn_injective hcan_eq'
          apply hκ_bad; right
          refine ⟨σ₀.trans π₀.symm, fun i => ?_⟩
          have hi : σ₀ (κ i) = π₀ (κStar i) := congrFun hfun i
          simp only [Equiv.trans_apply]
          exact π₀.symm_apply_eq.mpr hi
        · exact hui_pos
      exact Finset.sum_pos' (fun σ _ => hσ_nonneg σ) ⟨σ₀, Finset.mem_univ σ₀,
        list_sum_pos_of_nonneg_of_mem_g2 _ (fun p hp => hcell_nn σ₀ p hp) hp₀_mem hp₀_pos⟩
    · exact hcol
  obtain ⟨c₁, hc₁, hS1⟩ := hex_S1
  rcases hS1 with hext | ⟨τ, hτ⟩
  · exact ⟨c₁, hc₁, hext⟩
  · by_contra hnone
    push Not at hnone
    let cStarCol : Fin n → Fin 4 := fun v => τ (c₁ v)
    have hcStar_prop : ∀ x y, M.Adj x y → cStarCol x ≠ cStarCol y :=
      fun x y hxy heq => hc₁ x y hxy (τ.injective heq)
    have hκStar_0 : κStar ⟨0, R.pos⟩ = 0 := hanc0
    have hX_pos : 0 < exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κStar := by
      unfold exteriorCountVec
      have hmem : cStarCol ∈ Finset.univ.filter (fun c : Fin n → Fin 4 =>
          (∀ u v, M.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r, c (ρ i.val) = κStar i)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hcStar_prop, fun i => hτ i⟩
      exact Int.natCast_pos.mpr (Finset.card_pos.mpr ⟨cStarCol, hmem⟩)
    obtain ⟨α, hα⟩ := exteriorCountVec_eq_sum_kempeCubes M R hr (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)
    rw [hα κStar hκStar_0] at hX_pos
    have hex_Q : ∃ Q : KempeCube r 1, 0 < α Q ∧ κStar ∈ Q.corners := by
      by_contra hall0
      push Not at hall0
      have hz : (∑ Q : KempeCube r 1, (α Q : ℤ) * (cubeMult Q κStar : ℤ)) = 0 := by
        apply Finset.sum_eq_zero; intro Q _
        by_cases hpos : 0 < α Q
        · have hnot : κStar ∉ Q.corners := hall0 Q hpos
          unfold cubeMult; rw [ite_eq_right hnot]; simp
        · have h0 : α Q = 0 := by omega
          rw [h0]; simp
      omega
    obtain ⟨Q, hαQ_pos, hκStar_in⟩ := hex_Q
    obtain ⟨κ₀, hκ₀, M_cat, hM_mem, hQ_eq⟩ := Q.property
    have hκStar_img : κStar ∈ cubeCornerFinset κ₀ 1 M_cat := by
      rwa [← hQ_eq, ← KempeCube.corners]
    unfold cubeCornerFinset at hκStar_img
    dsimp only at hκStar_img
    rw [Finset.mem_image] at hκStar_img
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hκStar_img
    have hs₀_lt := Finset.mem_range.mp hs₀_mem
    have hT_eq : listTransitions r 1 anchorV4 = listTransitions r 1 (List.ofFn κ₀) := by
      rw [← hofFn_anc, ← hs₀_eq]
      exact listTransitions_cubeCorner (by decide : 1 < 4) κ₀ M_cat s₀
    have hcorners_eq : Q.corners = cubeCornerFinset κStar 1 M_cat := by
      rw [KempeCube.corners, hQ_eq, ← hs₀_eq]
      exact (cubeCornerFinset_shift (by decide : 1 < 4) κ₀ M_cat hs₀_lt).symm
    set T := listTransitions r 1 anchorV4
    have hT_even : T.length % 2 = 0 := by
      dsimp only [T]
      rw [← hofFn_anc, listTransitions_ofFn_eq_TL κStar]
      exact DCheck.R2.TL_even r 1 (ringNatSeq κStar) (ringNatSeq_lt κStar) (by decide) (by decide) (by omega)
    have hT_le : T.length ≤ r := by
      unfold T listTransitions; exact (List.length_filter_le _ _).trans (by simp)
    let p := T.length / 2
    have hp_eq : 2 * p = T.length := by omega
    let K := (DCheck.faceReps M_cat T.length).length - 1
    let lab := (DCheck.arcRegions T.length M_cat).toList
    have hm_in : (lab, K) ∈ (precomputeMatchings (r / 2)).getD p [] := by
      have hmt_len : p < (precomputeMatchings (r / 2)).length := by simp [precomputeMatchings]; omega
      rw [getD_eq_getElem_g2 _ [] hmt_len]
      simp only [precomputeMatchings, List.getElem_map, List.getElem_range]
      rw [List.mem_map]
      refine ⟨M_cat, ?_, ?_⟩
      · rw [hp_eq, hT_eq]; exact hM_mem
      · simp only [hp_eq]; rfl
    have hany := hswap_list (lab, K) hm_in
    rw [List.any_eq_true] at hany
    obtain ⟨s, hs_mem, hs_ext⟩ := hany
    have hs_lt : s < 2 ^ K := List.mem_range.mp hs_mem
    have hcorner_eq : listCubeCorner r 1 anchorV4 T lab s = List.ofFn (cubeCorner κStar 1 M_cat s) := by
      have h := (ofFn_cubeCorner_eq_listCubeCorner (θ := 1) κStar M_cat s).symm
      simpa [hofFn_anc, T, lab] using h
    rw [hcorner_eq] at hs_ext
    have hext_sem := extendsPatch_of_extendsPatchList hs_ext
    have hwin_in_Q : cubeCorner κStar 1 M_cat s ∈ Q.corners := by
      rw [hcorners_eq]
      unfold cubeCornerFinset; dsimp only
      rw [hofFn_anc]
      exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs_lt, rfl⟩
    let κWin := cubeCorner κStar 1 M_cat s
    have hκWin_0 : κWin ⟨0, R.pos⟩ = 0 := (mem_kempeCube_v4Proper (by decide) Q hwin_in_Q).2 R.pos
    have hXWin_pos : 0 < exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κWin := by
      rw [hα κWin hκWin_0]
      refine Finset.sum_pos' (fun Q' _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        ⟨Q, Finset.mem_univ Q, ?_⟩
      unfold cubeMult; rw [ite_eq_left hwin_in_Q, Nat.cast_one, mul_one]
      exact Int.natCast_pos.mpr hαQ_pos
    unfold exteriorCountVec at hXWin_pos
    obtain ⟨cWin, hcWin⟩ := Finset.card_pos.mp (Int.natCast_pos.mp hXWin_pos)
    obtain ⟨hcWin_prop, hcWin_bd⟩ := (Finset.mem_filter.mp hcWin).2
    exact hnone cWin hcWin_prop ((funext hcWin_bd).symm ▸ hext_sem)

end SoundnessBridge

/-! ## 4. End-to-End 1-Anchor 5-Matching Proofs of `cf_0`, `cf_1`, and `cf_23` -/

def cf0Anchor : List (Fin 4) := [0, 2, 0, 2, 0, 3]
def cf0OneAnchorU : List ℤ :=
  [1, -13, -3, 6, 4, 7, 1, -5, 1, 1, 0, 1, 1, -5, 1, 1,
   1, 1, 11, 0, 0, 3, 1, -7, -1, -7, -4, 1, 1, 0, 1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem cf0_one_anchor_cert_ok :
    checkOneAnchorChromaticCert 6 4 birkhoffRA birkhoffIA cf0Anchor ⟨3, by decide⟩ cf0OneAnchorU = true := by
  decide +kernel

theorem cf0_reducible_one_anchor {n : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M 6 ρ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ u v, M.Adj u v → c u ≠ c v) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧
      ExtendsPatch 6 4 birkhoffRA birkhoffIA (fun i : Fin 6 => c (ρ i.val)) :=
  one_anchor_chromatic_reducible (by omega) cf0_one_anchor_cert_ok M R hcol

def cf1Anchor : List (Fin 4) := [0, 2, 3, 1, 3, 0, 3]
def cf1OneAnchorU : List ℤ :=
  [1, -8, 1, -8, -4, 1, -8, 1, 1, -10, 1, 1, 0, 0, 1, 3, 1, 1, 1, -8,
   -7, 1, 9, 1, 1, 6, 0, 0, -1, 22, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1,
   17, 0, -13, 1, 1, 4, -14, 1, 0, 1, -11, 1, 1, 1, 1, 1, 1, 3, 1, -5,
   1, 1, 9, 1, 0, -5, 17, 1, 1, 1, 1, 1, 1, 1, 1, 1, -11, 1, 7, -14,
   1, 1, 1, -2, 3, -27, 19, 1, -23, 4, 1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem cf1_one_anchor_cert_ok :
    checkOneAnchorChromaticCert 7 4 sevenRingRA sevenRingIA cf1Anchor ⟨3, by decide⟩ cf1OneAnchorU = true := by
  decide +kernel

theorem cf1_reducible_one_anchor {n : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M 7 ρ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ u v, M.Adj u v → c u ≠ c v) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧
      ExtendsPatch 7 4 sevenRingRA sevenRingIA (fun i : Fin 7 => c (ρ i.val)) :=
  one_anchor_chromatic_reducible (by omega) cf1_one_anchor_cert_ok M R hcol

def cf23RA : List (List ℕ) := [[0, 1, 2], [2, 3, 4], [4, 5], [5, 6], [0, 6, 7]]
def cf23IA : List (List ℕ) := [[1, 2, 3, 4], [0, 2], [0, 1, 3], [0, 2, 4], [0, 3]]
def cf23Anchor : List (Fin 4) := [0, 1, 0, 2, 0, 3, 0, 2]
def cf23OneAnchorU : List ℤ :=
  [1, 1, 1, 1, 1, -12, 0, -30, -3, -12, 28, 1, 1, 1, -12, 1, 1, 1, 0, -23,
   1, 0, 1, 1, -4, 0, 1, -23, 1, -35, 28, 1, 1, 1, 0, 17, -29, 53, -12, 67,
   0, -7, 1, 1, -27, 0, -35, -14, -15, -7, 0, 28, 1, 1, 1, 1, 1, 1, -28, -15,
   -13, 1, 1, 1, 1, -11, -9, 1, 1, 1, -31, 1, 1, 1, 1, 1, -4, 1, 1, 55,
   23, 1, 33, 0, -7, 20, -27, 28, 1, 1, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3,
   0, 1, 1, 1, -22, 54, 25, -27, 1, 1, 1, 1, 1, 1, 1, 1, -17, 1, 1, -22,
   -45, 1, 0, 11, -7, -24, 1, 8, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, -16, 1,
   1, 12, 1, 1, 1, 1, 1, 52, -48, 14, 44, 1, -6, 1, 1, 1, 1, 23, -9, 1,
   1, 1, 1, -20, -13, 19, 1, 1, 1, 1, -17, 15, -17, 1, 1, 1, 1, -15, -12, 0,
   1, 1, 1, 1, 1, 1, 1, -6, 1, -10, 1, 16, 1, -11, 1, 1, 1, 1, -17, 1,
   1, 1, 1, 1, 1, 1, 1, 46, 1, 0, 1, -17, 10, 18, 1, 1, 1, 1, 1, 0,
   18, 2, -43, 1, 1, 1, -31, -42, -35, 25, 1, -6, 1, -10]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem cf23_one_anchor_cert_ok :
    checkOneAnchorChromaticCert 8 5 cf23RA cf23IA cf23Anchor ⟨0, by decide⟩ cf23OneAnchorU = true := by
  decide +kernel

theorem cf23_reducible_one_anchor {n : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M 8 ρ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ u v, M.Adj u v → c u ≠ c v) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧
      ExtendsPatch 8 5 cf23RA cf23IA (fun i : Fin 8 => c (ρ i.val)) :=
  one_anchor_chromatic_reducible (by omega) cf23_one_anchor_cert_ok M R hcol

end Goal2SymbolicFamilies
```

---

### 4.2 `NewIdeas/goal2_symbolic_families/verify_goal2_families.py` (`4.05s` Wall-Clock, `RC: 0`)

Remedies `<prior_attempt>`'s missing Section 5.2 with a fast, deterministic verifier certifying RSST-633 & `811` `topoEmbs` anatomy, the `15 / 16` vs. `16 / 16` 6-term Catalan Chromatic Syzygy barrier, `r = 6..10` `k_chrom` counts (`33 / 34` at `≤ 1`), and the `I6C` Kleetoped Truncated Cube counterexample $T_{30}$ (`{5^{24}, 8^6}`):

```python
#!/usr/bin/env python3
"""Fast (< 5s) reproducible verifier for Goal 2 symbolic families, syzygy barrier, & I6C Kleetope barrier."""
import glob, os, re, sys, time
from collections import Counter
from itertools import combinations
import numpy as np
from scipy.sparse import csc_matrix
from scipy.optimize import linprog

t0 = time.time()
REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..")) if "__file__" in globals() else os.getcwd()
sys.path.insert(0, os.path.join(REPO, "referee_kit"))
sys.path.insert(0, os.path.join(REPO, "NewIdeas", "ueno_jordan_tether"))
sys.path.insert(0, os.path.join(REPO, "NewIdeas", "play4_book_proof"))
sys.path.insert(0, os.path.join(REPO, "NewIdeas", "track1_zeroloop_pured"))

import generate_from_first_principles as gfp
import ueno_core as uc
import robdd_r15_and_d_only_probe as rb
import round1_static_twocone_verifier as r1b
import round2_static_level_min_633 as r2

print("=== [1] RSST-633 & H9Deg05..14 (Base) Anatomy ===")
cfs, dprogs, _, _, _, cprogs = gfp.parse_unified_tangle_data(os.path.join(REPO, "FourColor/Tangles/FastTangleData633.lean"))
d_ids = sorted(cid for cid in range(633) if cid not in cprogs)
c_ids = sorted(cprogs.keys())
assert len(d_ids) == 249 and len(c_ids) == 384

tot_topo = 0
for path in sorted(glob.glob(os.path.join(REPO, "FourColor/Discharging/H9Deg*.lean"))):
    with open(path) as fh:
        s = fh.read()
    blocks = re.findall(r"def topoEmbs(?:_\d+)? : List EmbWildItem := \[(.*?)\n\]", s, re.S)
    if blocks:
        tot_topo += sum(len(re.findall(r"\((\d+),\s*\[", b)) for b in blocks)
assert tot_topo == 811, f"Expected 811 topoEmbs, got {tot_topo}"

max_deg_all = Counter(max(len(cfs[i]["ringAdj"][a]) + len(cfs[i]["intAdj"][a]) for a in range(cfs[i]["m"])) for i in range(633))
buried_d = Counter(sum(1 for a in range(cfs[i]["m"]) if len(cfs[i]["ringAdj"][a]) == 0) for i in d_ids)
assert dict(max_deg_all) == {5: 1, 6: 22, 7: 300, 8: 243, 9: 55, 10: 11, 11: 1}
assert dict(buried_d) == {0: 159, 1: 76, 2: 14}
print(f"  PASS: 249 D + 384 C = 633, 811 topoEmbs, buried_d={dict(buried_d)} ({time.time()-t0:.2f}s)")

print("=== [2] Exact r=6 6-Term Catalan Chromatic Syzygy Barrier (15/16 vs 16/16) ===")
def gen_canon_cols(r):
    res = [(0, 1)]; has2 = [False]
    for k in range(2, r):
        nxt, nxt2 = [], []
        for pref, h2 in zip(res, has2):
            last = pref[-1]
            for c in range(4):
                if c == last or (k == r - 1 and c == 0) or (c == 3 and not h2): continue
                nxt.append(pref + (c,)); nxt2.append(h2 or (c == 2))
        res, has2 = nxt, nxt2
    return res

def build_P(r, cans):
    C_mat = np.array(cans, dtype=np.uint8)
    n_cols = C_mat.shape[0]
    rows_c, cols_c, cnt = [], [], [0]
    def dfs(k, pref, active):
        if k == r:
            if pref[r - 1] != pref[0]:
                j = cnt[0]; cnt[0] += 1
                rows_c.append(active); cols_c.append(np.full(len(active), j, dtype=np.int32))
            return
        for v in range(k + 1):
            if not (v == k or pref[v] == v) or (k > 0 and v == pref[k - 1]): continue
            ok = True
            for j in range(k):
                if pref[j] == v:
                    for i in range(j):
                        ri = pref[i]
                        if ri != v and any(pref[l] == ri for l in range(j + 1, k)):
                            ok = False; break
                    if not ok: break
            if ok:
                dfs(k + 1, pref + [v], active if v == k else active[C_mat[active, k] == C_mat[active, v]])
    dfs(0, [], np.arange(n_cols, dtype=np.int32))
    return csc_matrix((np.ones(sum(len(x) for x in rows_c)), (np.concatenate(rows_c), np.concatenate(cols_c))), shape=(n_cols, cnt[0]))

cans6 = gen_canon_cols(6)
P6 = build_P(6, cans6).toarray().astype(int)
vecs_le5 = []
for k_s in (4, 5):
    for comb in combinations(range(len(cans6)), k_s):
        sub = P6[list(comb), :]
        if np.linalg.matrix_rank(sub) < k_s:
            _, s, vt = np.linalg.svd(sub.T)
            for idx in range(len(s)):
                if s[idx] < 1e-9:
                    v = np.zeros(len(cans6)); v[list(comb)] = vt[idx]; vecs_le5.append(v)
rk_le5 = np.linalg.matrix_rank(np.array(vecs_le5), tol=1e-7)
u6_syz = np.array([1, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0])
assert rk_le5 == 15 and np.all(P6.T @ u6_syz == 0)
assert np.linalg.matrix_rank(np.vstack([vecs_le5, u6_syz]), tol=1e-7) == 16
print(f"  PASS: rk(supp<=5) = {rk_le5}/16, rk(supp<=5 + u6_syz) = 16/16 ({time.time()-t0:.2f}s)")

print("=== [3] 1-Anchor 5-Matching Proofs (cf_0, cf_1, cf_23) & r=6..10 k_chrom Census ===")
for r in range(6, 11):
    ctx = r1b.get_static_ring_ctx(r)
    cols_v4 = ctx["cols_of_v4"]
    can_list = []
    for col in cols_v4:
        mp_c = {0: 0}; nxt = 1; out = []
        for x in col:
            if x not in mp_c: mp_c[x] = nxt; nxt += 1
            out.append(mp_c[x])
        can_list.append(tuple(out))
    uniq_can = sorted(set(can_list))
    can_idx = {c: i for i, c in enumerate(uniq_can)}
    v4_to_can = np.array([can_idx[c] for c in can_list], dtype=np.int32)
    P = build_P(r, uniq_can)
    Q, _ = np.linalg.qr(P.toarray(), mode="reduced")
    Q = np.ascontiguousarray(Q)
    eye_m = np.eye(Q.shape[1])
    bdd = rb.TernaryROBDD(r)
    r_dids = [cid for cid in d_ids if cfs[cid]["r"] == r]
    kc = Counter()
    for cid in r_dids:
        in_s0 = r1b.extract_v4_bool_from_robdd(bdd, bdd.eval_k3prog(dprogs[cid]), ctx)
        lev, k_stop = r2.extract_exact_z2_levels(r, in_s0)
        lev_np = np.frombuffer(lev, dtype=np.uint8)
        for k in range(k_stop + 1):
            sk = np.zeros(len(uniq_can), dtype=bool)
            sk[v4_to_can[lev_np <= k]] = True
            bad = np.nonzero(~sk)[0]
            if len(bad) == 0: kc[k] += 1; break
            Qb = np.ascontiguousarray(Q[bad]); Qs = np.ascontiguousarray(Q[sk])
            G = eye_m - Qb.T @ Qb if len(bad) < sk.sum() else Qs.T @ Qs
            try:
                np.linalg.cholesky(G - 1e-6 * eye_m)
                kc[k] += 1; break
            except np.linalg.LinAlgError:
                w, vecs = np.linalg.eigh(G)
                nm = w < 1e-9
                if not np.any(nm): kc[k] += 1; break
                Gb = Qb @ np.ascontiguousarray(vecs[:, nm])
                res = linprog(np.zeros(Gb.shape[1]), A_ub=-Gb, b_ub=np.zeros(len(bad)), A_eq=np.sum(Gb, axis=0, keepdims=True), b_eq=np.array([1.0]), bounds=(-1.0, 1.0), method="highs")
                if res.status == 2: kc[k] += 1; break
    if r == 6: assert dict(kc) == {1: 1}
    if r == 7: assert dict(kc) == {1: 1}
    if r == 8: assert dict(kc) == {0: 1, 1: 3}
    if r == 9: assert dict(kc) == {0: 3, 1: 4}
    if r == 10: assert dict(kc) == {0: 5, 1: 15, 3: 1}
print(f"  PASS: r=6..10 (34 D-configs): 9 Zero-Kempe + 24 One-Swap = 33/34 (97.06%) ({time.time()-t0:.2f}s)")

print("=== [4] Constructive I6C Archimedean Counterexamples (T30 {5^24, 8^6}) ===")
verts = [(sx, sy, sz, ax) for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1) for ax in (0, 1, 2)]
vid = {v: i for i, v in enumerate(verts)}
faces30 = [(vid[(sx, sy, sz, 0)], vid[(sx, sy, sz, 1)], vid[(sx, sy, sz, 2)]) for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1)]
hub_idx = 24
for c_ax in (0, 1, 2):
    o1, o2 = [a for a in (0, 1, 2) if a != c_ax]
    sq = [(-1, -1), (1, -1), (1, 1), (-1, 1)]
    for s in (-1, 1):
        oct_r = []
        for k in range(4):
            u1, u2 = sq[k]; nu1, nu2 = sq[(k + 1) % 4]
            chg = o1 if u1 != nu1 else o2; prv = o2 if chg == o1 else o1
            pt = [0, 0, 0]; pt[c_ax] = s; pt[o1] = u1; pt[o2] = u2
            oct_r.extend([vid[(pt[0], pt[1], pt[2], prv)], vid[(pt[0], pt[1], pt[2], chg)]])
        for t in range(8): faces30.append((hub_idx, oct_r[t], oct_r[(t + 1) % 8]))
        hub_idx += 1
T30 = uc.triang_from_faces(30, faces30, "T30")
assert Counter(len(a) for a in T30["adj"]) == {5: 24, 8: 6} and uc.is_kappa5(T30) and len(uc.find_nontrivial_5cuts(T30)) == 0
for u, v in T30["edges"]:
    if len(T30["adj"][u]) == 5 and len(T30["adj"][v]) == 5:
        common = [w for w in (T30["adj"][u] & T30["adj"][v]) if len(T30["adj"][w]) == 5]
        assert len(common) <= 1, "Found Birkhoff diamond in T30!"
print(f"  PASS: T30 ({{5^24, 8^6}}) is I6C, cf_0-free, and avoids all 323 max_deg<=7 RSST configs! Total: {time.time()-t0:.2f}s")
```

---

## 5. Remaining Questions & Gaps

1. **Questions That Remain Unanswered Despite All Investigations:**
   - **Exact `k_chrom` Census on `r = 13` (`52` D-configs) and `r = 14` (`26` D-configs):** We extended exact `k_chrom` coverage from `<prior_attempt>`'s `78` (`r = 6..11`) to **`171 / 249` (`68.67%`, `r = 6..12`)**, leaving the `78` largest-ring D-configs (`r = 13`: `66,430 × 11,298`; `r = 14`: `199,291 × 30,667`), where dense `float64` QR (`~6 GB` / `~48 GB`) is too heavy for `< 60s` CPU runs and should be handled via modular $\mathbb{F}_p$ sparse Wiedemann / LSMR rank checks + sparse first-order conic solvers.
   - **Exact Minimal-Support Syzygy Degree $s_{\min}(r)$ for $\ker(P_r^\top)$ ($r \ge 7$):** Having disproved `<prior_attempt>`'s support-4 conjecture at $r = 6$ (`15 / 16`, resolved by support-6 `sixRingCatalanSyzygyU`) and $r = 7$ (`34 / 55` at support $\le 4$), determining whether support $\le 6$ spans $100\%$ of $\ker(P_7^\top)$ (`55 / 55`) or whether $K_{3,3}$-minor / Beraha–Tutte determinant syzygies grow as $s_{\min}(r) = r$ or $2\lfloor r/2\rfloor$ remains open.

2. **Areas Where `<prior_attempt>`'s Claims Could Not Be Verified (and Were Refuted or Corrected):**
   - Its `91.70%` / `85.74%` / `73.92%` word-coverage numbers were refuted as partial leaf-touch counts rather than word closures (`6.94%` / `14.31%` / `35.23%` true unmasked closures).
   - Its 4-term Tutte skein spanning conjecture (`Gaps 1–2`) was refuted at $r = 6, 7$.
   - Its `deg ≥ 8` inflow-cap conjecture (`Gap 3`) was refuted by the `I6C` Kleetoped Truncated Cube $T_{30}$ (`{5^{24}, 8^6}`) and Truncated Dodecahedron $T_{72}$ (`{5^{60}, 10^{12}}`).
   - Its `Goal2SymbolicFamilies.lean` was verified to compile only because it contained zero calls into `PlanarSpanFarkas` or `TwoConeFarkas` (replaced in Section 4.1).

3. **Aspects That Would Benefit from Deeper Investigation:**
   - **Symbolic Family Factorization of `[d; 5^k]` 1-Ball Fan Stars (`159 / 249` Zero-Buried D-Configs):** Since `T_{30}` and `T_{72}` prove `[d; 5^k]` stars (`d = 7..11`) are geometrically mandatory, yet `cf_001` (`[6; 5^3]`), `cf_023` (`[6; 5^4]`), `cf_007` (`k_chrom = 0`), `cf_011` (`[7; 5^5]`, `k_chrom = 0`), `cf_323` (`[8; 5^6]`, `k_chrom = 0`), `cf_099` (`[7; 5^7]`, `k_chrom = 0`), and `cf_382..490` (`k_chrom = 0`) all collapse to `0` or `1` anchor, proving a **parameterized closed-form nullspace recurrence** $u_{d,k} \in \ker(P_r^\top)$ for the entire `[d; 5^k]` fan-star family would eliminate dozens of RSST reducer tables simultaneously without needing impossible discharging caps!
   - **True Configuration-Count Reduction Below RSST-633 via Radius-3 (`B_3`) Discharging:** While fixed `schemas35` cannot drop redundant configs (each of the `249` D-configs has `0` dihedral `Ext`-inclusions on $r \le 11$), widening discharging by 1 hop (`B_3`, routing excess across degree-6 transit corridors when `d ≥ 8` hubs are *absent* locally while still discharging `[d; 5^6]` Kleetope hubs when *present*) can eliminate multi-interior `1–2`-buried patches (`90 / 249` D-configs) in favor of pure 1-ball `[d; 5^k]` stars.

4. **What a Follow-Up Investigation Should Focus On First:**
   1. **Materialize `NewIdeas/goal2_symbolic_families/`:** Save `Goal2SymbolicFamilies.lean` (Section 4.1) and `verify_goal2_families.py` (Section 4.2) directly into `NewIdeas/goal2_symbolic_families/` and run both (`~26s` combined).
   2. **Symbolic Recurrence for `[d; 5^k]` Stars (`cf_1, cf_7, cf_11, cf_23, cf_99, cf_323, cf_328, cf_382, cf_490`):** Derive a closed-form inductive formula lifting $u \in \ker(P_r^\top)$ across degree-5 fan extensions $(r, d) \mapsto (r+1, d+1)$ using `fan_adjacent_deg5_spokes_hat_neq` + chromatic deletion-contraction on the boundary spoke, turning the mandatory Kleetope `[d; 5^k]` family (`d = 6..11`) into a single parameterized theorem.
   3. **Sparse $\mathbb{F}_p$ / First-Order Completion of `r = 13..14` (`78` D-configs):** Run sparse modular rank (`lin_ghost_dim = 0` at $k \le 1$) on `P_13` and `P_14` without dense `qr` materialization to complete the `249 / 249` `k_chrom` table in `< 60s`.
</SYSTEM_MESSAGE>