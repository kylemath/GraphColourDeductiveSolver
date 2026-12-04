# Steinberger All-Degree ($r \le 14$) Pure-D Program — Exact-$\mathbb{Z}$ Results, Compression, Dual Barriers & Honest Splice Audit

**Scope & Isolation:** All artifacts generated strictly inside `NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/`. Zero modifications to tracked baseline proof files (`FourColor/`, `SimpleGraph/`, `Challenge.lean`, `referee_kit/`), Front 1 (`front1_pured_zeroloop/`), or Phase 11 committed artifacts (`e08dd9ccd`). Zero C-configurations, zero unverified configurations, zero floating-point arithmetic in exact-$\mathbb{Z}$ verifiers.

---

## Executive Summary (Zero-Trust Status)

| Component / Regime | Status | Exact Verified Result |
| :--- | :--- | :--- |
| **1. Phase 11 `{5, 6, 7}` Bank Compression** | **VERIFIED EXACT MILP OPTIMUM** | **`2,893 → 1,821`** standalone `dred_exact`-verified $r \le 14$ Pure-D configs (`-37.05%`, `-1,072` saved; `1,001` fewer than Steinberger 2010's `2,822` at $r \le 16$). Independent from-scratch check: `LEAKED = 0` across all `396,654` `{5,6,7}` 2-balls (`252,175` killed directly, `wac = 0`, `144,479` alive), `539/539` crowns, `2,458/2,458` diamonds, `9,224/9,224` DAG entries, `146` wedge2 killers, and `t57_5` (`CFG 1959`). |
| **2. Pure-$B_2$ Dual Barrier (Farkas Theorem)** | **PROVED EXACT-$\mathbb{Q}/\mathbb{Z}$** | Across ALL `144,479` surviving `{5, 6, 7}` 2-balls and ALL `K = 1,833` mirror-closed antisymmetric `edge10` orbits: exact Carathéodory-minimal `464`-tile Farkas witness (`A^T n = 0` over all `1,833` orbits, $P/N = 43316969008085566096 / 1476441881184238226625 \approx +0.0293387566 > 0$, gap `2.33e-9` to global IPM). Separately, coarse `Part3B` `L0_spu` (`K = 1,523`) hit a proven dual floor `t*_{L0} >= +0.000324 > 0`. |
| **3. Deep `{5, 6, 7}` (`dist_ge8 >= 4`)** | **VERIFIED EXACT-$\mathbb{Z}$** | Closed unconditionally by `phase11_exact_int_certificate.npz` (`S1 = 10^9`, `max_q <= -3,037,546 * M1 = -27,365,251,914 < 0` at `S_glob = 9,009,000,000,000`), now backed by the exact-minimum **`1,821`-config** $r \le 14$ Pure-D bank. |
| **4. High-Degree Reservoirs (`d >= 15` & `d = 10..14`)** | **VERIFIED EXACT-$\mathbb{Z}$** | **Proved `d >= 15` 5-gram theorem:** under `front1_orig` (`385` schemas) + our `11,667`-config $r \le 14$ Pure-D bank, **`0 / 41`** surviving spokes into `9+` reach `6/10`, so every surviving spoke transfers `<= 5/10` (`0.5`). Thus $Q_{\text{all}}(d) \le (6 - d/2) S_{\text{glob}} \le -1.5\,S_{\text{glob}}$ for all $d \ge 15$ (**`>= 0.1000 * S_glob` free reservoir per spoke at $d = 15$!**). Also `0 / 3,158` tight words on `d = 10..14` ($Q_{\text{all}} \le -0.1\,S_{\text{glob}}$ everywhere). |
| **5. Real Exact-$\mathbb{Z}$ Splice Engine (`G_mix`)** | **VERIFIED EXACT-$\mathbb{Z}$** | Wired REAL `pumped_678_to_9plus_ckpt` (`765` schemas, `1,510` oriented rules; unit-tested `404/404` darts against `referee_kit`) + REAL `phase11_exact_int_certificate.npz` into `splice_all_degree_exact_int.py` at `S_glob = 9,009,000,000,000` (`0` floats) on a `642`-vertex mixed spherical triangulation (`deg ∈ {5,6,7,8,9,15}`, `dist_to_ge8 ∈ {0,1,2,3,>=4}`). Exact conservation (`sum(Delta_base) = sum(Delta_drain) = 0`, `sum(Q_glob) = 12 * S_glob`) & `dist = 0, 1` isolation pass unconditionally. |
| **6. All-Degree Seam (`dist_ge8 = 0, 1, 2, 3`)** | **OPEN — EXACT OBSTRUCTIONS QUANTIFIED** | Direct splicing of unmodified Phase 11 (`±5.37`, gauge-invariant floor `4.3979`) against unmodified Front 1 (`481` tight `d=8`, `137` tight `d=9` at `q == 0`; `3` open `lmax = 8` `d = 7` words at `+0.1`) is **mathematically blocked** by 4 exact-$\mathbb{Z}$ obstructions (including a structural `dist = 3` `diamond12` `fxu/fxv` wing leak whenever `om != 0`). Exact 2-step closure specification is given below. |

---

## 1. Exact Minimum-Cardinality Compression of Phase 11's `{5, 6, 7}` $r \le 14$ Pure-D Bank

**Script & Artifacts:**
- [`run_phase11_bank_compression.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/run_phase11_bank_compression.py)
- [`phase11_compressed_567_pured_bank.txt`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/phase11_compressed_567_pured_bank.txt) (`1,821` verified $r \le 14$ Pure-D configs)
- [`phase11_compressed_ids.txt`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/phase11_compressed_ids.txt)
- [`phase11_compression_summary.json`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/phase11_compression_summary.json)

Using 4 custom C++ all-hit extractors over every killed object in the Phase 11 exact-$\mathbb{Z}$ proof (`252,175` killed 2-ball tiles, `539` non-topologically-impossible dead `crown15`, `2,458` dead `diamond12`, `9,224` dead 1-step DAG vertices/edges, `146` unique `wedge2` killers, and `t57_5` = `CFG 1959`) followed by exact singleton/superset elimination and HiGHS MILP (`mip_rel_gap = 0.0`, optimal status `7`):

- **Compression:** `2,893 → 1,821` configs (**`-1,072` configs, `-37.05%`**).
- **Exact Global Optimality:** `1,819` configs are forced singletons (each is the unique killer in the `2,893`-bank of at least one required tile/crown/diamond/DAG/wedge2/`t57_5` hyperedge: `949` tiles-only, `102` both, `768` non-tiles-only), leaving `2` minimal multi-hit hyperedges solved optimally by `2/4` active configs (`1,819 + 2 = 1,821`).
- **Ring-Size Histogram (`r <= 14`, `0` C-configs):** `{6: 1, 7: 1, 8: 5, 9: 14, 10: 48, 11: 120, 12: 280, 13: 472, 14: 880}`.
- **Interior-Size Histogram (`m <= 13`):** `{4: 2, 5: 4, 6: 14, 7: 49, 8: 180, 9: 415, 10: 584, 11: 350, 12: 215, 13: 8}`.
- **From-Scratch Verification (`LEAKED = 0`):** Re-running the full `{5, 6, 7}` 2-ball enumerator (`396,654` dihedral 2-balls) with **only** the `1,821`-config subset kills all `252,175` dead tiles directly (`wac = 0`, `alive_in_p11 = 144,479`, `LEAKED = 0`, `3.85s`), preserving `post_phase11_alive.txt` and the entire Phase 11 exact-$\mathbb{Z}$ proof unchanged.

---

## 2. Exact Rational Farkas Dual Barrier on Pure-$B_2$ Discharging

**Script & Artifacts:**
- [`diagnose_b2_dual_barrier.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/diagnose_b2_dual_barrier.py) (Track 1 exact rational Farkas certifier)
- [`certify_b2_edge10_farkas.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/certify_b2_edge10_farkas.py)
- [`b2_edge10_farkas_certificate.json`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/b2_edge10_farkas_certificate.json)

Solving the exact, unregularized, unbounded minimax LP over **all `144,479`** surviving `{5, 6, 7}` 2-balls and **all `K = 1,833`** mirror-closed antisymmetric `edge10` dart-orbit variables via `highs-ipm` (`7.84s`, $t^*_{\text{IPM}} = +0.0293387589$) and feeding the `1,551` dual-active/tight rows into `diagnose_b2_dual_barrier` (`99.56s`):

- **Exact Carathéodory-Minimal Integer Farkas Witness (`464` tiles out of `144,479`):**
  - Exact integer balance $A_{\text{full}}^T n = 0$ independently verified across **all `1,833`** mirror-closed `edge10` orbits (pure Python `int`).
  - Total integer weight $N = 17,717,302,574,210,858,719,500$, exact net Euler charge $P = c^T n = 519,803,628,097,026,793,152 > 0$.
  - **Exact rational lower bound:**
    $$t^*_{\text{edge10}}(U_{144,479}) \ge \frac{43,316,969,008,085,566,096}{1,476,441,881,184,238,226,625} \approx +0.0293387566 > 0$$
    (matching the global `144,479`-row IPM optimum to `2.33 × 10⁻⁹`).
  - **Degree Mass:** `d = 5`: `42.74%`, `d = 6`: `17.45%`, `d = 7`: `39.81%` (net positive spherical curvature `+2.93%`). Notably, `B7_MID = 22394` (`d=7, w=5757777, s=5555755`, the `T_{5,7}` crystal vertex from Phase 10/11) is the #3 highest-weight tile (`2.22%`) in the Farkas witness.
- **Part3B Coarse & Adaptive $B_2$ Frontier:**
  - `L0_spu` (`K = 1,523`, 1-ring-around-`u` `Part3B` basis, [`pure567_L0_mmp_ckpt.json`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/pure567_L0_mmp_ckpt.json)) reached `19 / 241` open words (`best_max_q = +0.001938`) and hit a positive dual floor `t*_{L0} >= +0.000324 > 0` (`It 309`, `12,709` shells).
  - Adaptive `hat2/hat3`-refined `Part3B` (`K = 2,036`, `solve_pure567_adaptive_part3b.py`) reduced open words to `10 / 241` (`by_d = {5: 8, 6: 2}`, `0` `d = 7` open, plateaued at `best_max_q = +0.001020`, `t = 0.000000` through `It 390`) before stopping per Track 1's architectural pivot to exact-$\mathbb{Z}$ splicing.

---

## 3. Exact-$\mathbb{Z}$ High-Degree Reservoir Proof (`d >= 15` & `d = 10..14`)

Using exact `b2_emb_matcher` + `check_word_fast_exact` over our `11,667`-config `dred_exact64`-verified $r \le 14$ Pure-D bank ([`unified_pured_r14_bank_alldeg.txt`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/unified_pured_r14_bank_alldeg.txt), `0` C-configs):

1. **`d >= 15` Surviving 5-Gram Theorem:** Under `front1_orig` (`385` schemas, `SCALE = 10`), raw `compute_exact_cp5_fast` finds `max_5g = 6/10` on exactly `41` `(w, i)` spoke configurations (`1` at `d = 5`, `39` at `d = 6`, `1` at `d = 7`; `d = 8` raw UB is `4/10`). Exhaustive bank-matching proves **`0 / 41`** of those `6/10` spokes survive our `11,667`-config $r \le 14$ Pure-D bank! Therefore every surviving spoke into any vertex of degree $d \ge 9$ transfers at most $5/10$, proving unconditionally for all $d \ge 15$:
   $$Q_{\text{all}}(d) \le \left(6 - \frac{d}{2}\right) S_{\text{glob}} \le -\frac{3}{2}\,S_{\text{glob}} = -13,513,500,000,000,$$
   yielding a free curvature reservoir of **$\ge 0.1000\,S_{\text{glob}}$ (`900,900,000,000`) per spoke** at $d = 15$ (strictly increasing toward $0.5\,S_{\text{glob}}/\text{spoke}$ as $d \to \infty$).
2. **`d = 10..14` Strict Negativity:** **`0 / 3,158`** canonical words at $d \in \{10, 11, 12, 13, 14\}$ are tight ($q = 0$) under `front1_orig` (`100%` satisfy $Q_{\text{all}} \le -0.1\,S_{\text{glob}}$).

---

## 4. Exact-$\mathbb{Z}$ All-Degree Splice Integration & Honest Seam Obstruction Audit

**Script & Artifacts:**
- [`splice_all_degree_exact_int.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/splice_all_degree_exact_int.py) (Track 1 gated-difference splice engine)
- [`verify_steinberger_all_deg_r14_exact_int.py`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/verify_steinberger_all_deg_r14_exact_int.py) (`0.38s`, pure Python `int`, `0` floats)
- [`all_degree_splice_audit.json`](file:///Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/all_degree_splice_audit.json)

### 4.1 Real Mixed-Degree Exact-$\mathbb{Z}$ Conservation & Regime Isolation (PASS)
Wiring REAL `Phi_all` (`pumped_678_to_9plus_ckpt.json`: `765` schemas, `1,510` oriented rules lifted exactly by `72,072×` to `S2 = 720,720`; unit-tested `404/404` darts against `referee_kit`'s `_make_sym_fitter` with `0` discrepancies) and REAL `Phi_567` (`phase11_exact_int_certificate.npz` at `S1 = 10^9`, non-negative face/diamond slack split identically into exact zero-sum transfers) at **`S_glob = lcm(10^9, 720,720) = 9,009,000,000,000`** (`M1 = 9,009`, `M2 = 12,500,000`) on a genuine `642`-vertex mixed spherical triangulation (`chi = 2`, `deg_hist = {5: 37, 6: 591, 7: 11, 8: 1, 9: 1, 15: 1}`, `dist_to_ge8 = {0: 3, 1: 32, 2: 46, 3: 54, >=4: 507}`):
- `sum(Delta_base) == 0`, `sum(Delta_drain) == 0`, `sum(Delta_glob) == 0`, `sum(Q_glob) == 12 * S_glob` (**exact Python `int`, `0` floats**).
- `dist_to_ge8 ∈ {0, 1}` exact isolation verified on all `35` vertices.

### 4.2 Exact-$\mathbb{Z}$ Quantitative Seam Obstructions Blocking Raw Direct Splicing (OPEN)
Auditing the raw unmodified certificates reveals **4 exact obstructions** that prevent `splice_all_degree_exact_int.py` from closing `dist_to_ge8 ∈ {0, 1, 2, 3}` directly with raw Phase 11 + raw Front 1:

1. **Obstruction #1 — Raw Phase 11 `dist = 3` `zp`-Wing Spike (`32×` Over $d = 15$ Spoke Cap):**
   In `phase11_exact_int_certificate.npz`, `min al(opposite wing == 5)` is `-3,276,190,570` (`d=5`), `-2,053,239,790` (`d=6`), `-1,948,695,595` (`d=7`) at `S1 = 10^9`. Gating off `crown15` at `zp >= 8` requires `tau3_zp >= 29,515,200,845,130` (`3.2762 * S_glob`), which is **`32×`** larger than the proved `d = 15` per-spoke reservoir cap (`0.1000 * S_glob`).
2. **Obstruction #2 — Structural `diamond12` `fxu/fxv` `wing8` `dist = 3` Leak (NEW FINDING):**
   In `diamond12(u, v)` with wings `(p, x)`, the outer wing neighbors `fxu, fxv` of `x` lie at **distance 3** from opposite wing `p` even when `deg(x) ∈ {6, 7}` (so `is_clean_edge(u, v)` is `True` while `V(diamond12)` contains a vertex of degree `>= 8` — observed on `40` real edges of `G_mix`!). Gating off `diamond12` when `fxu/fxv >= 8` leaks up to `-min(om) * M1 = +48,357,991,380,699` (`+5.3677 * S_glob`) onto `p` at `dist = 3`, which `tau3_zp` (only firing at `deg(p_wing) == 5`) **does not cover**. Any boundary-safe splice using `splice_all_degree_exact_int.py` MUST enforce **`om == 0`** (zero `wing8` transfers in `diamond12`).
3. **Obstruction #3 — Raw Phase 11 `dist = 2` Potential Jump & Non-Gauge Floor:**
   Raw `phase11_exact_int_certificate.npz` has `max|al| = 4.9002`, `max|psi| = 4.4329`, `max|phi| = 4.8557`, `max|om| = 5.3677`. Exact `222`-mode zero-effect wing/edge gauge minimization only lowers `max|var|` from `5.3677 → 4.3979`, proving `O(4.4)` is genuinely non-gauge in the raw certificate.
4. **Obstruction #4 — Raw Front 1 `d = 8, 9` Zero-Slack Words & `3` Open `lmax = 8` `d = 7` Words:**
   Under `front1_orig` (`385` schemas, `SCALE = 10`), `481 / 25,395` `d = 8` words and `137 / 2,905` `d = 9` words sit at `q == 0.0000` (zero reservoir for `tau1/tau2/tau3`); under `pumped_678_to_9plus_ckpt` (`765` schemas), `579` `d = 8` and `218` `d = 9` words are tight at `q == 0`, and `3` `lmax = 8` `d = 7` words (`[5,6,5,6,5,7,8]`, `[5,6,7,8,7,5,7]`, `[5,7,5,7,7,5,8]`) remain open at `q = +0.1`.

### 4.3 Exact Two-Step Engineering Specification for Unconditional All-Degree Closure
To close the `dist = 0, 1, 2, 3` seam unconditionally in exact $\mathbb{Z}$ via `splice_all_degree_exact_int.py`:
1. **Bounded Residual `om == 0` Phase 11 Re-Solve:** Anchor `Phi_567` as a tiny residual on top of `Phi_all + Delta_B2` (where `Delta_B2` already achieves `q <= +0.001` with zero seam!), re-solving Phase 11 with **`om == 0`** (eliminating Obstruction #2 identically!), relaxed `bc_bound <= 0.05` (boosting `|t*|` by `~10×`), and `L_infty` cap `|delta_al|, |delta_psi|, |delta_phi| <= 0.005` (bringing `dist = 2, 3` seam spikes down to `<= 0.015`, comfortably inside `0.1000/spoke` at `d >= 15`).
2. **Negative-Slack `d = 8, 9` Reservoir `Phi_all` Re-Solve (`S2 = 720,720`):** Re-solve the `d = 8, 9` & `lmax = 8` `d = 7` `Part3B` LP at higher resolution (`S2 = 720,720`) to push the `481` tight `d = 8` words, `137` tight `d = 9` words, and `3` open `lmax = 8` `d = 7` words strictly below `-0.05`, supplying `>= 0.006/spoke` drain capacity at `d = 8, 9` to absorb the bounded residual seam completely.
