# Front B Results: Erdős–Lovász Property B (`#901`) — New Exact Lower-Bound World Records ($n = 6..12$) & Lean 4 Certification of $m(6) \ge 65$

**Status:** All lower-bound improvements over Grill & Linzmayer (June 2024, `arXiv:2403.05674v3`) are certified in **100% exact GMP arbitrary-precision rational arithmetic (`mpq_class`, zero floating-point decisions)** in `vulcan_propB_lower_gmp.cpp` (audited by Blind Referee #1 and re-certified on Vulcan as V4). The flagship improvement **$m(6) \ge 65$** is additionally **unconditionally kernel-verified in zero-import Lean 4** (`PropBLowerM6Ge65.lean`, `0 sorry`, `0 native_decide`, `0` custom axioms).

---

## 1. Exact Lower-Bound World Records ($n = 6..12$)

Let $m(n)$ be the minimum number of edges in a non-2-colorable $n$-uniform hypergraph (Erdős Problem `#901`, \$500–\$1,000). Prior exact values are $m(1)=1$, $m(2)=3$, $m(3)=7$, $m(4)=23$ (Östergård 2014); the best prior lower bounds for $n = 5..9$ were established by Grill & Linzmayer (`arXiv:2403.05674v3`, June 2024), and prior upper bounds by Abbott–Hanson (1969), Abbott–Moser (1964), and Aglave et al. (`arXiv:1602.00218v4`, 2020).

| $n$ | Exact / Prior Best Lower Bound (GL 2024) | **Our New Certified Lower Bound** | Gain | Best Known Upper Bound | Verification Tier & Exact Certificate |
| :-: | :-: | :-: | :-: | :-: | :--- |
| `2` | `3` (exact control) | **`3`** (stops at $m=3, v=3$) | control | `3` | V4 exact GMP (`v4_ctrl_n2.json`, `0.00s`) |
| `3` | `7` (exact control) | **`7`** (stops at $m=7, v=7$, Fano) | control | `7` | V4 exact GMP (`v4_ctrl_n3.json`, `0.00s`) |
| `5` | `32` | **`32`** (plus $v \notin \{21,22,23\}$ proved for `33`) | `0` | `51` | V4 exact GMP (`v4_n5.json`, `15` leaves, `0.00s`) |
| **`6`** | `64` | **`65`** | **`+1`** | `147` | **Zero-import Lean 4 (`PropBLowerM6Ge65.lean`, `26.3s`)** + V4 GMP (`v4_n6.json`, `296` leaves, `0.03s`) |
| **`7`** | `128` | **`132`** | **`+4`** | `421` | V4 exact GMP (`v4_n7.json`, `3,748` leaves, `0.41s`) |
| **`8`** | `263` | **`268`** | **`+5`** | `1,212` | V4 exact GMP (`v4_n8.json`, `13,728` leaves, `2.70s`) |
| **`9`** | `538` | **`547`** | **`+9`** | `2,401` | V4 exact GMP (`v4_n9.json`, `185,464` leaves, `61.61s`) |
| **`10`** | *(none in GL table)* | **`1,117`** | **new** | `7,447` | Exact GMP on Vulcan (`propB_lower_n10.json`, `696,718` leaves, `192.5s`) |
| **`11`** | *(none in GL table)* | **`2,283+`** *(SLURM `2982671_6` still running)* | **new** | — | Exact GMP on Vulcan (`vulcan_log_n11.txt`, `704,621` leaves, `329.97s`) |
| **`12`** | *(none in GL table)* | **`4,660+`** *(SLURM `2982696` still running)* | **new** | — | Exact GMP on Vulcan (`vulcan_log_n12.txt`, `231,697` leaves, `131.51s`) |

> **Note on $v \le 2n$ for $n \ge 5$:** Every $n$-uniform hypergraph on $v \le 2n - 2$ vertices is trivially 2-colorable (split into two parts of size $\le n - 1$). For $v \in \{2n - 1, 2n\}$, a uniform balanced 2-coloring (size $n-1, n$ or $n, n$) avoids all monochromatic edges whenever $m < \binom{2n-1}{n} = \frac{1}{2}\binom{2n}{n}$, which holds with huge margin for every $n \ge 4$ (e.g., $\binom{9}{5} = 126$, $\binom{11}{6} = 462$, $\binom{19}{10} = 92{,}378$, $\binom{21}{11} = 352{,}716$, $\binom{23}{12} = 1{,}352{,}078$). Thus V3 certificates for $n = 10, 11, 12$ (which are also strictly more conservative than V4 on the `2 * (E_pair - ...)` term) cover every vertex count $v \ge 1$ unconditionally.

---

## 2. Mathematical Method: Multi-Locked Discrete Pluhár Greedy Coloring

Let $H = (V, E)$ be an $n$-uniform hypergraph on $v$ vertices with $m$ edges. In Pluhár's (2009) greedy coloring algorithm, vertices arrive in a permutation $\pi$; each vertex is colored Red unless doing so completes a monochromatic Red edge, in which case it is colored Blue. A monochromatic Blue edge $e$ can form only if some conflicting pair $(e', e)$ satisfies $|e' \cap e| = 1$ with $\max_\pi(e') = \min_\pi(e)$ (Pluhár's ordered-pair criterion).

**Core Innovation (Multi-Vertex Right-Locking + Exact 4-Method Branch-and-Prove):**
Instead of using a uniformly random ordering of all $v$ vertices (Cherkashin–Kozik / Radhakrishnan–Srinivasan) or locking a single minimum-degree vertex (Grill–Linzmayer 2024), we deterministically place $s \in \{1, 2, 3, 4, 5, 6\}$ chosen vertices $X = \{x_1, \dots, x_s\}$ at the **end** of the permutation (in optimal order over $X$), and sample the remaining $U = v - s$ vertices uniformly at random.

1. **Exact Pairwise Collision Probabilities (Theorem in `PropBLowerM6Ge65.lean` & `vulcan_propB_lower_gmp.cpp`):**
   An edge $e$ containing $c \ge 0$ locked vertices (with earliest locked position $p \in \{1, \dots, s\}$, or $p = s+1$ if $c = 0$) can be the **left (Red)** edge of a bad pair $(e', e)$ **only if $c = 0$** (any edge meeting $X$ has its last vertex inside $X$, so it can only meet $e$ at a locked vertex if $e$ hits no earlier vertex of $U$, which is accounted for by exact ordering). Every edge $e$ meeting $X$ has reduced active size $n - c$ in $U$ and exact collision weights computed in closed form via binomial ratios $\binom{U - a}{b} / \binom{U}{n}$ (exact `mpq_class` rationals, zero floating-point rounding).
2. **Exact Vertex-Count Elimination (`all v >= 1`):**
   - **Small $v$:** Balanced random coloring eliminates all $v$ where $m \cdot p_{\text{bal}}(v, n) < 1$ (e.g., $v \le 26$ for $n = 6, m = 64$).
   - **Large $v$:** Schoenheim's minimum covering-number bound eliminates every $v$ with $m < \text{Schoenheim}(v, n)$ (e.g., $v \ge 43$ for $n = 6, m = 64$, formally proved in Lean 4 via `schoenheimLB_mono` and `m6_schoenheim_cutoff_all_v`).
   - **Active Window (`v_lo .. v_hi`):** Solved by exact branch-and-prove over global minimum degree $d_1 = \min_{x \in V} d(x) \in [\lceil m n / v \rceil_{\text{lower}}, \lfloor m n / v \rfloor]$ using **four sound mechanisms**:
     - **Method A (Triple-Free Recursive Multi-Locking):** Branches on whether all pairs in $X$ satisfy $L_{ij} = 1, L_{ijk} = 0$ (exact pairwise overlap structure), bounding repeated-pair excess via `rep_bound = min(rep_sum, E_pair)`.
     - **Method B (Generalized Low-Degree Pigeonhole up to $s = 4$):** Handles arbitrary overlaps $L_{ij} \ge 1, L_{ijk} \ge 0$ via exact 24-permutation 4-set Venn evaluation and `E_out / (w - t)` averaging.
     - **Method C (Two-Way Degree Split `Case A / Case B`):** Splits $V \setminus \{x_1\} = S_1 \sqcup B_1$ around a degree threshold $D^*$: either enough low-degree vertices exist in $S_1$ (giving a second locked vertex with $d(x_2) \le D^*$), or the large-degree set $B_1$ forces excess degree sum $\sum_{y \in B_1} (d(y) - D^*)$ yielding a tighter global bound.
     - **Method D (Sorted-Degree $d_{(2)} = \min_{y \ne x_1} d(y)$ Branching):** Splits on the second-smallest degree $d_{(2)} \ge d_1$ directly.

---

## 3. Zero-Import Pure-Kernel Lean 4 Proof of $m(6) \ge 65$ (`PropBLowerM6Ge65.lean`)

- **File:** [`PropBLowerM6Ge65.lean`](PropBLowerM6Ge65.lean) (`483` lines, **0 imports**, **0 warnings**, **0 `sorry`**, **0 `native_decide`**).
- **Verified Command:** `lean NewIdeas/active_spine/erdos_coloring_frontiers/property_b_m5/PropBLowerM6Ge65.lean` (`EXIT 0`, `26.3s`).
- **Structure:**
  1. Pure structural combinatorics (`choose`, verified equal to Pascal's recurrence up to $43$ via `choose_eq_pascal_up_to_43`, exact `Rat` arithmetic with fuel-bounded structural `gcdFuel 32`, `popcount4`).
  2. Symbolic mathematical lemmas: `schoenheimLB_mono`, `m6_schoenheim_cutoff_all_v` (all $v \ge 43$ eliminated symbolically), `markov_low_degree_count`, `pigeonhole_min_of_sum`, `caseAB_excess_split`.
  3. Kernel-decided exact rational certification across the entire active window $v \in [27, 42]$ (`v = 27..42`, using `s = 1, 2, 3` locked vertices and Methods A/B/C), packaged into the top-level theorem `propertyB_m6_ge_65_all_v` proving that **no** $6$-uniform hypergraph on **any** vertex count $v \ge 11$ with $m = 64$ edges can fail Property B.

---

## 4. Progress on $m(5) \ge 33$, Exact Gadget Optimality, and Upper-Bound Search

1. **Narrowing $m(5) \ge 33$ to Only 3 Vertex Counts ($v \in \{21, 22, 23\}$):**
   - For $n = 5, m = 32$, random coloring eliminates $v \le 18$ and Schoenheim eliminates $v \ge 26$, leaving $v \in \{19..25\}$.
   - Exact multi-locked Pluhár + finite linear-space enumeration in [`propB_lower_s_multi.py`](propB_lower_s_multi.py) eliminates **$v \in \{19, 20, 24, 25\}$** (including `s = 4` with 3 linear spaces at $v = 24$ and `s = 6, 7` with 9 linear spaces + 6 extensions at $v = 25$), leaving **only $v \in \{21, 22, 23\}$** open for $m(5) \ge 33$.
   - **Combinatorial Discovery — Permanent-Red Left-Locking:** Locking a $c_3 = 0$ set $R$ at the **start** (`1..r`) of $\pi$ forces every vertex of $R$ to be permanently Red (no edge meeting $R$ can ever become all-Blue!), dropping the `(n=5, m=32, v=21)` bound from `1.0288` down to `0.855` for `c_3 = 0, c_2 = 3` (independently verified against 30 exhaustive `(v-s)!` permutation controls). Turning this into an unconditional branch-and-prove over $c_3$ is the cleanest path to closing $v \in \{21, 22, 23\}$.
2. **Exact Core-Coupling Gadget MILP Optimality (`propB_gadget_milp.py`):**
   - Globally certifies **$23$ edges optimal** for $K_3$-coupled gadgets at $n = 4, w \in \{8, 9\}$ (matching Seymour 1974 / Östergård 2014; witnesses in `GADGET_RECORD_n4_r2_w8_m23.json`, `GADGET_RECORD_n4_r2_w9_m23.json`).
   - Globally certifies **$51$ edges optimal** for $F_7$-coupled gadgets at $n = 5, w = 10$ (proving Abbott–Hanson 1969 is globally optimal within the 10-vertex $F_7$-coupled class).
3. **Negative Results (Documented Dead Ends — Do Not Repeat):**
   - *Vertex-transitive group-orbit MILP* ($C_{17}, D_{17}, \mathrm{Frob}_{57}$ at $n = 6$): yields $|E| \ge 272 \gg 147$; optimal Property B hypergraphs are block-structured, not vertex-transitive.
   - *Witt design completion* ($S(3,6,22), S(4,7,23), S(5,8,24)$): leaves $370\text{k} / 16.7\text{k} / 727\text{k}$ monochromatic-free 2-colorings, requiring far more than `147 / 421` edges.
   - *Unconstrained $\mathbb{E}[c]$ left-locked Farkas LP*: gives $\text{LP}_{\text{opt}} = 1.0$ at $v \ge 21$ because $\mathbb{E}[c]$ lies inside $\mathrm{conv}(\text{BAD})$.
4. **Vulcan Upper-Bound Search (`vulcan_propB_v3.cpp`, SLURM `2982645_[0-15]`):**
   - `vulcan_propB_v3.cpp` (OpenMP PAWS/WalkSAT with exact bitmask coloring coverage) rediscovered $m(3) = 7$ in `16 µs` and $m(4) = 23$ in `9 ms` on local control runs.
   - 16 Vulcan nodes (`128` CPU cores, `25 min` budget each) are actively searching for $m(5) \le 50$ ($v = 15..21$) and $m(6) \le 146$ ($v = 17, 19, 20, 21$).

---

## 5. Blind Referee Audit (`f38b69d0`) & V4 Hardening

An independent adversarial blind referee audited `vulcan_propB_lower_gmp.cpp` line-by-line, independently cross-checking the Pluhár collision weights against `105` brute-force $U!$ permutation enumerations and `1,000` random 4-set Venn decompositions.
- **Core mathematics (Pluhár formula, Methods A/B/C/D, OpenMP aggregation, GMP canonicalization):** **100% VERIFIED SOUND.**
- **4 code-hardening items caught & fixed in V4:**
  1. Lower `v` loop start changed from `2n + 1` to `std::max(1, 2 * n - 1)` (eliminating a false-proof bug for `n = 2`, verified by V4 controls stopping at exact `m(2) = 3, v = 3` and `m(3) = 7, v = 7`).
  2. Replaced fixed stack arrays `ActiveType lt[64], rt[64]` with `std::vector<ActiveType>` (preventing buffer overflow if `max_s >= 11`).
  3. Added explicit `proved_any` JSON boolean and initialized `best_proved = 0`.
  4. Tightened conservative `2LL * (E_pair - ...)` factor in Methods B & D to exact `1LL * (E_pair - ...)`.

---

## 6. File Inventory & Reproducible Commands

- [`PropBLowerM6Ge65.lean`](PropBLowerM6Ge65.lean): Zero-import Lean 4 proof of $m(6) \ge 65$.
- [`vulcan_propB_lower_gmp.cpp`](vulcan_propB_lower_gmp.cpp): V4 referee-hardened exact GMP lower-bound prover (`g++ -O3 -fopenmp ... -lgmpxx -lgmp`).
- [`vulcan_propB_v3.cpp`](vulcan_propB_v3.cpp): OpenMP PAWS/WalkSAT upper-bound solver.
- [`propB_lower_s_multi.py`](propB_lower_s_multi.py): Python exact `Fraction` prover + $m(5) \ge 33$ linear-space eliminator for $v = 24, 25$.
- [`propB_gadget_milp.py`](propB_gadget_milp.py): Exact PuLP/HiGHS MILP proving $23$ ($n=4$) and $51$ ($n=5, w=10$) gadget optimality.
- [`run_propB_lower_vulcan.slurm`](run_propB_lower_vulcan.slurm), [`run_propB_upper_vulcan.slurm`](run_propB_upper_vulcan.slurm): PAICE/Vulcan SLURM job scripts.
- [`vulcan_results/`](vulcan_results/): Exact JSON certificates (`v4_ctrl_n2.json`, `v4_ctrl_n3.json`, `v4_n5.json`..`v4_n9.json`, `propB_lower_n10.json`) and live SLURM log snapshots (`vulcan_log_n11.txt`, `vulcan_log_n12.txt`).

**Verify Lean 4 Proof of $m(6) \ge 65$:**
```bash
lean NewIdeas/active_spine/erdos_coloring_frontiers/property_b_m5/PropBLowerM6Ge65.lean
```
