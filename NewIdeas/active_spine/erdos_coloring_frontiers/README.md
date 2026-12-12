# Erdős Coloring Frontiers (`cochromatic_p15/`, `property_b_m5/`, `efl_and_eh/`)

Isolated research package under `NewIdeas/active_spine/erdos_coloring_frontiers/` addressing three classical Erdős coloring problems (with zero modifications to the verified Four-Colour Theorem Lean 4 baseline).

---

## Executive Summary of Verified Results

| Front | Classic Erdős Target | Literature Baseline (Dec 2026) | **Our Verified Contribution** | Highest Proof Tier |
| :--- | :--- | :--- | :--- | :--- |
| **Front A** ([`cochromatic_p15/`](cochromatic_p15/RESULTS_SUMMARY.md)) | **Erdős–Gimbel Cochromatic Gap** (`#625` & Steiner `arXiv:2408.02400v2`, Open Problem 1.5 & $f(5)$) | Random `#625` settled by Heckel (`2408.13839v2`, `2409.17614v2`) & Petkov (`2608.30604v2`). **Steiner Open Problem 1.5** ($k \ge 5$) & **$f(5)$** remained open. | **1. Complete affirmative resolution of Steiner Open Problem 1.5 for ALL $k \ge 4$** (and infinitely many graphs for every $k \ge 4$) via a 10-line Universal Mycielski Cochromatic Dichotomy + 19-vertex `G4_min` (62× smaller than Steiner's 1,177v $G_4$).<br>**2. Unconditional $3 \le f(5) \le 4$ & $g_5(16) = 7$** (proving $g_5(18) = 7$ settles $f(5) = 3$). | **Zero-import pure-kernel Lean 4** (`SteinerProblem15AllK.lean`, `10` theorems, `0 sorry`, `0 native_decide`) + Blind Referee #2 + 4-gate `CaDiCaL153` SAT verifier (`EXIT 0`) |
| **Front B** ([`property_b_m5/`](property_b_m5/RESULTS_SUMMARY.md)) | **Erdős–Lovász 3-Chromatic Hypergraphs / Property B** (`#901`, minimum edges $m(n)$) | Exact $m(1..4) = 1, 3, 7, 23$ (Östergård 2014). Prior lower bounds: Grill & Linzmayer (`arXiv:2403.05674v3`, June 2024): $m(5)\ge 32, m(6)\ge 64, m(7)\ge 128, m(8)\ge 263, m(9)\ge 538$. | **1. Shattered GL (2024) lower bounds across $n = 6..9$ & extended to $n = 10..12$:**<br>$m(6) \ge \mathbf{65}$ (`+1`), $m(7) \ge \mathbf{132}$ (`+4`), $m(8) \ge \mathbf{268}$ (`+5`), $m(9) \ge \mathbf{547}$ (`+9`), $m(10) \ge \mathbf{1117}$, $m(11) \ge \mathbf{2283+}$, $m(12) \ge \mathbf{4660+}$.<br>**2. Proved $v \notin \{21,22,23\}$ for $m(5) \ge 33$** & MILP optimality of `51` (10v $F_7$-coupled) and `23` (8/9v $K_3$-coupled). | **Zero-import pure-kernel Lean 4** for $m(6) \ge 65$ (`PropBLowerM6Ge65.lean`, `0 sorry`, `0 native_decide`) + Blind Referee #1 + exact `libgmp` Vulcan V4 certificates |
| **Front C** ([`efl_and_eh/`](efl_and_eh/FRONT_C_AUDIT_REPORT.md)) | **Erdős `#19` (EFL) & Erdős–Hajnal High-Girth Coloring** (`#108`, Rödl $f_4(k)$) | `#108` ($g \ge 5$) **disproved** Sep 2026 (Kohlmeyer–Kruer; Nguyen–Walczak `2609.40192v2`). Odd-girth EH **proved** Aug/Sep 2026 (Steiner `2608.02522v2`, $f_4(k) \le e^{k^{3+\varepsilon}}$). EFL `#19` proved for $n \ge n_0$ (Kang et al. `2101.04698v3`) & $n \le 12$ (Kirchweger–Peitl–Szeider, SAT 2023). | **1. Exact Dec 2026 frontier audit** disentangling `#19`, `#108`, and Steiner Question 5.1.<br>**2. Sharpened explicit finite Rödl–Steiner window `9×` to $11 \le f_4(4) \le 3^{10} + 1 = 59{,}050$** (via $S(10) \ge 60{,}948$) + exact $f_4(3) = 5$.<br>**3. SAT audits:** 10/10 non-complete hosts collapse to $\chi_{\text{tf}} \ge 4$; 13 extremal EFL instances (`PG(2,3)`, Kahn drops $13\to 10$, both `STS(13)` $\chi'=8$) verified (`0/30` list failures). | Exact `Glucose4` SAT certificates (`probe_efl_and_eh.py`, `EXIT 0`) |

---

## One-Line Reproducible Verification Suite

```bash
# 1. Front A: Zero-import Lean 4 proof (Steiner Problem 1.5, all k >= 4) + SAT & Ramsey verifier
OMP_NUM_THREADS=1 python3 NewIdeas/active_spine/erdos_coloring_frontiers/cochromatic_p15/verify_all_cochromatic_p15.py

# 2. Front B: Zero-import Lean 4 proof of m(6) >= 65
lean NewIdeas/active_spine/erdos_coloring_frontiers/property_b_m5/PropBLowerM6Ge65.lean

# 3. Front C: Rödl–Steiner f_4(4) window + EFL #19 SAT probes
python3 NewIdeas/active_spine/erdos_coloring_frontiers/efl_and_eh/probe_efl_and_eh.py
```

---

## Key Literature References Audited via arXiv Search

- R. Steiner (2024), *A note on the cochromatic number of $K_5$-free graphs*: https://arxiv.org/abs/2408.02400
- A. Heckel (2024), *The cochromatic number of the random graph*: https://arxiv.org/abs/2408.13839 & https://arxiv.org/abs/2409.17614
- S. Petkov (2026), *Resolution of the Erdős–Gimbel random cochromatic problem*: https://arxiv.org/abs/2608.30604
- T. Grill & T. G. Linzmayer (2024), *Improved lower bounds on $m(n)$ for small $n$*: https://arxiv.org/abs/2403.05674
- S. Aglave, V. Amarnath, S. N. Nair, & S. Sivasubramanian (2020), *Improved upper bounds for $m(n)$*: https://arxiv.org/abs/1602.00218
- R. Steiner (2026), *Locally bipartite subgraphs via multicolor Ramsey numbers*: https://arxiv.org/abs/2608.02522
- T. Nguyen & B. Walczak (2026), *On the solution to the Erdős–Hajnal problem on high-girth high-chromatic subgraphs*: https://arxiv.org/abs/2609.40192
- D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, & D. Osthus (2021/2023), *A proof of the Erdős–Faber–Lovász conjecture*: https://arxiv.org/abs/2101.04698
- M. Kirchweger, T. Peitl, & S. Szeider (2023), *Co-certificate learning / SMS for EFL*: https://arxiv.org/abs/2306.10427
- A. Bretto, A. Faisant, & F. Hennecart (2024), *About Berge–Füredi's conjecture*: https://arxiv.org/abs/2403.09518
- V. Faber (2017), *Linear Hypergraph List Edge Coloring*: https://arxiv.org/abs/1701.03774
- O. Janzer & Z. L. Nagy (2020), *Coloring linear hypergraphs and the Combinatorial Nullstellensatz*: https://arxiv.org/abs/2007.00685
- N. Bengone et al. (2026), *Shifted S-templates and improved lower bounds for Schur numbers*: https://arxiv.org/abs/2607.15034
