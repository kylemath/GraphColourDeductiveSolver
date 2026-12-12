# Front C Audit: Erdős Problem #19 (EFL) & Erdős–Hajnal High-Girth/Odd-Girth Subgraphs (`#108` / Rödl $f_4(k)$)

> **Audit Date:** 12 December 2026  
> **Scope:** Exact 2026 literature verification (using the `literature-search-arxiv` skill + web search), sharpest genuinely open finite/structural targets, and reproducible SAT-certified diagnostic probes (`probe_efl_and_eh.py` $\to$ `front_c_audit_summary.json`).

---

## 1. Exact December 2026 Literature Audit

### (a) Erdős Problem #108 ($g \ge 5$, High-Girth High-Chromatic Subgraphs) — **COMPLETELY DISPROVED (Sep 2026)**
- **J. Kohlmeyer & L. Kruer (Sep 2026):**
  - *A counterexample to Erdős problem 108 via arc graphs*, `https://jenwin.io/papers/erdos108-arc-graphs.pdf` (2026; Lean 4 formalized) and companion note *Erdős problem 108: High chromatic number with six-colour $C_4$-free subgraphs*, `https://conjectures.io/papers/erdos108.pdf` (Sep 2026). *(Note: distributed on `jenwin.io` / `conjectures.io`, not assigned an arXiv ID as of Dec 2026; archived/cited as Refs. [27]–[28] in `arXiv:2609.40192v2`.)*
  - **Main Theorem (Theorem 1.1 / Theorem 1.3 in [NW26]):** For every $k \ge 1$, there exists a finite triangle-free graph $G$ with $\chi(G) > k$ whose $C_4$-free subgraphs are all **6-colorable**. Thus $\ell(5, k) = \infty$ for all $k \ge 6$, disproving Erdős Problem #108.
  - **Method:** Combines an arc-graph (line-digraph) reduction (building on Janzer–Steiner–Sudakov, *Bull. Lond. Math. Soc.* 2026) with a separated-part-size multipartite random construction ensuring bounded-degree subgraphs have bounded average degree.
- **T. Nguyen & B. Walczak (`arXiv:2609.40192v2`, 30 Sep 2026):**
  - *On the solution to the Erdős–Hajnal problem on high-girth high-chromatic subgraphs* (`https://arxiv.org/abs/2609.40192`).
  - **Theorem 1.4 (Sharp Optimization `6 → 3`):** For every $k \ge 1$, there exists a finite triangle-free graph $G$ with $\chi(G) > k$ whose $C_4$-free subgraphs are all **3-colorable** (2-degenerate bounded-degree core via Lemma 5.1 stability refinement).
  - **Theorem 1.5 (Complete Finiteness Dichotomy):** $\ell(g, k)$ (largest $\chi(G)$ avoiding girth-$\ge g$, $\chi > k$ subgraphs) is finite **if and only if $g = 4$ or $k \in \{1, 2\}$** (since any triangle-free graph with $\chi \ge 3$ already contains an odd cycle $C_{\ge 5}$ of girth $\ge 5$ and $\chi = 3$).
  - **Theorems 1.6 & 1.7 (with R. Steiner, Oct 2026):** For all $s \ge t \ge 2$, triangle-free graphs of arbitrarily large $\chi$ exist whose $K_{s,t}$-free subgraphs are all $(t+1)$-colorable; consequently, a finite graph $H$ is $\chi$-avoidable iff $H$ is non-bipartite.
- **Precursor Lower Bound (SODA 2026):** S. Pettie, G. Tardos, & B. Walczak (*On a clique game and the Erdős–Hajnal problem on high-chromatic high-girth subgraphs*, SODA 2026, pp. 2903–2927) proved via Burling graphs that any $f_5(k)$ (if finite) would need tower height linear in $k$, foreshadowing the $C_4$ barrier.

### (b) Raphael Steiner (Aug/Sep 2026) — **Odd-Girth Erdős–Hajnal PROVED + Single-Exponential Rödl $f_4(k)$**
- **R. Steiner (`arXiv:2608.02522v2`, v1 3 Aug 2026, v2 7 Sep 2026):**
  - *Locally bipartite subgraphs via multicolor Ramsey numbers* (`https://arxiv.org/abs/2608.02522`, 28 pp.; explicitly supersedes v1s of `arXiv:2608.02522` and `arXiv:2608.02537`, the latter originally titled *The Erdős–Hajnal conjecture for odd-girth*).
  - **Theorem 1.3 (Odd-Girth Erdős–Hajnal / Mohar–Wu 2018 Conjecture):** For every fixed odd $g \ge 5$ and $\varepsilon > 0$, for all sufficiently large $k$, every graph $G$ with $\chi(G) \ge \exp^{((g-3)/2)}(k^{3+\varepsilon})$ contains a subgraph of chromatic number $\ge k$ and **odd-girth $\ge g$**.
  - **Corollary for $g = 5$ (Triangle-Free Subgraphs, Rödl's $f_4(k) = h_5(k)$):** Improves Rödl's (1977) tower bound of height $\Theta(k^2 \log k)$ down to **single-exponential** $f_4(k) \le e^{k^{3+\varepsilon}}$.
  - **Corollary 1.4 & Theorem 1.5:** Resolves Erdős–Hajnal (1975) for $\mathfrak{m} = \aleph_0$ and extends via a $\chi$-amenable meta-theorem to $\chi_f(G)$, Hall ratio, and Lovász $\vartheta(\overline{G})$.
  - **Key Ramsey Mechanism (Theorem 1.7):** Pullback along a proper $\ell$-coloring from a $K$-color $\mathcal{O}_p$-free edge coloring of $K_\ell$ (where $\mathcal{O}_p = \{C_3, \dots, C_{2p+1}\}$), using the new superexponential lower bound $R_k(\mathcal{O}_p) \ge (\log^{(p-1)} k)^{k/3 - o(k)}$ (extending OpenAI's Aug 1, 2026 triangle Ramsey lower bound `cdn.openai.com/pdf/ten-proofs-oai.pdf`).

### (c) Erdős Problem #19 — Erdős–Faber–Lovász (`$500`)
- **Asymptotic Resolution (Large $n$):** D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, & D. Osthus (*A proof of the Erdős–Faber–Lovász conjecture*, `arXiv:2101.04698v3`, *Annals of Mathematics* 198 (2023), 47–104; `https://arxiv.org/abs/2101.04698`) proved $\chi'(H) \le n$ for every linear hypergraph $H$ on $n \ge n_0$ vertices (plus Kahn's stability prediction), with a **non-explicit, huge** absorption/nibble threshold $n_0$.
- **Small-$n$ Computational Verification:**
  - N. Hindman (1981): proved $n \le 10$.
  - D. Romero & F. Alonso-Pecina (2014): claimed $n \le 12$ via ad-hoc enumeration + tabu-search coloring heuristic.
  - **M. Kirchweger, T. Peitl, & S. Szeider (SAT 2023):** *A SAT Solver's Opinion on the Erdős–Faber–Lovász Conjecture*, LIPIcs Vol. 271, pp. 13:1–13:17, DOI `10.4230/LIPIcs.SAT.2023.13` (using their SAT Modulo Symmetries + co-certificate learning architecture from `arXiv:2306.10427v2`, IJCAI 2023; `https://arxiv.org/abs/2306.10427`). First computational EFL framework emitting **independently verifiable DRAT proofs**, independently verifying small orders ($n \le 10$–$12$ workflow).
  - **2024–2026 arXiv Audit:** No paper on arXiv (2024–Dec 2026) has closed $n = 13$ or lowered Kang et al.'s $n_0$ to meet $n = 12$, nor resolved the **list-coloring EFL conjecture** (Faber, `arXiv:1701.03774`) or **Berge–Füredi conjecture** (Bretto–Faisant–Hennecart, `arXiv:2403.09518v1`, `https://arxiv.org/abs/2403.09518`).

---

## 2. Sharpest Genuinely Open Finite / Structural Targets (Dec 2026)

| Rank | Problem | Exact Open Status (Dec 2026) | Why High-Value / Actionable |
| :--- | :--- | :--- | :--- |
| **1 (EH — Structural / Quantitative)** | **Rödl–Steiner $f_4(k) = h_5(k)$ Growth & Exact Small Value $f_4(4)$** (Steiner `2608.02522v2`, Question 5.1) | Best upper bound: $e^{k^{3+\varepsilon}}$ (Steiner 2026). Best lower bound: **only complete graphs $K_n$** ($\Omega(k^2 \log k)$)! For $k = 4$: **$11 \le f_4(4) \le 59{,}050$** via $S(10) \ge 60{,}948 > 3^{10}$ (or $531{,}442$ from classical Abbott–Hanson alone; see Probe 1 below). | Erdős #108 ($g \ge 5$) and Mohar–Wu odd-girth are both **closed**! Question 5.1 (is $f_4(k)$ polynomial, and can ANY non-complete graph beat $K_{10}$ on $f_4(4) \ge 11$?) is THE surviving open frontier of Erdős–Hajnal high-girth coloring. |
| **2 (EFL — Structural, All $n$)** | **List-Coloring EFL Conjecture** ($\chi'_\ell(H) \le n$ for linear hypergraphs; Faber `1701.03774`) | **Completely open even for large $n$** (Kang et al. 2023 do not establish list coloring). | Genuine open theorem across all $n$, not merely closing an asymptotic constant gap; testable via Combinatorial Nullstellensatz / Alon–Tarsi / SAT on small $n$ (`7..13`). |
| **3 (EFL — Finite Frontier)** | **DRAT/Lean-Certified EFL at $n = 13$** (and finite gap $13 \le n < n_0$) | Formally open for $13 \le n < n_0$; $n = 13 = 3^2 + 3 + 1$ is the **first projective-plane order $\mathrm{PG}(2,3)$** above $n = 7$ Fano. | Sharpest concrete finite order for SMS/SAT/Lean-certified EFL verification (though finite $n = 13$ alone does not bridge $n_0$). |

---

## 3. Diagnostic Probe Results (`probe_efl_and_eh.py`, `< 1s`, `EXIT 0`)

### Probe 1 — Explicit Schur–Steiner Pullback Window for $f_4(3), f_4(4)$ & Non-Complete Host Stress Tests
Applying Steiner's pullback (`arXiv:2608.02522v2`, §2): if $R_K(C_3) \ge (k-1)^K + 2$, then $f_4(k) \le (k-1)^K + 1$. Using exact/published Schur numbers $S(2) = 4$, $S(5) = 160$, $S(6) \ge 536$ (Fredricksen–Sweet 2000) and Abbott–Hanson supermultiplicativity $S(m+n) \ge 2 S(m)S(n) + S(m) + S(n)$:
- **$k = 3$:** $K = 2$ gives $R_2(C_3) = 6 \ge 2^2 + 2$, immediately yielding **$f_4(3) \le 5$**; combined with $K_4$ ($\chi_{\text{tf}}(K_4) = 2$), this certifies **$f_4(3) = 5$** in 5 lines.
- **$k = 4$:** Classical Abbott–Hanson ($S(12) \ge 2 \cdot 536^2 + 2 \cdot 536 = 575{,}664$) yields $K = 12$, $f_4(4) \le 3^{12} + 1 = 531{,}442$. Upgrading to modern Schur template bounds — specifically Ageron et al.'s template recurrence $S(k+5) \ge 380 S(k) + 148$ applied to Heule's exact $S(5) = 160$ gives **$S(10) \ge 60{,}948 > 3^{10} = 59{,}049$** (see also Bengone et al., `arXiv:2607.15034`, July 2026) — immediately drops $K$ from $12$ to **$K = 10$** ($R_{10}(C_3) \ge S(10) + 2 \ge 60{,}950 \ge 3^{10} + 2$), sharpening the explicit finite window by $9\times$ to:
  $$11 \;\le\; f_4(4) \;\le\; 3^{10} + 1 \;=\; 59{,}050.$$
- **Attempting to beat $K_{10}$ ($f_4(4) \ge 11$) on 10 structured non-complete host families ($\chi \in [10, 13]$):** Every single non-complete family tested — `C_5[K_4]` ($\chi=10$), `C_5[K_5]` ($\chi=13$), `C_7[K_5]` ($\chi=12$), `Join(C_5^4)` ($\chi=12$), `Mycielski(K_10)` ($\chi=11$), `Complement(C_21)` ($\chi=11$), `Line(K_11)` ($\chi=11$), `Line(K_13)` ($\chi=13$), `Kneser(13,2)` ($\chi=11$), and `Kneser(15,2)` ($\chi=13$) — immediately yielded a **SAT-certified triangle-free 4-chromatic subgraph** in $\le 0.04\text{s}$ (`0` resistance!). On $K_{11}$ (control), random maximal triangle-free greedy misses the unique 20-edge Grötzsch $M_4$, which was separately verified SAT-exact (`11v, 20e`, triangle-free, 3-coloring UNSAT, 4-coloring SAT). This empirically underscores why Steiner's Question 5.1 lower-bound problem (beating $K_n$!) is wide open and non-trivial.

### Probe 2 — EFL (`#19`) Small-$n$ Extremal & List-Coloring Audit ($n = 7..13$)
Exact `Glucose4` SAT chromatic indices $\chi'(H)$ and 30-trial adversarial $n$-list-coloring stress tests across 13 extremal/near-extremal linear hypergraphs:
- **Tight ($\chi' = n$):** `PG(2,2)` ($n = 7$), `PG(2,3)` ($n = 13$), and `Degenerate projective plane` ($n = 13$). All have $\omega(L(H)) = n$ and `0/30` list-coloring failures.
- **Exact Kahn Stability Drop around `PG(2,3)` ($n = 13$):** Replacing $k \in \{1, 2, 3\}$ lines of `PG(2,3)` by their $6k$ graph 2-edges drops $\chi'(H)$ monotonically as $13 \to 12 \to 11 \to 10$ (matching $\omega(L(H))$).
- **Truncated saturated `PG(2,3)` ($n = 10, 11, 12$):** $\chi' = 6, 8, 10$ (strictly below $n$).
- **Both non-isomorphic `STS(13)` ($n = 13, m = 26$ triples, cyclic & Pasch-switched non-cyclic):** Both satisfy $\omega = 6$ and exact $\chi' = 8$ (5 colors below 13), `0/30` list-coloring failures.

---

## 4. Paper URLs Used (`literature-search-arxiv` Skill & Web Audit)
- R. Steiner (2026), *Locally bipartite subgraphs via multicolor Ramsey numbers*: https://arxiv.org/abs/2608.02522 (PDF: https://arxiv.org/pdf/2608.02522v2)
- T. Nguyen & B. Walczak (2026), *On the solution to the Erdős–Hajnal problem on high-girth high-chromatic subgraphs*: https://arxiv.org/abs/2609.40192 (PDF: https://arxiv.org/pdf/2609.40192v2)
- J. Kohlmeyer & L. Kruer (2026), *A counterexample to Erdős problem 108 via arc graphs*: https://jenwin.io/papers/erdos108-arc-graphs.pdf & https://conjectures.io/papers/erdos108.pdf
- D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, & D. Osthus (2021/2023), *A proof of the Erdős–Faber–Lovász conjecture*: https://arxiv.org/abs/2101.04698 (PDF: https://arxiv.org/pdf/2101.04698v3)
- M. Kirchweger, T. Peitl, & S. Szeider (SAT 2023), *A SAT Solver's Opinion on the Erdős–Faber–Lovász Conjecture*: https://doi.org/10.4230/LIPIcs.SAT.2023.13 (and SMS/co-certificate learning foundation: https://arxiv.org/abs/2306.10427)
- A. Bretto, A. Faisant, & F. Hennecart (2024), *About Berge–Füredi's conjecture on the chromatic index of hypergraphs*: https://arxiv.org/abs/2403.09518
- V. Faber (2017), *Linear Hypergraph List Edge Coloring*: https://arxiv.org/abs/1701.03774
- O. Janzer & Z. L. Nagy (2020), *Coloring linear hypergraphs: the Erdős–Faber–Lovász conjecture and the Combinatorial Nullstellensatz*: https://arxiv.org/abs/2007.00685
- N. Bengone et al. (2026), *Shifted S-templates and improved lower bounds for Schur numbers*: https://arxiv.org/abs/2607.15034
