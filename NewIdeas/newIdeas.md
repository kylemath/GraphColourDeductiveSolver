# Multiscale Modular FFT & Out-of-Plane Cone/Saddle Resonance on Triangulated Meshes

**Date:** November 18–19, 2026  
**Status:** Living Research & Side-Conversation Collation Log  
**Graduated to Lean 4 (`inductRefactor` / `novelCore`) & Manuscript (`four_colour_formal_2026.tex`):**
- **Forward strong-induction spine (`0` `MinimalCounterexample`, Sec. 11.2):** Implemented end-to-end across `UnconditionalFourColor.lean` and isolated behind the 1-module boundary `ClassicalPlanarInterface.lean` (`9`-module / `2,819`-LOC novel core vs. `61`-module / `18,035`-LOC classical library with `0` `native_decide`, Sec. 10.4).
- **Scale-10 positive 2-ball discharging (`35` schemas / `66` rules) + 10-line closed-form 3-gram (`d ≥ 15` eliminated, Sec. 9 & 11.3):** Implemented in `DischargingData586.lean` and `SphericalKirchhoffKarp.lean` (`cpVal_le_six`), printed verbatim in Table 5 of `four_colour_formal_2026.tex`.
- **Pure-kernel sixth-turn curvature census (`0 ≤ 6Q_int ≤ 6`, `[6, 249, 223, 81, 59, 14, 1]`):** Machine-checked with `0` reflection axioms via `SkepticalAudit.kernel_rsst633_turn_band_histogram` and added as Proposition 4.2 + Section 8 Discussion in `four_colour_formal_2026.tex`.

---

## 0. Original Seed Intuition

> Thinking about radial tiling of the triangles with inside clockwise additions without any charge or bend into the $z$ dimension means that modulo $360/60$ would give the number of items in each ring ($6$), but since they can join at $5$, or $4$, or $7$, or $8$, or $9$ by bending up or down in the plane of the ring, perhaps we can think about the multiscale modulo—like an FFT phase difference between reference and observed gives the balance at different "heights" out of the plane, which are actual vector angles off of the plane. Still there is some combination-lock or pigeonhole-type situation due to the integer number of triangles contributing to the various distributions of possible angles, which should produce binned resonance-spectra-like peaks in the multiscale modular FFT unique to that atomic arrangement.

---

## 1. Flat Clockwise Tiling as a Base-6 Reference Clock ($z = 0$)

Suppose every `glueK3` step attaches a rigid unit equilateral triangle (edge length $1$, interior corner angles $60^\circ = \pi/3$) clockwise around an inner frontier in the flat plane ($z = 0$, zero out-of-plane bend):

- **Single-vertex closure ($\bmod\, 6$):** Closing a 1-ring around a hub without out-of-plane buckling requires exactly $360^\circ / 60^\circ = 6$ triangles, matching zero discrete Gaussian curvature / Euler charge:
  $$\kappa(v) = 2\pi - d \cdot \frac{\pi}{3} = (6 - d)\frac{\pi}{3} = 0 \qquad (d = 6).$$
- **Multiscale concentric reference ($6k$):** On the flat Eisenstein / triangular lattice $\Lambda = \mathbb{Z}[\omega]$, concentric graph shells $k = 1, 2, 3, \dots$ around a central vertex have exact perimeter
  $$L_k^{\mathrm{ref}} = 6k$$
  vertices and enclose $6k^2$ unit triangles ($6(2k - 1)$ triangles in annulus $k$). A walker stepping clockwise around reference shell $k$ advances in azimuthal phase by $\Delta\varphi_k^{\mathrm{ref}} = \frac{2\pi}{6k}$ per boundary step.

---

## 2. Joining at $d \ne 6$: Monopole Cones ($d < 6$) vs. Corrugated Saddles ($d > 6$)

When an integer number $d \ne 6$ of unit equilateral triangles join around a vertex $v$ in $\mathbb{R}^3$, preserving unit edge lengths forces the ring out of the tangent plane. Writing $\theta_j \in [-\frac{\pi}{2}, \frac{\pi}{2}]$ for the out-of-plane elevation angle of spoke vector $\vec{e}_j$ off the local reference plane ($\sin\theta_j = \vec{e}_j \cdot \hat{z}$), positive and negative topological charges excite orthogonal angular Fourier modes:

### 2.1 Positive Curvature ($d \in \{3, 4, 5\}$) $\to$ Uniform Cone Lift ($m = 0$ DC Mode)
When $d < 6$, the sum of corner angles is $d \cdot 60^\circ < 360^\circ$. Pulling the radial seam shut forces all $d$ spokes **simultaneously up** (or **simultaneously down**) into a right circular cone with constant out-of-plane vector angle $\theta_0$:
$$\cos \theta_0 = \frac{1}{2 \sin(\pi / d)}.$$

| Ring Degree $d$ | Euler Charge $6 - d$ | Angular Defect $\kappa(v)$ | Exact $\cos\theta_0$ | Out-of-Plane Vector Angle $|\theta_0|$ | Polyhedral Archetype |
| :---: | :---: | :---: | :---: | :---: | :--- |
| $6$ | $0$ | $0^\circ$ | $1$ | $0.00^\circ$ | Flat hexagonal sheet |
| $5$ | $+1$ | $+60^\circ$ | $\frac{1}{2\sin(\pi/5)} = \frac{\varphi}{\sqrt{3 - \varphi}}$ | $31.72^\circ$ | Icosahedral / fullerene pentagon cap |
| $4$ | $+2$ | $+120^\circ$ | $1/\sqrt{2}$ | $45.00^\circ$ | Octahedral pyramid |
| $3$ | $+3$ | $+180^\circ$ | $1/\sqrt{3}$ | $54.74^\circ$ | Tetrahedral apex |

### 2.2 Negative Curvature ($d \in \{7, 8, 9, \dots\}$) $\to$ Alternating Saddle Waves ($m \ge 2$ Modes)
When $d > 6$, total corner angle is $d \cdot 60^\circ > 360^\circ$: the perimeter of length $d$ is too long to fit inside a unit circle in the plane. Lifting uniformly into $+z$ ($m = 0$) only *shrinks* the projected radius $\cos\theta_0 < 1$, making the mismatch worse. Consequently:
- A hub of degree $d \ge 7$ **cannot** close via a uniform cone angle;
- Its spokes must bend **alternately up and down** across the plane ($\sum_j \theta_j \approx 0$), exciting azimuthal modes $2 \le m \le \lfloor d/2 \rfloor$:
  - $m = 2$ ($\cos 2\varphi$): classic saddle (two high lobes, two low lobes),
  - $m = 3$ ($\cos 3\varphi$): monkey saddle (three up, three down),
  - higher $m$: short-wavelength ring pleating / ruffling.
- By Parseval's identity on the closed polygonal rim, the angular excess $(d - 6)\frac{\pi}{3}$ is absorbed directly by the squared amplitudes $\sum_{m \ge 2} m^2 |\widehat{\theta}(m)|^2$ of the out-of-plane vector oscillations.

---

## 3. Formalizing the Multiscale Modular FFT

Given a 3D isometric (or unit-bond spring-relaxed) embedding of a triangulated mesh around a reference "atom" (vertex $v_0$), let $R_k = (v_{k,0}, v_{k,1}, \dots, v_{k,L_k - 1})$ denote the clockwise boundary cycle of the radius-$k$ geodesic ball $B_k(v_0)$, with observed perimeter $L_k = |R_k|$.

Two coupled multiscale spectral observables compare the observed ring $R_k$ against the flat $\bmod\, 6k$ reference:

### 3.1 Radial Vernier Phase Drift (Topological Gauss–Bonnet Balance)
In the flat reference tiling, $j$ steps advance phase at rate $\omega_k^{\mathrm{ref}} = \frac{2\pi}{6k}$; on the observed shell $R_k$, $j$ steps advance phase at rate $\omega_k^{\mathrm{obs}} = \frac{2\pi}{L_k}$. Their Vernier beat frequency per step is
$$\Delta\omega_k = 2\pi \left(\frac{1}{L_k} - \frac{1}{6k}\right) = 2\pi \frac{6k - L_k}{6k \, L_k},$$
where by discrete Gauss–Bonnet on the disk $B_k(v_0)$, the perimeter deficit $6k - L_k$ accumulates the enclosed integer curvature charges $6 - \deg(u)$ across shells $1, \dots, k$ (modulo boundary chord/pinch corrections).

### 3.2 Shell-by-Shell Modular Tilt FFT
Let $\theta_k(j) \in [-\frac{\pi}{2}, \frac{\pi}{2}]$ be the out-of-plane elevation angle of spoke/radial step $j$ entering $R_k$ relative to the local best-fit plane of $B_k(v_0)$ (or let $\alpha_k(j)$ be the signed dihedral hinge angle across the $j$-th radial edge). Its modular discrete Fourier transform on $\mathbb{Z} / L_k\mathbb{Z}$ is
$$\widehat{\Theta}_k(m) = \frac{1}{L_k} \sum_{j=0}^{L_k - 1} \theta_k(j)\, e^{-2\pi i m j / L_k}, \qquad m \in \{0, 1, \dots, L_k - 1\}.$$

To compare shells of *different* discrete lengths $L_1, L_2, \dots, L_K$ on a common angular frequency axis (or against the $\bmod\, 6k$ reference), map normalized angular harmonic $\nu = m / L_k \in [0, 1)$ (or project onto the common modular clock $M = \operatorname{lcm}(L_1, \dots, L_K)$):
- **$\nu = 0$ ($m = 0$):** Net conical cupping / doming at scale $k$ (positive vs. negative enclosed curvature balance).
- **$\nu = 1/L_k$ ($m = 1$):** Rigid tangent-plane tilt / dipole asymmetry (e.g., a $5\text{--}7$ Stone–Wales dislocation dipole).
- **$\nu = m / L_k$ ($m \ge 2$):** Quantized saddle and corrugation resonances forced by hubs of degree $7, 8, 9$.

---

## 4. The Integer Combination Lock / Pigeonhole Resonance Mechanism

Why does this produce **discrete, binned resonance peaks** unique to an atomic/topological arrangement rather than a smeared continuum? Four independent quantization locks act simultaneously:

1. **Integer $60^\circ$ Wedge Quantization (`seedK3` / `glueK3`):** Every shell and every vertex star is built from an *integer* count of equilateral triangles. Local intrinsic curvature is quantized in strict integer multiples of $\pi/3$ (and total spherical curvature is locked at $12 \times \frac{\pi}{3} = 4\pi$).
2. **3D Vector Loop Closure & Polyhedral Rigidity:** Around *every* closed ring $R_k$ and *every* vertex link, the 3D unit edge vectors must close exactly:
   $$\sum_{j=0}^{L_k - 1} \vec{e}_{k,j} = \vec{0} \quad \Longrightarrow \quad \sum_{j=0}^{L_k - 1} \sin\theta_{k,j}^{\mathrm{rim}} = 0.$$
   By Cauchy's rigidity theorem (for convex polyhedra) and Gluck's generic rigidity theorem (for closed triangulated spheres), a closed unit-edge triangulation on $S^2$ has **zero continuous flexing degrees of freedom**—its out-of-plane vector angles and dihedral angles are locked into a finite discrete set of rigid conformers!
3. **Incommensurate Ring Moduli (The Chinese Remainder / Vernier Lock):** Adjacent rings and neighboring hubs impose simultaneous modularity constraints across coprime/mismatched periods ($\bmod\, 5, \bmod\, 6, \bmod\, 7, \bmod\, 8, \bmod\, 9$).
   - **Connection to $M = 2{,}520$ in `SphericalKirchhoffKarp.lean`:** Notice that in our Lean 4 discharging proof, scaling Euler charge by $M = 2{,}520 = \operatorname{lcm}(1, 2, \dots, 10)$ made all 281 2-hop sector rules exact integers. $2{,}520$ is literally the **master Vernier period** where the $\bmod\, 5, 6, 7, 8, 9, 10$ spoke clocks align!
   - **Connection to the 120-vertex octahedral crystal $G_{120}$:** In our earlier cutting-plane LP (`Papers/four_colour_programme_2026/`), the hardest obstruction condensed into $G_{120}$ ($\mathrm{Aut}(G_{120}) \cong O_h$: $36$ degree-5 cones, $60$ flat degree-6 hexes, and $24$ degree-7 saddles, $36 - 24 = +12$). Geometrically, $G_{120}$ is a global **combination-lock resonance** in which the $+31.72^\circ$ degree-5 cone lifts and the $m \ge 2$ degree-7 saddle waves phase-lock across the sphere into exact octahedral symmetry.
4. **Dual Chromatic Spin Lock ($\pm 60^\circ$ Holonomy in $\mathbb{Z}[\omega]$):** In any proper 4-colouring, each triangle also carries a binary orientation $\epsilon(f) \in \{+1, -1\}$ ("clockwise" vs. "counter-clockwise" Klein-4 colour cycle, advancing colour phase by $\pm 60^\circ$). Around any vertex of degree $d = f + b$, $(f - b) \cdot 60^\circ \equiv 0^\circ \pmod{360^\circ}$ for even $d$ and $\equiv 180^\circ \pmod{360^\circ}$ for odd $d$—a second quantized modular phase spectrum coupled to the exact same triangulation.

---

## 5. Potential Directions & Prototype Experiments

1. **Atomic & Nanostructure Fingerprinting (Beyond Steinhardt $Q_\ell$):**
   - Standard condensed-matter bond-orientational order parameters (Steinhardt $Q_\ell$, $\ell = 4, 6, \dots$) collapse only the $k = 1$ nearest-neighbor shell into rotationally invariant spherical harmonic norms, losing radial phase coherence across shells.
   - A **Multiscale Modular Tilt Spectrum** $\bigl\{|\widehat{\Theta}_k(m)|\bigr\}_{k=1..K}$ (and cross-shell phase coherence $\widehat{\Theta}_k(m)\overline{\widehat{\Theta}_{k+1}(m')}$ on the $\operatorname{lcm}(L_k, L_{k+1})$ grid) provides a diffraction-like topological-geometric fingerprint for:
     - Carbon fullerenes ($\mathrm{C}_{60}, \mathrm{C}_{70}, \mathrm{C}_{240}$ Mackay icosahedra) and negatively curved Schwarzites ($d = 7, 8$ rings),
     - Graphene $5\text{--}7$ Stone–Wales defects and grain boundaries,
     - Frank–Kasper metallic glass clusters ($Z12, Z14, Z15, Z16$ coordination polyhedra),
     - Viral capsids (Caspar–Klug $(h, k)$ triangulation numbers).
2. **Spectral Atlas of the 586 Reducible Configurations & $G_{120}$:**
   - Relax each of the 586 configurations (and closed cages like the icosahedron, fullerene duals, and $G_{120}$) under a unit-edge Regge / spring-bending energy in $\mathbb{R}^3$.
   - Compute $\widehat{\Theta}_k(m)$ for $k = 1, 2, 3$ around each hub and check whether D-reducible, CF-reducible, CM-reducible, and non-reducible patches (like $12$-vertex patches of $G_{120}$) separate cleanly in the $(m=0 \text{ cone},\, m \ge 2 \text{ saddle})$ resonance plane.
3. **Interactive Visualization Candidate (`docs/physics/` or `KempePaper` Spin-Out):**
   - Build a WebGL / Canvas widget where clicking `glueK3` radially adds equilateral triangles: at $6$ it lies flat; clicking to $5$ pops the ring into a $+31.72^\circ$ cone with a pure $m=0$ FFT spike; clicking to $7, 8, 9$ buckles the ring into live $m=2, 3$ saddle waves while plotting the multiscale modular FFT peaks in real time.

---

## 6. Exact Numerical Series Tree: Unfolding `1 K3` $\to$ `74` Primes $\to$ `586` Configurations (+ `281` Fractional Rules)

Checking the live Lean data (`K3SynthExec.lean`, `FastTangleData586.lean`, `FastTangleRegistry586.lean`, and `DischargingData586.lean`) confirms that the entire registry obeys **exact degree-and-fraction arithmetic** in sixths of a $360^\circ$ circle ($\frac{1}{6}\text{ turn} = 60^\circ = 1\text{ equilateral corner}$).

### 6.1 The Two Exact Radial Unfolding Laws (Verified with `0` Exceptions Across All `586` Configurations)
Every configuration $W$ with $m$ interior hubs of degrees $(d_1, \dots, d_m)$ and $f_{\mathrm{int}}$ interior hub-only triangles has:
1. **Quantized Interior Turn-Fraction:**
   $$Q_{\mathrm{int}} = \sum_{i=1}^m \frac{6 - d_i}{6} \in \left\{0,\; \frac{1}{6},\; \frac{2}{6},\; \frac{3}{6},\; \frac{4}{6},\; \frac{5}{6},\; \frac{6}{6}\right\}.$$
   Every $d = 5$ cone adds $+\frac{1}{6}$ turn, every flat $d = 6$ hex adds $0$, and every $d = 7, 8, 9$ saddle subtracts $-\frac{1}{6}, -\frac{2}{6}, -\frac{3}{6}$. Across all 586 configurations, $Q_{\mathrm{int}}$ **never goes negative** and **never exceeds $\frac{6}{6} = 1$** (one full $360^\circ$ hemisphere turn).
2. **Exact Ring-Perimeter ($r$) and `K3` Triangle-Count ($F$) Series:**
   $$r = 4 + 2m - 6 Q_{\mathrm{int}} - f_{\mathrm{int}}, \qquad F = 2m + r - 2 = 2 + 4m - 6 Q_{\mathrm{int}} - f_{\mathrm{int}}.$$
   Equivalently, outer boundary corner turns $\frac{3 - t_j}{6}$ and interior hub turns $\frac{6 - d_i}{6}$ satisfy the exact unit-turn conservation law:
   $$\sum_{j=0}^{r-1} \frac{3 - t_j}{6} + \sum_{i=1}^m \frac{6 - d_i}{6} = \frac{6}{6} = 1.$$

### 6.2 Four-Tier Numerical Unfolding Tree from `seedK3`

```text
LEVEL 0: THE SINGLE TRIANGLE SEED (1)
└── seedK3 (F = 1 triangle, m = 0 interior hubs, r = 3 ring)
    └── Corner turn fractions: 2/6 + 2/6 + 2/6 = 6/6 = 1

LEVEL 1: 74 PRIME 4-STRAND TANGLES (6 Left Caps + 39 Bimodules + 29 Right Caps; F = 2..26 K3s)
├── 0 closed hubs (5 primes): pure triangle fans (F = 2..4, e.g. M_02 diamond strip)
├── 1 closed hub (11 primes):
│   ├── (5,)   -> +1/6 turn cone   (9 primes, e.g. L_01, L_02, L_04)
│   └── (8,)   -> -2/6 turn saddle (2 primes)
├── 2 closed hubs (10 primes): (5,5) [+2/6: 3], (5,6)/(6,5) [+1/6: 3], (9,5) [-2/6: 4]
├── 3 closed hubs (10 primes): (5,5,5) [+3/6: 2], (5,5,6) [+2/6: 2], (9,5,5) [-1/6: 1], (10,5,5/6) [-2/6..-3/6: 5]
└── 4..8 closed hubs (38 primes): multi-wheel caps & bowtie bimodules (e.g. L_05 = four 5-wheels)

LEVEL 2: ALL 586 REDUCIBLE CONFIGURATIONS (227 D + 309 CF + 50 CM; m = 4..12, r = 6..14, F = 12..35 K3s)
Stratified by exact enclosed turn-fraction Q_int = sum((6 - d_i)/6):
├── Q_int = 6/6 (= 1)   [  1 config ] : F = 20, r = 8     | cf_2   [5,5,5,5,5,5,6] (exact 1-turn hemisphere cap!)
├── Q_int = 5/6         [ 13 configs] : F = 21..29, r=8..11
├── Q_int = 4/6 (= 2/3) [ 55 configs] : F = 12..32, r=6..12 | seeded at F=12, r=6: cf_0  Birkhoff [5,5,5,5]
├── Q_int = 3/6 (= 1/2) [ 69 configs] : F = 13..33, r=7..13 | seeded at F=13, r=7: cf_1  RSST 2.122 [5,5,5,6]
├── Q_int = 2/6 (= 1/3) [208 configs] : F = 14..35, r=8..14 | seeded at F=14, r=8: cf_3  RSST 2.126 [5,5,6,6]
├── Q_int = 1/6         [234 configs] : F = 21..34, r=10..14| seeded at F=21, r=11: cf_46 [5,5,6,6,6,7], cf_115 [5,5,5,6,7,7], cf_333 [5,5,5,6,6,8]
└── Q_int = 0/6 (= 0)   [  6 configs] : F = 27..28, r=13..14| exact cone=saddle zero-net-curvature balance!
                                         ([5,5,6,6,6,6,7,7], [5,5,5,6,6,7,7,7], [5,5,6,6,6,6,6,8],
                                          [5,5,5,5,6,6,8,8], [5,5,5,5,6,6,7,9])
```

### 6.3 Bonus Surprise: All `281` Kirchhoff Discharging Rules Live on Just **5 Exact Fractions**!
Decoding `rules281Hex` (`scaleM586 = 2,520`) in `DischargingData586.lean` reveals that every single rule weight $w / 2{,}520$ divides cleanly by $126$, landing on **only five simple fractions** (multiples of $\frac{1}{20}$ Euler units, or $\frac{1}{120} = 3^\circ$ of a full $360^\circ$ turn):

| Exact Euler Fraction | Exact Turn Fraction ($\div 6$) | Raw Integer ($\times 2{,}520$) | Rule Count (out of `281`) | Geometric Meaning |
| :---: | :---: | :---: | :---: | :--- |
| $+\frac{1}{5} = +\frac{4}{20}$ | $+\frac{1}{30}$ ($+12^\circ$) | $+504$ | **`1`** | Universal $d=5$ spoke baseline ($5 \times \frac{1}{5} = +1$) |
| $+\frac{1}{10} = +\frac{2}{20}$ | $+\frac{1}{60}$ ($+6^\circ$) | $+252$ | **`236`** | Primary 2-hop cone-to-saddle transfer quantum |
| $+\frac{1}{20}$ | $+\frac{1}{120}$ ($+3^\circ$) | $+126$ | **`18`** | Half-quantum fine sector adjustment |
| $-\frac{1}{20}$ | $-\frac{1}{120}$ ($-3^\circ$) | $-126$ | **`6`** | Half-quantum deduction |
| $-\frac{1}{10} = -\frac{2}{20}$ | $-\frac{1}{60}$ ($-6^\circ$) | $-252$ | **`20`** | Full-quantum pinch/collar deduction |

And the zero-axiom 5-gram Karp ceiling (`1,512 / 2,520`) is simply:
$$\frac{1{,}512}{2{,}520} = \frac{12}{20} = \frac{3}{5} \text{ Euler units per spoke} \quad \Longrightarrow \quad c_1(v) \le (6 - d) + \frac{3}{5}d = 6 - \frac{2}{5}d < 0 \quad (\forall d \ge 16).$$

### 6.4 Pascal-Style Hexagonal Unfolding Pyramid & Sparse Grids

![Hexagonal Unfolding Pyramid](k3_unfolding_pyramid.png)

*(Vector version: `NewIdeas/k3_unfolding_pyramid.pdf`.)*

**Grid A — Ring Length $r$ vs. Net Interior Turn-Fraction $Q_{\mathrm{int}} = \sum_{i=1}^m \frac{6 - d_i}{6}$:**

```text
         Q_int:   6/6   5/6   4/6   3/6   2/6   1/6   0/6  | Row Sum
 r =  3 (K_3) :                  [  1  ]                   |     1
 r =  6       :     .     .     1     .     .     .     .  |     1
 r =  7       :     .     .     .     1     .     .     .  |     1
 r =  8       :     1     .     .     3     1     .     .  |     5
 r =  9       :     .     2     .     3     3     .     .  |     8
 r = 10       :     .     5     6     4    16     .     .  |    31
 r = 11       :     .     4    14     9    46     6     .  |    79
 r = 12       :     .     2    28    18    84    38     .  |   170
 r = 13       :     .     .     6    20    47   103     1  |   177
 r = 14       :     .     .     .    11    11    87     5  |   114
 ──────────────────────────────────────────────────────────┼──────
 Col Sum      :     1    13    55    69   208   234     6  |   586
```

**Grid B — Sparse Unfolding Pyramid: Ring Length $r$ vs. Interior Hub Count $m$ (each cell has exact $K_3$ count $F = 2m + r - 2$):**

```text
            m :    4     5     6     7     8     9    10    11    12  | Row Sum
 r =  3 (K_3) : [  1  ]                                               |     1
 r =  6       :    1     .     .     .     .     .     .     .     .  |     1
 r =  7       :    1     .     .     .     .     .     .     .     .  |     1
 r =  8       :    1     2     1     1     .     .     .     .     .  |     5
 r =  9       :    .     2     3     3     .     .     .     .     .  |     8
 r = 10       :    .     .    12    12     5     2     .     .     .  |    31
 r = 11       :    .     .     3    44    20    10     2     .     .  |    79
 r = 12       :    .     .     .    22    93    37    14     4     .  |   170
 r = 13       :    .     .     .     .    89    75    10     2     1  |   177
 r = 14       :    .     .     .     .     5    74    27     8     .  |   114
 ─────────────────────────────────────────────────────────────────────┼──────
 Col Sum      :    3     4    19    82   212   198    53    14     1  |   586
```

---

## 7. Full `1 → 9 → 25 → 91 → 586` Unfolding Numerical Pyramid (Raw & GCD-Simplified)

Extracted directly from the 5-tier phylogenetic hierarchy in `docs/navigator/tangles_data.js` (`1` Seed $K_3$ $\to$ `9` Irreducible Wheel Cores $\to$ `25` Closed Skeletons $\to$ `91` Prime Atoms $\to$ `586` Configurations, partitioned disjointly by each configuration's deepest buried-hub core):

![1-9-25-91-586 Numerical & GCD-Simplified Pyramid](pyramid_1_9_25_91_586.png)

*(Vector version: `NewIdeas/pyramid_1_9_25_91_586.pdf`.)*

### 7.1 Raw Unfolding Pyramid (`1 → 9 → 25 → 91 → 586`)

```text
                                            [ 1 ]                                          Σ =   1
                                              │                                              (× 9)
             ┌──────┬──────┬──────┬──────┬────┴─┬──────┬──────┬──────┬──────┐
            K_3    W_5    W_6    W_7   W_5,5  W_6,5  W_7,5 W_5⋈W_5 W_7,6                   Σ =   9
             │      │      │      │      │      │      │      │      │                       (× 25/9)
            10      5      2      2      2      1      1      1      1                     Σ =  25
             │      │      │      │      │      │      │      │      │                       (× 91/25)
            42     20     12      3      6      3      1      3      1                     Σ =  91
             │      │      │      │      │      │      │      │      │                       (× 586/91)
           456     88     24      3      7      3      1      3      1                     Σ = 586
```

### 7.2 GCD-Simplified Pyramid (Common Factors Removed per Branch & Exact Reduced Step Fractions)

Factoring out $\gcd(\text{skels}, \text{atoms}, \text{cfgs})$ from each of the 9 branches strips the mirror/even symmetry factor $\times 2$ out of the two dominant chiral/even-parity channels (`K_3` and `W_6`), collapsing the totals from `25 → 91 → 586` down to **`19 → 64 → 346`**:

| Core | Common Factor (`gcd`) | Reduced Triple (`s/g : a/g : c/g`) | Exact `atoms / skels` | Exact `cfgs / atoms` | Structural Behavior |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **`K_3`** (`C_01`, 0 buried) | **`× 2`** | **`5 : 21 : 228`** | `21/5` | `76/7` | Main tree-like tangle engine (`2 × 228 = 456`) |
| **`W_5`** (`C_02`, 1 deg-5) | `× 1` | **`5 : 20 : 88`** | **`4`** (exact) | `22/5` | Exact 4-fold atom branching per skeleton |
| **`W_6`** (`C_03`, 1 deg-6) | **`× 2`** | **`1 : 6 : 12`** | **`6`** (exact) | **`2`** (exact) | Pure integer chain `1 → 6 → 12` (`×2` mirror) |
| **`W_7`** (`C_04`, 1 deg-7) | `× 1` | **`2 : 3 : 3`** | `3/2` | **`1`** (exact) | Terminal prime saddle atoms |
| **`W_{5,5}`** (`C_05`) | `× 1` | **`2 : 6 : 7`** | **`3`** (exact) | `7/6` | 3-fold atom fan; nearly terminal |
| **`W_{6,5}`** (`C_06`) | `× 1` | **`1 : 3 : 3`** | **`3`** (exact) | **`1`** (exact) | Pure integer `1 → 3 → 3` |
| **`W_{7,5}`** (`C_07`) | `× 1` | **`1 : 1 : 1`** | **`1`** (exact) | **`1`** (exact) | Rigid singleton |
| **`W_5 ⋈ W_5`** (`C_08`) | `× 1` | **`1 : 3 : 3`** | **`3`** (exact) | **`1`** (exact) | Bowtie twin of `W_{6,5}` (`1 → 3 → 3`) |
| **`W_{7,6}`** (`C_09`) | `× 1` | **`1 : 1 : 1`** | **`1`** (exact) | **`1`** (exact) | Rigid singleton |
| **Reduced Sum** | — | **`19 : 64 : 346`** | — | — | Exact irreducible core counts |

---

## 8. Complete Geometric & Counting Unfolding of Core $W_5$ (`1 → 5 → 20 → 88`)

Here is the complete, concrete geometric unfolding of the **`W_5` branch (`C_02`: `1 Core → 5 Skeletons → 20 Prime Atoms → 88 Configurations`)**, showing the exact triangle-gluing operations, degree sequences, pole-stitching arithmetic, and every single configuration generated at the bottom.

![Complete Geometric Unfolding of W_5 (1 -> 5 -> 20 -> 88)](w5_full_unfolding_1_5_20_88.png)

*(Vector version: `NewIdeas/w5_full_unfolding_1_5_20_88.pdf`.)*

---

### 8.1 Step 1 (`1 Core → 5 Skeletons`): Sprouting $k = 0, 1, 2, 3, 4$ Ear Triangles onto the 5-Wheel Rim

Start with the **`W_5` core (`C_02`)**: a single buried central hub of degree `5` surrounded by a 5-cycle rim ($m_{\mathrm{core}} = 6$ interior vertices, $E_{\mathrm{core}} = 10$ edges, $F_{\mathrm{core}} = 5$ triangles; internal skeleton degrees `[5; 3, 3, 3, 3, 3]`).

The **5 skeletons** of $W_5$ are simply **$k = 0, 1, 2, 3, 4$ ear triangles** (`ear_snips = k`, shown in cyan in the figure) sprouted onto the rim of $W_5$. Each new ear triangle adds $+1$ interior vertex ($m_{\mathrm{skel}} = 6 + k$) and increments the top rim apex's final closed degree step-by-step from **$6 \to 7 \to 7 \to 8 \to 9$**:

| Skeleton | Ear Sprouts $k$ | Interior Hubs $m_{\mathrm{skel}} = 6 + k$ | Skeleton $K_3$ Triangles $F_{\mathrm{skel}}$ | Internal Skeleton Degrees | Peak Closed Hub Degree (with outer fan) | Prime Atoms ($\Sigma = 20$) | Configurations ($\Sigma = 88$) |
| :--- | :---: | :---: | :---: | :--- | :---: | :---: | :---: |
| **`S_06`** | **`0`** | `6` | `5` | `[5; 3, 3, 3, 3, 3]` (bare 5-wheel) | **`6`** | **`11`** | **`67`** |
| **`S_10`** | **`1`** | `7` | `6` | `[5; 4, 4, 3, 3, 3, 2]` (+1 ear on 1 rim edge) | **`7`** (on pole) | **`1`** | **`1`** |
| **`S_14`** | **`2`** | `8` | `6` | `[5, 5; 3, 3, 3, 3, 2, 2]` (+2 ears $\to$ rim 5-hub!) | **`7`** (closed) | **`4`** | **`15`** |
| **`S_17`** | **`3`** | `9` | `7` | `[6, 5; 4, 3, 3, 3, 2, 2, 2]` (+3 ears $\to$ rim 6-hub!) | **`8`** (closed) | **`3`** | **`4`** |
| **`S_20`** | **`4`** | `10` | `8` | `[7, 5; 4, 3, 3, 3, 3, 2, 2, 2]` (+4 ears $\to$ rim 7-hub!) | **`9`** (closed) | **`1`** | **`1`** |

---

### 8.2 Step 2 (`5 Skeletons → 20 Prime Atoms`): Outer Fan Triangles $F_{\mathrm{fan}}$ & Cut-Pole Placement

To turn one of the 5 skeletons ($m_{\mathrm{skel}}$ interior hubs, $F_{\mathrm{skel}}$ triangles) into a **Prime Atom**, we wrap an outer rim of $b$ boundary vertices (`rim = 5..10`) around the skeleton using $F_{\mathrm{fan}}$ outer fan triangles ($F_{\mathrm{atom}} = F_{\mathrm{skel}} + F_{\mathrm{fan}}$, shown in light blue) and choose how many of the $m_{\mathrm{skel}}$ hubs remain open on the cut boundary as **stitching poles** (shown as red vertices):
- **0 poles (`P_wheel`, 0 cuts):** All $m_{\mathrm{skel}} = 6$ hubs are completely enclosed inside a single outer ring (`P_00`, `P_01`). Each closed rim vertex receives either `2` fan triangles (total degree $3 + 2 = \mathbf{5}$) or `3` fan triangles (total degree $3 + 3 = \mathbf{6}$).
- **2 poles (`L` or `R` caps, 1 planar cut):** $m_{\mathrm{skel}} - 2$ hubs are completely closed inside the cap, while `2` hubs sit on the cut portal with partial degree `3`, `4`, or `6` waiting to be glued to a complimentary cap or bimodule.
- **3 poles (`M` hinged bimodules, 2 cuts meeting at a shared top hinge):** `3` hubs are closed (`[5, 5, 5]` in `M_09` or `[5, 5, 6]` in `M_06`), `1` hub is a shared top hinge pole of partial degree `6`, and `2` hubs are left/right bottom poles of partial degree `[4, 4]`.
- **4 poles (`M` 4-pole bimodules, 2 disjoint cuts):** $m_{\mathrm{skel}} - 4$ hubs are closed in the middle, leaving `2` left poles and `2` right poles open for stitching.

| Skeleton | Atom | Kind | Poles | Closed Hub Degrees | Open Pole Partial Degrees | Rim Vertices $b$ | Atom Triangles $F_{\mathrm{atom}} = F_{\mathrm{skel}} + F_{\mathrm{fan}}$ | Canonical Table Size | Configs ($\Sigma = 88$) |
| :--- | :--- | :---: | :---: | :--- | :--- | :---: | :---: | :---: | :---: |
| **`S_06`** ($k=0$) | **`P_00`** | `P` | `0` | `[5; 5, 5, 6, 6, 6]` | `—` (closed ring $r=8$) | `8` | `18 = 5 + 13` | — | **`1`** |
| **`S_06`** ($k=0$) | **`P_01`** | `P` | `0` | `[5; 5, 6, 6, 6, 6]` | `—` (closed ring $r=9$) | `9` | `19 = 5 + 14` | — | **`1`** |
| **`S_06`** ($k=0$) | **`L_05`** | `L` | `2` | `[5; 5, 6, 6]` | `[6, 6]` | `10` | `18 = 5 + 13` | `1,082` | **`1`** |
| **`S_06`** ($k=0$) | **`R_01`** | `R` | `2` | `[5; 5, 5, 6]` | `[4, 4]` | `5` | `13 = 5 + 8` | `14` | **`21`** |
| **`S_06`** ($k=0$) | **`R_02`** | `R` | `2` | `[5; 5, 6, 6]` *(adj)* | `[4, 4]` | `6` | `14 = 5 + 9` | `33` | **`15`** |
| **`S_06`** ($k=0$) | **`R_11`** | `R` | `2` | `[5; 5, 6, 6]` *(opp)* | `[4, 4]` | `6` | `14 = 5 + 9` | `36` | **`3`** |
| **`S_06`** ($k=0$) | **`M_09`** | `M` | `3` | `[5; 5, 5]` | `[4, 4, 6]` *(hinged)* | `6` | `12 = 5 + 7` | `53` | **`7`** |
| **`S_06`** ($k=0$) | **`M_06`** | `M` | `3` | `[5; 5, 6]` | `[4, 4, 6]` *(hinged)* | `7` | `13 = 5 + 8` | `134` | **`10`** |
| **`S_06`** ($k=0$) | **`M_20`** | `M` | `4` | `[5; 5]` | `[4, 4, 4, 6]` | `5` | `11 = 5 + 6` | `19` | **`2`** |
| **`S_06`** ($k=0$) | **`M_14`** | `M` | `4` | `[5; 5]` | `[4, 4, 6, 6]` | `7` | `13 = 5 + 8` | `137` | **`4`** |
| **`S_06`** ($k=0$) | **`M_23`** | `M` | `4` | `[5; 6]` | `[4, 4, 6, 6]` | `8` | `14 = 5 + 9` | `338` | **`2`** |
| **`S_10`** ($k=1$) | **`M_28`** | `M` | `4` | `[5; 5, 5]` | `[4, 4, 5, 7]` | `7` | `15 = 6 + 9` | `134` | **`1`** |
| **`S_14`** ($k=2$) | **`M_16`** | `M` | `4` | `[5; 5, 6, 7]` | `[3, 3, 4, 6]` | `7` | `17 = 6 + 11` | `126` | **`3`** |
| **`S_14`** ($k=2$) | **`M_32`** | `M` | `4` | `[5; 5, 5, 7]` | `[3, 3, 5, 6]` | `7` | `17 = 6 + 11` | `119` | **`1`** |
| **`S_14`** ($k=2$) | **`R_03`** | `R` | `2` | `[5; 5, 5, 6, 6, 7]` *(A)* | `[3, 3]` | `7` | `19 = 6 + 13` | `66` | **`7`** |
| **`S_14`** ($k=2$) | **`R_09`** | `R` | `2` | `[5; 5, 5, 6, 6, 7]` *(B)* | `[3, 3]` | `7` | `19 = 6 + 13` | `73` | **`4`** |
| **`S_17`** ($k=3$) | **`R_14`** | `R` | `2` | `[5; 5, 5, 5, 6, 6, 8]` | `[3, 3]` | `8` | `22 = 7 + 15` | `179` | **`2`** |
| **`S_17`** ($k=3$) | **`R_22`** | `R` | `2` | `[5; 5, 5, 5, 6, 7, 8]` *(A)* | `[3, 3]` | `9` | `23 = 7 + 16` | `386` | **`1`** |
| **`S_17`** ($k=3$) | **`R_23`** | `R` | `2` | `[5; 5, 5, 5, 6, 7, 8]` *(B)* | `[3, 3]` | `9` | `23 = 7 + 16` | `402` | **`1`** |
| **`S_20`** ($k=4$) | **`R_26`** | `R` | `2` | `[5; 5, 5, 5, 5, 6, 6, 9]` | `[3, 3]` | `9` | `25 = 8 + 17` | `451` | **`1`** |

---

### 8.3 Step 3 (`20 Prime Atoms → All 88 Configurations`): Pole-Degree Addition & Gluing Words

When a $W_5$ atom is stitched to elementary $K_3$-core caps (`L_00`, `L_01`, `L_02`, `L_03`, `R_00`) and single-fan bimodules (`M_02`, `M_01`, `M_00`) along a 2-pole cut $(u, v)$:
1. **Triangle counts add cleanly:** $F_{\mathrm{total}} = \sum_{\text{atoms}} F_{\mathrm{atom}}$;
2. **Interior hub counts add modulo shared poles:** each 2-pole seam identifies $2$ poles, so $m_{\mathrm{total}} = \sum (m_{\mathrm{atom}} - 2) + 2$;
3. **Shared pole degrees add by corner summation:** when pole $u$ has partial degree $d_L$ on the left and $d_R$ on the right (sharing the two cut-edge incidences), its final closed hub degree is
   $$d_{\mathrm{closed}}(u) = d_L + d_R - 2 \quad (\text{plus } +1, +2, +3 \text{ for each } M_{02}, M_{01}, M_{00} \text{ fan pivoted on } u).$$

Below is the **complete enumeration of all 88 configurations** unfolding from the 20 atoms of $W_5$:

#### A. From `S_06` ($k = 0$ ears: `11` atoms $\to$ `67` configurations)
- **`P_00` (`1` config — closed 0-cut prime wheel, $F = 18$):**
  1. `cf_7` (`0.79077722`): `P_00` | $m=6, r=8, F=18, Q=3/6$ | degs `[5, 5, 5, 6, 6, 6]`
- **`P_01` (`1` config — closed 0-cut prime wheel, $F = 19$):**
  2. `cf_11` (`0.79077962`): `P_01` | $m=6, r=9, F=19, Q=2/6$ | degs `[5, 5, 6, 6, 6, 6]`
- **`L_05` (`1` config — double $W_5$ left+right cap join, $F = 18 + 13 = 31$):**
  3. `cf_564` (`11082.364`): `L_05 · R_01` | $m=10, r=13, F=31, Q=1/6$ | degs `[5, 5, 5, 5, 5, 6, 6, 6, 8, 8]` *(poles `[6,6] + [4,4] - 2 = [8,8]`!)*
- **`M_06` (`10` configs — hinged `[5,5,6]` bimodule, $F_{\mathrm{atom}} = 13$):**
  4. `cf_426` (`7384.136`): `L_01 · M_06 · R_00` | $m=8, r=11, F=25, Q=2/6$ | `[5, 5, 5, 5, 5, 6, 7, 8]`
  5. `cf_257` (`140.8164`): `L_00 · M_06 · R_00` (orient 1) | $m=8, r=12, F=26, Q=1/6$ | `[5, 5, 5, 5, 6, 7, 7, 7]`
  6. `cf_464` (`7684.136`): `L_00 · M_06 · R_00` (orient 0) | $m=8, r=12, F=26, Q=1/6$ | `[5, 5, 5, 5, 6, 6, 7, 8]`
  7. `cf_559` (`7365.363`): `L_01 · M_06 · M_01 · R_00` (orient 1) | $m=9, r=12, F=28, Q=2/6$ | `[5, 5, 5, 5, 5, 5, 6, 8, 8]`
  8. `cf_610` (`440823.122`): `L_01 · M_06 · M_01 · R_00` (orient 0) | $m=9, r=12, F=28, Q=2/6$ | `[5, 5, 5, 5, 5, 5, 6, 7, 9]`
  9. `cf_284` (`126.7474`): `L_00 · M_01 · M_06 · R_00` | $m=9, r=13, F=29, Q=1/6$ | `[5, 5, 5, 5, 6, 6, 7, 7, 7]`
  10. `cf_537` (`7354.124`): `L_00 · M_01 · M_06 · R_00` | $m=9, r=13, F=29, Q=1/6$ | `[5, 5, 5, 5, 5, 6, 7, 7, 8]`
  11. `cf_538` (`7354.363`): `L_00 · M_06 · M_01 · R_00` | $m=9, r=13, F=29, Q=1/6$ | `[5, 5, 5, 5, 5, 6, 7, 7, 8]`
  12. `cf_615` (`440823.126`): `L_00 · M_06 · M_01 · R_00` | $m=9, r=13, F=29, Q=1/6$ | `[5, 5, 5, 5, 5, 6, 6, 7, 9]`
  13. `cf_548` (`229.22803`): `L_00 · M_01 · M_06 · M_01 · R_00` | $m=10, r=14, F=32, Q=1/6$ | `[5, 5, 5, 5, 5, 6, 6, 7, 7, 8]`
- **`M_09` (`7` configs — hinged `[5,5,5]` bimodule, $F_{\mathrm{atom}} = 12$):**
  14. `cf_560` (`7372.123`): `L_00 · M_09 · M_01 · R_00` | $m=9, r=12, F=28, Q=2/6$ | `[5, 5, 5, 5, 5, 5, 6, 8, 8]`
  15. `cf_609` (`440403.126`): `L_00 · M_09 · M_01 · R_00` | $m=9, r=12, F=28, Q=2/6$ | `[5, 5, 5, 5, 5, 5, 6, 7, 9]`
  16. `cf_539` (`7580.8163`): `L_00 · M_00 · M_09 · R_00` | $m=9, r=13, F=29, Q=1/6$ | `[5, 5, 5, 5, 5, 6, 7, 7, 8]`
  17. `cf_322` (`140.1368963`): `L_01 · M_09 · M_00 · M_00 · R_00` | $m=10, r=14, F=32, Q=1/6$ | `[5, 5, 5, 5, 5, 6, 7, 7, 7, 7]`
  18. `cf_549` (`8403.1031`): `L_03 · M_02 · M_00 · M_09 · R_00` | $m=10, r=14, F=32, Q=1/6$ | `[5, 5, 5, 5, 5, 6, 6, 7, 7, 8]`
  19. `cf_551` (`11057.380`): `L_02 · M_09 · M_00 · M_00 · R_00` | $m=10, r=14, F=32, Q=1/6$ | `[5, 5, 5, 5, 5, 6, 6, 7, 7, 8]`
  20. `cf_554` (`8403.8416`): `L_00 · M_01 · M_00 · M_09 · R_00` | $m=10, r=14, F=32, Q=1/6$ | `[5, 5, 5, 5, 5, 5, 7, 7, 7, 8]`
- **`M_14` (`4` configs — 4-pole `[5,5]` + poles `[4,4,6,6]`, $F_{\mathrm{atom}} = 13$):**
  21. `cf_249` (`0.211738082`): `L_00 · M_14 · R_00` | $m=8, r=12, F=26, Q=1/6$ | `[5, 5, 5, 5, 6, 7, 7, 7]`
  22. `cf_522` (`0.262818122`): `L_01 · M_14 · M_01 · R_00` | $m=9, r=12, F=28, Q=2/6$ | `[5, 5, 5, 5, 5, 5, 7, 7, 8]`
  23. `cf_536` (`7340.1024`): `L_00 · M_14 · M_01 · R_00` | $m=9, r=13, F=29, Q=1/6$ | `[5, 5, 5, 5, 5, 6, 7, 7, 8]`
  24. `cf_565` (`0.586818122`): `L_00 · M_02 · M_14 · M_01 · R_00` | $m=10, r=13, F=31, Q=2/6$ | `[5, 5, 5, 5, 5, 5, 5, 7, 8, 8]`
- **`M_20` (`2` configs — 4-pole `[5,5]` + poles `[4,4,4,6]`, $F_{\mathrm{atom}} = 11$):**
  25. `cf_241` (`0.262728122`): `L_03 · M_20 · R_00` | $m=8, r=11, F=25, Q=2/6$ | `[5, 5, 5, 5, 5, 7, 7, 7]`
  26. `cf_311` (`1743.1031`): `L_00 · M_20 · M_00 · M_00 · R_00` | $m=10, r=14, F=32, Q=1/6$ | `[5, 5, 5, 5, 6, 6, 6, 7, 7, 7]`
- **`M_23` (`2` configs — 4-pole `[5,6]` + poles `[4,4,6,6]`, $F_{\mathrm{atom}} = 14$):**
  27. `cf_250` (`0.262728362`): `L_01 · M_23 · R_00` | $m=8, r=12, F=26, Q=1/6$ | `[5, 5, 5, 5, 6, 7, 7, 7]`
  28. `cf_529` (`0.262818362`): `L_01 · M_23 · M_01 · R_00` | $m=9, r=13, F=29, Q=1/6$ | `[5, 5, 5, 5, 5, 6, 7, 7, 8]`
- **`R_01` (`21` configs — right cap `[5,5,5,6]` + poles `[4,4]`, $F_{\mathrm{atom}} = 13$):**
  29. `cf_116` (`0.211701722`): `L_03 · R_01` | $m=7, r=10, F=22, Q=2/6$ | `[5, 5, 5, 5, 6, 7, 7]`
  30–31. `cf_423, cf_424` (`7340.363, 7347.123`): `L_00 · M_00 · R_01` | $m=8, r=11, F=25, Q=2/6$ | `[5, 5, 5, 5, 5, 6, 7, 8]`
  32–33. `cf_461, cf_462` (`7580.363, 7587.123`): `L_03 · M_00 · R_01` | $m=8, r=12, F=26, Q=1/6$ | `[5, 5, 5, 5, 6, 6, 7, 8]`
  34–35. `cf_386, cf_387` (`11046.368, 28986.368`): `L_00 · M_00 · M_01 · R_01` | $m=9, r=12, F=28, Q=2/6$ | `[5, 5, 5, 5, 6, 6, 6, 6, 8]`
  36. `cf_583` (`439568.363`): `L_00 · M_00 · M_01 · R_01` | $m=9, r=12, F=28, Q=2/6$ | `[5, 5, 5, 5, 5, 6, 6, 6, 9]`
  37. `cf_607` (`439347.123`): `L_00 · M_01 · M_00 · R_01` | $m=9, r=12, F=28, Q=2/6$ | `[5, 5, 5, 5, 5, 5, 6, 7, 9]`
  38–39. `cf_481, cf_484` (`11056.363, 28940.363`): `L_01 · M_00 · M_00 · R_01` | $m=9, r=12, F=28, Q=2/6$ | `[5, 5, 5, 5, 5, 6, 6, 7, 8]`
  40. `cf_540` (`11780.363`): `L_00 · M_00 · M_00 · R_01` | $m=9, r=13, F=29, Q=1/6$ | `[5, 5, 5, 5, 5, 6, 7, 7, 8]`
  41. `cf_614` (`453747.123`): `L_03 · M_01 · M_00 · R_01` | $m=9, r=13, F=29, Q=1/6$ | `[5, 5, 5, 5, 5, 6, 6, 7, 9]`
  42. `cf_321` (`140.444436`): `L_01 · M_03 · M_00 · R_01` | $m=10, r=14, F=32, Q=1/6$ | `[5, 5, 5, 5, 5, 6, 7, 7, 7, 7]`
  43. `cf_516` (`28986.389`): `L_00 · M_00 · M_00 · M_01 · R_01` | $m=10, r=14, F=32, Q=1/6$ | `[5, 5, 5, 5, 6, 6, 6, 6, 7, 8]`
  44–45. `cf_309, cf_314` (`184.23356, 483.23356`): `L_00 · M_00 · M_01 · M_00 · R_01` | $m=10, r=14, F=32, Q=1/6$ | `[5, 5, 5, 5, 6, 6, 6, 7, 7, 7]`
  46–47. `cf_310, cf_315` (`184.1368376, 483.1368376`): `L_03 · M_02 · M_00 · M_00 · R_01` | $m=10, r=14, F=32, Q=1/6$ | `[5, 5, 5, 5, 6, 6, 6, 7, 7, 7]`
  48. `cf_327` (`483.1368968`): `L_03 · M_02 · M_00 · M_04 · R_01` | $m=11, r=14, F=34, Q=2/6$ | `[5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7]`
  49. `cf_326` (`184.3701176`): `L_00 · M_01 · M_02 · M_00 · M_00 · R_01` | $m=11, r=14, F=34, Q=2/6$ | `[5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7]`
- **`R_02` (`15` configs — right cap `[5,5,6,6]` adj + poles `[4,4]`, $F_{\mathrm{atom}} = 14$):**
  50. `cf_37` (`0.260517722`): `L_01 · R_02` | $m=7, r=9, F=21, Q=3/6$ | `[5, 5, 5, 5, 6, 6, 7]`
  51. `cf_47` (`0.82101962`): `L_00 · R_02` | $m=7, r=10, F=22, Q=2/6$ | `[5, 5, 5, 6, 6, 6, 7]`
  52. `cf_135` (`0.211701962`): `L_03 · R_02` | $m=7, r=11, F=23, Q=1/6$ | `[5, 5, 5, 6, 6, 7, 7]`
  53. `cf_343` (`7323.364`): `L_00 · M_02 · R_02` | $m=8, r=10, F=24, Q=3/6$ | `[5, 5, 5, 5, 5, 6, 6, 8]`
  54–55. `cf_359, cf_362` (`7328.364, 7563.364`): `L_00 · M_01 · R_02` & `L_03 · M_02 · R_02` | $m=8, r=11, F=25, Q=2/6$ | `[5, 5, 5, 5, 6, 6, 6, 8]`
  56–57. `cf_450, cf_451` (`7340.364, 7347.124`): `L_00 · M_00 · R_02` | $m=8, r=12, F=26, Q=1/6$ | `[5, 5, 5, 5, 6, 6, 7, 8]`
  58. `cf_578` (`439323.364`): `L_00 · M_01 · M_02 · R_02` | $m=9, r=11, F=27, Q=3/6$ | `[5, 5, 5, 5, 5, 5, 6, 6, 9]`
  59. `cf_584` (`453723.364`): `L_03 · M_01 · M_02 · R_02` | $m=9, r=12, F=28, Q=2/6$ | `[5, 5, 5, 5, 5, 6, 6, 6, 9]`
  60–61. `cf_485, cf_388` (`11763.364, 29163.364`): `L_00 · M_00 · M_02 · R_02` | $m=9, r=12, F=28, Q=2/6$ | `[5, 5, 5, 5, 5, 6, 6, 7, 8]` & `[5, 5, 5, 5, 6, 6, 6, 6, 8]`
  62. `cf_589` (`453963.364`): `L_03 · M_00 · M_02 · R_02` | $m=9, r=13, F=29, Q=1/6$ | `[5, 5, 5, 5, 6, 6, 6, 6, 9]`
  63. `cf_499` (`39782.1023`): `L_00 · M_02 · M_00 · M_02 · R_02` | $m=10, r=12, F=30, Q=3/6$ | `[5, 5, 5, 5, 5, 5, 6, 6, 7, 8]`
  64. `cf_514` (`39782.207`): `L_01 · M_00 · M_00 · M_02 · R_02` | $m=10, r=13, F=31, Q=2/6$ | `[5, 5, 5, 5, 5, 6, 6, 6, 7, 8]`
- **`R_11` (`3` configs — right cap `[5,5,6,6]` opp + poles `[4,4]`, $F_{\mathrm{atom}} = 14$):**
  65. `cf_134` (`0.81288362`): `L_03 · R_11` | $m=7, r=11, F=23, Q=1/6$ | `[5, 5, 5, 6, 6, 7, 7]`
  66. `cf_452` (`7347.363`): `L_00 · M_00 · R_11` | $m=8, r=12, F=26, Q=1/6$ | `[5, 5, 5, 5, 6, 6, 7, 8]`
  67. `cf_511` (`28947.363`): `L_01 · M_00 · M_00 · R_11` | $m=9, r=13, F=29, Q=1/6$ | `[5, 5, 5, 5, 6, 6, 6, 7, 8]`

#### B. From `S_10` ($k = 1$ ear: `1` atom $\to$ `1` configuration)
- **`M_28` (`1` config — 4-pole `[5,5,5]` + poles `[4,4,5,7]`, $F_{\mathrm{atom}} = 15$):**
  68. `cf_527` (`7385.137`): `L_00 · M_28 · R_00` | $m=9, r=12, F=28, Q=2/6$ | `[5, 5, 5, 5, 5, 5, 7, 7, 8]`

#### C. From `S_14` ($k = 2$ ears: `4` atoms $\to$ `15` configurations)
- **`M_16` (`3` configs — 4-pole `[5,5,6,7]` + poles `[3,3,4,6]`, $F_{\mathrm{atom}} = 17$):**
  69. `cf_133` (`182.3683280`): `L_02 · M_16 · R_00` | $m=10, r=11, F=29, Q=5/6$ | `[5, 5, 5, 5, 5, 5, 5, 6, 7, 7]`
  70–71. `cf_174, cf_175` (`186.1308120, 186.3683280`): `L_00 · M_16 · R_00` | $m=10, r=12, F=30, Q=4/6$ | `[5, 5, 5, 5, 5, 5, 6, 6, 7, 7]`
- **`M_32` (`1` config — 4-pole `[5,5,5,7]` + poles `[3,3,5,6]`, $F_{\mathrm{atom}} = 17$):**
  72. `cf_306` (`184.3686417`): `L_03 · M_01 · M_32 · R_00` | $m=11, r=14, F=34, Q=3/6$ | `[5, 5, 5, 5, 5, 5, 6, 6, 7, 7, 7]`
- **`R_03` (`7` configs — right cap `[5,5,5,6,6,7]` A + poles `[3,3]`, $F_{\mathrm{atom}} = 19$):**
  73. `cf_45` (`182.1310580`): `L_02 · R_03` | $m=9, r=10, F=26, Q=5/6$ | `[5, 5, 5, 5, 5, 5, 6, 6, 7]`
  74–75. `cf_69, cf_70` (`184.460806, 184.1306806`): `L_00 · R_03` | $m=9, r=11, F=27, Q=4/6$ | `[5, 5, 5, 5, 5, 6, 6, 6, 7]`
  76. `cf_88` (`184.1324806`): `L_03 · R_03` | $m=9, r=12, F=28, Q=3/6$ | `[5, 5, 5, 5, 6, 6, 6, 6, 7]`
  77–78. `cf_172, cf_173` (`184.511206, 184.3682806`): `L_00 · M_01 · R_03` | $m=10, r=12, F=30, Q=4/6$ | `[5, 5, 5, 5, 5, 5, 6, 6, 7, 7]`
  79. `cf_213` (`184.3686406`): `L_03 · M_01 · R_03` | $m=10, r=13, F=31, Q=3/6$ | `[5, 5, 5, 5, 5, 6, 6, 6, 7, 7]`
- **`R_09` (`4` configs — right cap `[5,5,5,6,6,7]` B + poles `[3,3]`, $F_{\mathrm{atom}} = 19$):**
  80. `cf_44` (`182.1307280`): `L_02 · R_09` | $m=9, r=10, F=26, Q=5/6$ | `[5, 5, 5, 5, 5, 5, 6, 6, 7]`
  81. `cf_71` (`186.1307280`): `L_00 · R_09` | $m=9, r=11, F=27, Q=4/6$ | `[5, 5, 5, 5, 5, 6, 6, 6, 7]`
  82. `cf_89` (`483.1324806`): `L_03 · R_09` | $m=9, r=12, F=28, Q=3/6$ | `[5, 5, 5, 5, 6, 6, 6, 6, 7]`
  83. `cf_176` (`197.1307280`): `L_00 · M_01 · R_09` | $m=10, r=12, F=30, Q=4/6$ | `[5, 5, 5, 5, 5, 5, 6, 6, 7, 7]`

#### D. From `S_17` ($k = 3$ ears: `3` atoms $\to$ `4` configurations)
- **`R_14` (`2` configs — right cap `[5,5,5,5,6,6,8]` + poles `[3,3]`, $F_{\mathrm{atom}} = 22$):**
  84. `cf_354` (`7384.442806`): `L_02 · R_14` | $m=10, r=11, F=29, Q=5/6$ | `[5, 5, 5, 5, 5, 5, 5, 6, 6, 8]`
  85. `cf_375` (`7384.1306806`): `L_00 · R_14` | $m=10, r=12, F=30, Q=4/6$ | `[5, 5, 5, 5, 5, 5, 6, 6, 6, 8]`
- **`R_22` (`1` config — right cap `[5,5,5,5,6,7,8]` A + poles `[3,3]`, $F_{\mathrm{atom}} = 23$):**
  86. `cf_442` (`8823.442802`): `L_02 · R_22` | $m=10, r=12, F=30, Q=4/6$ | `[5, 5, 5, 5, 5, 5, 5, 6, 7, 8]`
- **`R_23` (`1` config — right cap `[5,5,5,5,6,7,8]` B + poles `[3,3]`, $F_{\mathrm{atom}} = 23$):**
  87. `cf_441` (`8403.442806`): `L_02 · R_23` | $m=10, r=12, F=30, Q=4/6$ | `[5, 5, 5, 5, 5, 5, 5, 6, 7, 8]`

#### E. From `S_20` ($k = 4$ ears: `1` atom $\to$ `1` configuration)
- **`R_26` (`1` config — right cap `[5,5,5,5,5,6,6,9]` + poles `[3,3]`, $F_{\mathrm{atom}} = 25$):**
  88. `cf_594` (`439384.460806`): `L_00 · R_26` | $m=11, r=13, F=33, Q=4/6$ | `[5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 9]`

---

## 9. Six New Folding & Complexity-Reduction Breakthroughs Across the Formal Proof (`four_colour_formal_2026.tex`)

Probing the live Lean data (`DischargingData586.lean`, `DischargingCore.lean`, `CertD05..15.lean`, `K3SynthExec.lean`, and `TriTrie`) through the radial/modular lens of Sections 1–8 uncovered **six concrete, lossless algebraic and structural compressions**:

![Discharging Rule Unfolding Pyramid & Exact 3-Gram Karp Collapse](rules281_unfolding_and_karp_matrices.png)

*(Vector version: `NewIdeas/rules281_unfolding_and_karp_matrices.pdf`.)*

---

### 9.1 Unfolding & Factoring the `281` Discharging Rules (`1 → 4 → 22 → 64 → 126 → 144 → 281`, Down to `139` Irreducible Schemas)

The `281` rules in `DischargingData586.lean` are not an unstructured flat table; they form an exact **radial locality unfolding pyramid** rooted at a single 0-hop Euler cone seed (`R012`):

1. **Exact Mirror Factorization (`281 → 144` Mirror Generators + Zero-Reflection Mirror Invariance):**
   - `281 = 7 achiral + 2 × 137 chiral pairs = 144` mirror-canonical generators (`17` on $d=5$, `16` on $d=6$, `88` on $d=7$, `23` on $d=8$).
   - Currently, Lean stores all `281` oriented rules separately and runs a reflection check (`mirrorPerm281_ok`) to verify orientation invariance. Defining outgoing flow directly as a symmetrized sum over the `144` generators,
     $$\mathrm{out}^{\mathrm{sym}}(e) = \sum_{g \in G_{144}} w_g \bigl(\mathbb{I}_g(e) + \mathbb{I}_g(e^{\mathrm{mirror}})\bigr)$$
     (with half-weight on the 7 achiral generators, or single evaluation), **cuts the rule table in half (`281 → 144`)** and makes $c_1(T^{\mathrm{mirror}}, v) = c_1(T, v)$ hold **definitionally in two lines by `Int.add_comm`** with zero reflection.
2. **4-Shell Radial Locality Hierarchy (`1 + 12 + 49 + 82 = 144`):**
   - **Tier 0 (`1` 0-hop root seed):** `R012` (`deg 5 -> deg ≥ 6` sends $+4/20 = +1/5$), distributing a degree-5 cone's $+1$ Euler charge equally across its 5 spokes ($5 \times \frac{1}{5} = +1$).
   - **Tier 1 (`12` 1-ring spoke windows $\to$ `10` degree-polymorphic wedge schemas):** Pure 1-ring spoke intervals (`+2/20 = +1/10`, zero hats/fans). Notably, two pairs of rules across `deg = 5` and `deg = 6` are *identical* relative wedge schemas around target `sp_0`:
     - `(sp_{-2} = 5, sp_{-1} ∈ 5..6, sp_0 ∈ 6..9)` (`R000/R001` on $d=5$ and `R019/R020` on $d=6$),
     - `(sp_{-1} = 5, sp_0 ∈ 7..9)` (`R010/R011` on $d=5$ and `R025/R026` on $d=6$).
     Combined with `3` adjacent-interval hypercube merges (`144 → 141`), this reduces the `281` rules to **`139` irreducible degree-polymorphic mirror schemas**.
   - **Tier 2 (`49` shared-hat generators):** Adds 2-ring facial-apex (`hat`) tests (`±2/20, ±1/20`) resolving degree-5 outer pinches and triangle-apex relays.
   - **Tier 3 (`82` private-fan generators):** Adds 2-ring private-fan intervals—`64` of them on `7 → 7` and `13` on `8 → 7`—which act as targeted exclusion masks carving around $G_{120}$-type self-paired saddle crystals (`[6,6,7,6,6,7,7]`, `[5,6,7,7,6,5,9]`).
3. **Shared Radial Prefix-Trie Evaluation (`3,083 → 1,096` Interval Tests, `2.8×` Fewer Checks):**
   - Compiling the `144` generators along the radial hierarchy `(nU → target sp2 → flanking spokes → hats → fans)` collapses `3,083` raw interval comparisons per dart down to `1,096` shared trie nodes, skipping all `128` oriented `7 → 7` rules in a single integer test whenever `(deg u, deg v) ≠ (7, 7)`.

---

### 9.2 Exact `126×` GCD Scale Collapse (`M = 2,520 → M = 20`)

Across the entire formal discharging system,
$$\gcd\bigl(\{w_p\}_{p=0}^{280},\; 2{,}520,\; 1{,}512\bigr) \;=\; 126.$$
Dividing every integer in `SphericalKirchhoffKarp.lean` and `DischargingData586.lean` by `126` is **100% lossless** and shrinks the arithmetic by two orders of magnitude:
- Minimal exact integer scale: **$M = 20$** (initial charge $c_0(v) = 20(6 - d)$, global sum $\ge 240$),
- All rule weights become tiny 3-bit signed integers: **$w_p \in \{-2, -1, +1, +2, +4\}$**,
- Five-gram Karp spoke ceiling: **$12$** (instead of `1,512`),
- High-degree tail elimination ($d \ge 16$): $20(6 - d) + 12d = \mathbf{8(15 - d) < 0}$.

---

### 9.3 Exact 12-Line Closed-Form Formula Replacing the `18,756`-Byte `cp3125Hex` Table (`0 / 3,125` Mismatches!)

Inspecting all $5^5 = 3{,}125$ entries of `cp3125Data` (and `phi625Data ≡ 0`) revealed an extraordinary collapse:
1. Every entry of `cp3125Data` is divisible by **`252`** (so `cp3125 / 252` lives in **tenths** $\{0, 1, 2, 3, 4, 5, 6\}$, with `1,615 / 3,125 = 51.7%` equal to `0`).
2. **99.2% (`123 / 125`) of center 3-grams `(b, c, d)` do not depend on the outer letters `(a, e)` at all!** Only the single mirror pair `(5, 8, 7)` (which equals `1/10` iff `e = 6`) and `(7, 8, 5)` (which equals `1/10` iff `a = 6`) ever inspects `a` or `e`.
3. Even better, `cp3125Data` is **100% bit-for-bit identical (`0 / 3,125` mismatches)** to the following tiny closed-form function (in tenths, $\times 252$ at scale $2{,}520$ or $\times 2$ at scale $20$):
   - **$c = 5$ (Cone — strictly additive):** $10\,c^+(a,b,5,d,e) = 2 + \beta_5(b) + \beta_5(d)$, where $\beta_5(5)=2,\; \beta_5(6)=1,\; \beta_5(7..9)=0$.
   - **$c = 6$ (Flat Hex — strictly additive):** $10\,c^+(a,b,6,d,e) = \beta_6(b) + \beta_6(d)$, where $\beta_6(5)=3,\; \beta_6(6)=2,\; \beta_6(7..9)=0$.
   - **$c = 7$ (Heptagon Saddle):** `6` on `{5,5}`, `5` on `{5,6}`, `4` on `{6,6}`, `3` if $7 \in \{b,d\}$ and $\min(b,d) \in \{5,6\}$, `2` if $\min(b,d) \in \{5,6\}$ and $\max(b,d) \in \{8,9\}$, else `0`.
   - **$c = 8$ (Octagon Saddle):** `4` on `(5,8,5)`, `1` on `(5,8,6)/(6,8,5)`, `1` on `(b=5,d=7,e=6)` or `(d=5,b=7,a=6)`, else `0`.
   - **$c = 9$:** identically `0`.

**Consequences:**
- Both `cp3125Hex` (`18,756` bytes) and `phi625Hex` (`3,784` bytes) can be **deleted completely** and replaced by a 12-line pure Lean function.
- Dropping the single `(5,8,7,6)` outer-letter exception yields a **pure 3-gram ceiling (`5^3 = 125` cases instead of `3,125` — `25×` smaller, living on a `25`-vertex de Bruijn graph instead of `625` vertices)** whose maximum is *still* $6/10 = 3/5$, killing all $d \ge 16$ in `125` integer checks!

---

### 9.4 Extending Zero-Axiom Karp Pruning Down to `d = 8` (Eliminating ~`20,000+` Words from `CertD08`!)

In `four_colour_formal_2026.tex` (Table 5), `CertD08.lean` enumerates all `25,395` dihedral-canonical words of length 8—accounting for **60.0% of the entire `42,328`-word discharging corpus**—even though **`20,540` (`80.9%`)** of those words close immediately with zero configuration embeddings (`n_emb = 0`).

Why wasn't the zero-axiom Karp pre-filter applied to $d = 8$ as it was to $d \ge 9$? Only because $d \ge 9$ sends zero outgoing charge. **However, decoding `rules281` shows that all `45` outgoing rules on sender degree `d = 8` have strictly positive weights (`+1/20` and `+1/10`)—zero negative rules exist at `d = 8`!**
- Therefore $\mathrm{outTransfer}(T', e) \ge 0$ holds **unconditionally at $d = 8$** just as at $d \ge 9$!
- Applying the exact $n_V = 8$ 5-gram (or 3-gram) cyclic pre-filter prunes over **`20,000` degree-8 words** inside the word generator before `CertD08` even runs (for reference, even the looser $n_V = 9$ 5-gram bound already cuts `25,395` down to `3,406` words!), shrinking the total link-word corpus across all degrees roughly **in half** (`42,328 → ~21,000`) and bringing `CertD08` cleanly within pure-kernel `by decide` range.

---

### 9.5 Full `$S_4$` First-Appearance Canonicalization + Ring Automorphisms in `TriTrie` (`8×–16×` Reduction at $r = 13, 14$)

In Section 7.3 (Table 7) of `four_colour_formal_2026.tex`, `TriTrie` fixes only $(c_0, c_1) = (0, 1)$, generating $3^{r-1} = 1{,}594{,}323$ ternary leaves at $r = 14$ whereas $|\mathcal{C}_{14}| = 199{,}291$ is **exactly $8.00\times$ smaller**. Two structural symmetries account for that $8\times$ factor (plus an additional $\le 2\times$ per symmetric configuration):
1. **First-appearance `{2, 3}` symmetry breaking (`2×`):** Tracking a single boolean `seen23` down the trie recursion so the first ring vertex outside $\{0, 1\}$ must take colour `2` (never `3`) halves the trie immediately with zero arithmetic.
2. **Closing-edge constraint $c_{r-1} \ne c_0$ + Ring Automorphism Quotient $\mathrm{Aut}_{\mathrm{ring}}(K)$ (`4×–8×`):** Restricting the final branch to the 2 colours $\ne c_0$, pruning dead partial boundary arcs incrementally against the left/right cap tables during trie construction, and quotienting by mirror/rotational symmetries of symmetric configurations brings $r = 13, 14$ kernel reduction down from $12\text{–}40\,\mathrm{s}$ into the **$1.5\text{–}5\,\mathrm{s}$ pure-kernel `by decide` regime**.

---

### 9.6 Shared Skeleton-DAG Memoization for `K3Prog` (`1 → 9 → 25 → 74`)

Currently `K3SynthExec.lean` executes `74` disconnected straight-line `K3Prog` scripts (`1,518` total constructor steps), repeatedly re-synthesizing $W_5$ (`S_06`), $W_6$, and shared triangle fans from `seedK3`. Even naive exact prefix sharing drops `1,518 → 1,251` steps (`-17.6%`), and factoring `K3SynthExec` directly along the **`1 → 9 → 25 → 74` skeleton DAG**—evaluating each skeleton's interior `FrontierState` table once before sprouting outer fan triangles—eliminates redundant interior state expansions so `seedK3_synthesizes_valid_dict74` can also target pure-kernel `decide`.

---

## 10. Five Deeper Structural & Algorithmic Foldings Across Tangles, Kempe Closure, DFS Certificates, and Layer 3

Continuing the empirical scan across `FastTangleData586.lean`, `CertD05..15.lean`, `DCheck`, and `SingleRuleK3.lean` revealed five additional orthogonal compressions:

### 10.1 The `405`-State (`40`-Orbit!) Finite Automaton for All `580` Configuration Interiors (`83.1%` Matrix Deduplication + Top-Down BDD Construction)
Scanning all `6,966` $16 \times 16$ boolean transfer matrices across the `37` base bimodules in `FastTangleData586.lean` revealed extreme algebraic low-rank structure:
- **`83.1%` exact matrix duplicates:** Out of `6,966` stored $16 \times 16$ transfer matrices, **only `1,180` are distinct**! Indexing `dict74Exec` into those `1,180` unique matrices shrinks the prime bimodule table by **`5.9×`** immediately.
- **Only `78` distinct 16-bit row masks:** Across all $6{,}966 \times 16 = 111{,}456$ matrix rows, **only `78` unique 16-bit pole masks** (out of $2^{16} = 65{,}536$) ever occur!
- **Closed `405`-state (`40`-orbit) DFA:** Closing all initial `Cap_L` / `Cap_R` pole masks (`295` masks) under arbitrary chains of bimodule multiplications $L \circ M_1 \circ \dots \circ M_k$ terminates in **2 steps at exactly `405` reachable 16-bit states**—which collapse modulo $S_4$ colour permutations to **`57` $S_4$-orbits** and modulo pole transposition to **just `40` $(S_4 \times \mathbb{Z}_2)$-orbits**!
- **Algorithmic payoff:** Instead of looping over all $|\mathcal{C}_{14}| = 199{,}291$ boundary colourings to compute $\mathcal{G}_0(K)$ for each configuration, walking the boundary word top-down over this `405`-state DFA constructs $\mathcal{G}_0(K)$ directly as a **hash-consed Reduced Ordered BDD / shared `TriTrie`** where identical `(step, dfaState, prevTop, prevBot)` nodes merge in $O(1)$.

### 10.2 Factoring Catalan Matchings & `θ`-Search Out of the `586` Kempe Closures (`FastTangleCerts586`)
In Birkhoff Kempe closure (`GoodT`), testing all $\theta \in \{1, 2, 3\}$ and up to $C_7 = 429$ Catalan matchings per unclosed colouring across `586` configurations repeats identical planar matching geometry millions of times:
1. **Transition-Mask Memoization (`199,291 → ≤ 8,192` even-parity bitmasks):** For any colouring $c \in \mathcal{C}_r$ and pairing $\theta$, the set of Catalan matchings and region-swap permutations depends *solely* on the $r$-bit even-weight transition mask $b_i = \mathbb{I}[\theta(c_i) \ne \theta(c_{i+1})]$ ($\le 2^{r-1} = 8{,}192$ masks at $r = 14$, or $\sim 300$ dihedral necklaces). Precomputing the Catalan swap kernel once per ring size $r \in \{6..14\}$ factors matching enumeration completely out of the `586` configuration checks.
2. **2-Bit Witnessed `θ` Schedules:** Because `GoodT` is existential over $\theta \in \{1, 2, 3\}$, supplying the winning 2-bit $\theta$ tag per closure step eliminates failed-$\theta$ search inside Lean's kernel (`2×–3×` speedup).

### 10.3 Static Witness Trees vs. In-Kernel `PreparedDFS` Search + `1`-Ring Sieve (`CertD05..15`)
Inspecting witness multiplicity `n_emb` across all `42,328` canonical link words in `CertD05..15` showed:
- **`28,389 / 42,328` (`67.1%`) close at depth `0` with zero branching:** `25,496` words have `n_emb = 0` ($\mathrm{ub}_0 \le 0$), and another **`2,893` words have `n_emb = 1`** (an unconditional 1-ring configuration like Birkhoff `cf_0` [`24,176` total hits], `2.122` `cf_1` [`41,803` hits], or `2.126` `cf_3` [`23,482` hits] sitting directly on $v_0$'s 1-ring!).
- **Single-use configuration bridge (`cid = 99`):** Across all `42,328` words, all `586` configurations are used, **except one configuration (`cid = 99`) is used literally once** (`cid = 311` twice, four configs 3 times)—pinpointing the exact 1-leaf surgical bridge to $C = 585$.
- **Static `DfsCert` witness trees:** On the remaining `13,939` multi-witness words, Lean currently executes a heuristic branch-and-bound solver (`PreparedDFS`) at verification time. Emitting the **already-found binary split tree** (`split var mask L R | ubLeaf | embLeaf k`) into the shard turns verification into a linear-time structural tree check with zero search heuristics, ideal for pure-kernel `by decide`.

### 10.4 Making All of Layer 3 Reflection-Free (`10 → 0` `native_decide` in `DCheck`)
In Table 8 of `four_colour_formal_2026.tex`, Layer 3 carries only `10` `native_decide` axioms (`DCheckRingMeet` on $r \in \{4, 5\}$ where $|\mathcal{C}_4| = 4$ and $|\mathcal{C}_5| = 10$, plus small base-4 Catalan `Array` tables). Replacing `Array` indexing in `DCheckRingMeet` with plain `Nat` bitmasks (`16`-bit and `1,024`-bit masks) lets all `10` checks pass by pure kernel `decide` in `< 0.1s`—making **all of Layers 1, 2, and 3 (~95+ modules) 100% reflection-free (`0` `native_decide`)**.

### 10.5 Dualizing `K3Prog` into Binary Triangle-Spin Trees ($\epsilon_t \in \{+1, -1\}$) & Modular Wheel Equations
Connecting Route II's Eisenstein holonomy (`Papers/four_colour_programme_2026/`) directly to `SingleRuleK3.lean`:
- In any proper 4-colouring, once one edge $(a, b)$ of a triangle is coloured, the third vertex $w$ has **only 2 choices**—clockwise ($\epsilon_t = +1$, $+60^\circ$ colour-phase step) or counter-clockwise ($\epsilon_t = -1$, $-60^\circ$ step).
- Thus a `K3Prog` of $F$ triangles is a **binary orientation tree in $\{+1, -1\}^F$** ($2^F$ spin states rather than $4^V$ colour states), where `forgetVertex(h)` on a closed interior hub of degree $d_h$ is simply the modular combination-lock equation from Section 1:
  $$\sum_{t \ni h} \epsilon_t \equiv 0 \pmod{3}, \qquad \left|\sum_{t \ni h} \epsilon_t\right| \le d_h - 2.$$
  For a buried $5$-hub ($W_5$), $\sum_{i=1}^5 \epsilon_i = \pm 3$: **4 triangles spin one way and 1 triangle flips the other way** ($2 \times \binom{5}{1} = 10$ spin states total!), turning interior tangle synthesis into pure modular spin-sum filtering over $\mathbb{Z}_3$.

---

## 11. From Reductive Contradiction to a First-Principles Constructive Inductive Proof

### 11.1 Why the Current Proof Feels "Reductive" (Backwards)
Every classical proof since Birkhoff (1913), Appel–Haken (1977), RSST (1997), and Gonthier (2005) is phrased **backwards by contradiction**:
1. Assume a *minimal non-4-colourable counterexample* $T$ exists;
2. Prove $T$ cannot have vertices of degree $\le 4$, cannot have separating $3, 4, 5$-cycles, and cannot contain any reducible patch $K$;
3. Use discharging to prove $T$ *must* contain some $K$—contradiction (`False`), therefore a 4-colouring exists non-constructively.

### 11.2 Flipping the Spine Forward: Constructive Induction from `seedK3` Upward (Zero Contradiction)
Because every step in Layers 1–4 is actually a **constructive colouring extension**, the entire proof can be stated and proved **forward by strong induction on $|V(G)|$** (producing an explicit proper 4-colouring $f : V(G) \to \mathrm{Fin}\,4$ from `seedK3` upward, with **zero `MinimalCounterexample` contradiction**):

- **Base Case ($|V| \le 4$ — `seedK3` / $K_4$):**
  Assign distinct colours $(0, 1, 2)$ on `seedK3` (and $3$ on a fourth apex).
- **Forward Inductive Step (given $G$ on $n$ vertices, assuming any spherical map on $< n$ vertices has an explicit 4-colouring):**
  Inspect $G$ in three constructive stages:
  1. **Vertex Peel ($\deg(v) \le 4$):** Recursively 4-colour $G - v$ ($n - 1$ vertices). If $v$ sees $\le 3$ colours, assign the free colour; if $v$ has 4 neighbours of 4 distinct colours, flip **one** non-crossing Kempe chain (`alternating_walks_intersect`) to free a colour for $v$. *(Constructively handles the entire Five-Colour Theorem too!)*
  2. **Cycle Split (separating $3, 4,$ or $5$-cycle $C$):** Split $G$ along $C$ into $G_{\mathrm{in}}$ and $G_{\mathrm{out}}$ (both $< n$ vertices), recursively 4-colour both, permute/Kempe-align their boundary colours on $C$ (`meet4`/`meet5`), and glue them into a 4-colouring of $G$.
  3. **Patch Contraction & `glueK3` Fill (when $\delta(G) \ge 5$ and internally 6-connected):**
     Compute post-diffusion curvature $c_1(v)$ at scale $M = 20$ (`c_0(v) = 20(6 - \deg v)`). Since $\sum_v c_1(v) = 240 > 0$, constructively pick the first vertex $v_0$ with $c_1(v_0) > 0$, extract its unavoidable local patch $K$ around $v_0$, recursively 4-colour the smaller quotient $G / X$ ($< n$ vertices), execute the finite sequence of exterior Kempe swaps placing $\partial K$ into $\mathcal{G}_0(K)$, and **colour the interior of $K$ forward triangle-by-triangle (`seedK3` $\to$ `glueK3`)**!

### 11.3 Honest Boundary: Why Patch Induction Cannot Shrink to Single-Vertex Induction (and How to Make the Rules Human-Simple)
- **Why single-vertex forward induction alone cannot close 4CT:** As proved in Route I (`Vacancy Induction` frozen orbits) and Route II (`Seam Tilt Theorem` $R \ge (L-6)/4$ and the 120-vertex octahedral sphere $G_{120}$), growing a triangulation one vertex at a time hits global Kempe-chain locks unless local patches up to $V_{\mathrm{int}} = 12, r = 14$ are reduced together.
- **Why `281` rules existed—and how to simplify them if human readability beats minimizing $C$:**
  At minimal integer scale $M = 20$, **88 of the 144 mirror rules (`171 / 281` oriented rules)** exist *solely* to push $C$ from $627 \to 586$ across $G_{120}$-like `7 → 7` saddle clusters. Because `seedK3` generates any configuration interior automatically from a single triangle, stepping slightly right on the $(C, R)$ curve ($C \approx 627\text{–}633$) collapses the discharging rule table from `281` machine boxes back down to **$\sim 30$ human-readable 1-page triangle-wedge rules** at $M = 20$ (`+4` baseline from deg-5 cones, `±1, ±2` across shared `K3` corners), paired with the 12-line closed-form 3-gram ceiling eliminating all $d \ge 16$. *(Update Nov 19: Implemented even more cleanly on `novelCore` at integer scale $M = 10$ with `35` schemas / `66` positive rules `w ∈ {1, 2}` and `d ≥ 15` closed-form elimination!)*

---

## 12. Why Exactly `9` Wheel Cores ("Hexagons Are the Bestagons"), Polyhedral Floors vs. Coastlines, & Hadwiger–Nelson (`dde7b0be`, `42137278`)

### 12.1 Hexagon Spacer Law ($r_{\min}(W_d) = 2d - 2$) Explaining the Exact `9` Wheel Cores
Across both `C = 586` (`74` prime tangles, `91` atoms) and `C = 633` (`79` prime tangles, `96` atoms), iteratively snipping degree-2 boundary ears collapses every closed interior skeleton onto **`25` skeletons** and **exactly `9` irreducible wheel cores**:
$$\{K_3,\; W_5,\; W_6,\; W_7,\; W_{5,5},\; W_{6,5},\; W_{7,5},\; W_5 \bowtie W_5,\; W_{7,6}\}.$$
Why never fewer, and why never $W_8, W_9,$ or $W_{6,6}$?
- **Hexagons ($d = 6$) are zero-curvature Euclidean spacers:** Surrounding a single buried hub of degree $d$ exclusively by flat degree-6 rim vertices produces a ring of exact length
  $$r_{\min}^{\text{flat}}(W_d) = \sum_{i=1}^d (6 - 4) = 2d - 2 \qquad (r = 8, 10, 12, 14 \text{ for } d = 5, 6, 7, 8).$$
  Wait: for $W_d$ to avoid having zero net cone curvature ($6Q_{\mathrm{int}} = (6 - d) + \sum (6 - d_i) > 0$), a buried $d \ge 6$ hub must include $(d - 5)$ rim vertices of degree $5$, shrinking $r$ to $r = (2d - 2) - (d - 5) = d + 3$—**unless** adjacent degree-5 rim vertices trigger an embedded smaller reducible patch (`0.7322` Birkhoff diamond or $W_5$)!
- **Antichain exclusion above $d = 7$:** At $d = 8$, avoiding adjacent degree-5 rim vertices while maintaining Kempe D/C-reducibility forces $r \ge 13\text{–}14$, where every candidate patch already contains an embedded smaller reducible subconfiguration. Similarly, `42 / 47` configurations restored in `586 → 633` required **`0` new tangles**, and all `5` extra tangles (`M_39..41, R_29..30`) landed on existing skeletons (`S_06, S_07, S_08, S_18`) inside `C_01 = K_3` and `C_02 = W_5` (`0` new skeletons, `0` new wheel cores!).

### 12.2 Non-Arbitrary Polyhedral Walls vs. Human-Chosen Halting Coastlines
The trade-off between $(633, 66)$ and $(586, 281)$ is a human-chosen **coastline**, whereas three **intrinsic polyhedral walls** hold for *every* local discharging proof:
1. **Goldberg Fullerenes Force $R > 0$ at Every Finite Radius:** Goldberg polyhedra $G(m, n)$ separate 12 pentagonal cones ($d = 5$) by arbitrarily wide flat hexagonal sheets ($d = 6, c_0 = 0$), proving no finite radius-$k$ configuration list can be unavoidable at $R = 0$.
2. **`[5^7]` Saddle Overpayment Forces $\ge 3$-Gram Sector Context:** Around a degree-7 hub surrounded by seven degree-5 cones (`[5^7]`, $c_0 = -10$), edge-blind rules sending $+2$ per spoke overpay $+14 - 10 = +4 > 0$; rules must inspect $\ge 3$ consecutive spokes around the sender/receiver to throttle transfers.
3. **Configuration-Dodging Spheres ($G_{120}$) Force $r = 14$:** Minimum-degree-5 triangulations of the sphere with $+120$ global charge evade all reducible patches of ring $r \le 13$, forcing the $r = 14$ horizon.

### 12.3 The Three-Regime Hexagon Bridge to Hadwiger–Nelson ($\chi(\mathbb{R}^2) \in \{5, 6, 7\}$)
The zero-curvature hexagon (`W_6`) sits at the hinge of three chromatic problems:
- **Flat hexagonal map ($Q = 0$):** Dual triangulation is 3-partite $\implies \chi = 3$.
- **Closed spherical triangulation ($\sum (6 - d_v) = 12$ sixth-turns):** Pentagonal cones force $\chi = 4$, proved constructively here by finite forward induction (`0` compactness axioms).
- **Continuous Euclidean unit-distance plane $\mathbb{R}^2$ (Hadwiger–Nelson):** Isbell's periodic 7-colouring of the flat `W_6` hexagon tiling ($1$ centre hexagon + $6$ neighbours) gives $\chi(\mathbb{R}^2) \le 7$, while unit-distance lower-bound formalizations ($\chi(\mathbb{R}^2) \ge 5$ [de Grey 2018] and Sept 2026 $\chi(\mathbb{R}^2) \ge 6$ claims) rely non-constructively on De Bruijn–Erdős compactness (`Classical.choice` / ultrafilters) to pass from $\mathbb{R}^2$ to finite graphs.

---

## 13. Modular Reciprocity (`1/6` vs. `1/10`), Closed-Loop Cellular Automaton, & Curvature-Gradient 1-Forms (`dde7b0be`, `df20a8de`)

1. **`1/6` vs. `1/10` Modular Reciprocity on Klein's Icosahedron $X(5)$:**
   - **Primal (Reducibility):** Patches fold in $\frac{1}{6}$-turns ($60^\circ$, denominator $2 \times 3 = 6$ of $\mathrm{PSL}_2(\mathbb{Z}) \cong C_2 * C_3$), with $6Q_{\mathrm{int}}(K) \in \{0, 1, 2, 3, 4, 5, 6\}$.
   - **Dual (Discharging):** Pentagonal cones subdivide each $\frac{1}{6}$-turn into $M = 2 \times 5 = 10$ sub-wedges of $\frac{1}{60}$-turn ($6^\circ$): baseline `R03` ($w=2$) sends $\frac{1}{5}$ of a sixth-turn, unit schemas ($w=1$) send $\frac{1}{10}$, and `cpVal ≤ 6` caps incoming flux at $\frac{3}{5}$ of a sixth-turn, hitting exact zero break-even on `[5^{15}]` at $d = 15$ ($-90 + 15 \times 6 = 0 \not> 0$).
   - **Common Clock $\operatorname{lcm}(6, 10) = 30$ (`60` darts):** Realized geometrically by the 30-edge, 60-dart icosahedron $X(5) = \mathbb{H}/\Gamma(5)$ (`Icosahedron.lean`).
2. **Self-Nucleating Geometric Loop:** `seedK3` unfolds locally under modular loop-closure rules into the `79` tangles and `633` patches; Kirchhoff flow acts as a **skew-symmetric discrete 1-form $\varphi_{66}$** routing scalar Gaussian curvature $c_0 = 10(6 - d)$ down the 2-ball gradient ($c_1 = c_0 + \operatorname{div}\varphi_{66}$) to locate an unavoidable patch; and inductive tangle contraction shrinks the sphere back down to `seedK3`.

---

## 14. Grothendieck's *Dessins d'Enfants*, the Non-Square Box $V_4$ Disphenoid, & Dimensional State-Sum Ladder (`dde7b0be`)

1. **Why $V_4$ Requires a *Non-Square* $a \times b \times c$ Rectangular Box ($a > b > c > 0$):**
   Inscribing $K_4$ on alternating corners $\{(+a,+b,+c), (+a,-b,-c), (-a,+b,-c), (-a,-b,+c)\}$ of a rectangular box with three distinct edge lengths gives $K_4$ opposite-edge pairs of lengths $2\sqrt{b^2+c^2}, 2\sqrt{a^2+c^2}, 2\sqrt{a^2+b^2}$ (a **rhombic disphenoid**). A square face ($a = b$) would admit $90^\circ$ 4-cycles in $D_4$, whereas $a > b > c$ restricts the orientation-preserving symmetry group of $K_4$ to **precisely the Klein four-group $V_4 = \{\mathrm{id}, \theta_1, \theta_2, \theta_3\} \cong \mathbb{Z}_2 \times \mathbb{Z}_2$** acting by $180^\circ$ rotations through the 3 pairs of opposite edge midpoints!
2. **Exact Riemann–Hurwitz Cover $\pi_{V_4} : K_4 \to K_4 / V_4 \cong \mathbb{P}^1$:**
   - $V_4$ acts freely and transitively on all **4 vertices** and all **4 faces** of $K_4$, collapsing all 4 faces onto a single fundamental triangle: **`seedK3`**!
   - The 6 edge midpoints ramify with index $e_P = 2$ in 3 pairs corresponding to the 3 Kempe pairings $\theta_1 = (01)(23), \theta_2 = (02)(13), \theta_3 = (03)(12) \leftrightarrow \{0, 1, \infty\} \subset \mathbb{P}^1$:
     $$\chi(K_4) = 4\,\chi(\mathbb{P}^1) - \sum_{i=1}^6 (2 - 1) \implies 2 = 8 - 6.$$
3. **Open-Boundary 2D State-Sum Ladder (`1D → 2D → 3D`):**
   - **1D:** Proper edge-steps on $K_2$.
   - **2D (`SingleRuleK3.lean`):** Open-boundary $V_4$-quotient triangle state sum (`seedK3` + `glueK3` + `forgetVertex`), with `spokeGadget` acting as a virtual degree-2 $K_4$ ear that projects onto a 1D proper edge constraint when its apex is forgotten.
   - **3D:** Closed tetrahedral state sums (Turaev–Viro $\mathrm{SU}(2)_k$ $6j$-symbols).

---

## 15. OEIS Dictionary (`A006342`, `A000207`, `A000108`) & Exact Choice-Free Canonical Sequences (`dde7b0be`)

1. **Exact Match to OEIS [`A006342`](https://oeis.org/A006342) ($|\mathcal{C}_r|$ at $r = n + 2$: `1, 4, 10, 31, 91, 274, 820, 2461, …`):**
   - **Primal (Mike Zabrocki):** Cyclic set partitions of $\{1, \dots, r\}$ into $\le 4$ colour classes with no cyclically adjacent vertices in the same part.
   - **Dual (Miquel Àngel Fiol, 1980):** Boundary states of a cubic **multipole** with $r$ dangling legs edge-coloured by $V_4 \setminus \{\mathrm{id}\} = \{\theta_1, \theta_2, \theta_3\}$ obeying the **Blanuša Parity Lemma** $\bigoplus_{i=1}^r \theta_{e_i} = \mathrm{id} \in V_4$. Birkhoff's Catalan Kempe closure (`GoodT`, over OEIS [`A000108`](https://oeis.org/A000108)) completes *colour-incomplete* multipoles ($\mathcal{G}_0 \subsetneq \mathcal{C}_r$) into *Kempe-complete* multipoles ($\mathcal{G}_\infty = \mathcal{C}_r$), while zero-interior `K_3`-core polygon triangulations follow OEIS [`A000207`](https://oeis.org/A000207).
2. **Two Canonical Human-Choice-Free Infinite Sequences (Computed from First Principles via `gen_canonical_all.cpp`):**
   Because numbers like `586` or `633` reflect a human-chosen halting coastline, we defined and computed two **100% human-choice-free** canonical sequences indexed by ring size $r \ge 6$:
   - **Sequence A — Canonical Minimal Strictly D-Reducible Configurations $d(r)$:** Isomorphism classes (modulo dihedral ring reflection/rotation) of internally 6-connected triangulated disc patches of ring length $r$ that are strictly Kempe D-reducible ($\mathcal{G}_\infty(K) = \mathcal{C}_r$) and minimal (contain no smaller strictly D-reducible subpatch):
     $$d(6) = 1,\quad d(7) = 1,\quad d(8) = 5,\quad d(9) = 15,\quad d(10) \ge 63 \;\text{ ($m \le 8$)}.$$
     *(Recovers 100% of RSST's D-reducible subsets on $r = 6..9$ [`1, 1, 4, 7`], plus 1 additional $m=7$ minimal D-patch at $r = 8$ and 8 additional minimal D-patches at $r = 9$ that RSST omitted only because C-reducible shortcuts made them unnecessary.)*
   - **Sequence B — Canonical New Wheel Cores $w(r)$ First Realized at Ring $r$:** Non-isomorphic buried-hub interior wheel cores first appearing among D-antichain-free patches with $0 \le 6Q_{\mathrm{int}} \le 6$ at ring $r$:
     $$w(6) = 1\;(K_3),\quad w(7) = 0,\quad w(8) = 1\;(W_5),\quad w(9) = 0,\quad w(10) = 2\;(W_6, W_{5,5}),\quad \dots$$

---

## 16. Next-Stage Wildcard Bracelet Compression & Index of Interactive / Hardware Prototypes

### 16.1 Three-Tier Wildcard Hyperbracelet Compression (`39,235 → 13,363 → 2,262 → 10` Roots)
Auditing `CertD05..14.lean` (`39,235` dihedral 1-ring bracelets) on `novelCore` established three progressively deeper simplifications for a future `wildcardCore` branch:
1. **Tier 1 (`39,235 → 13,363` bracelets, `-66%`):** Apply the positive-rule incoming bound (`outTransfer ≥ 0`, `ub_1ring > 0`) uniformly to $d = 6, 7, 8$ just like $d = 9..14$, immediately dropping `25,872` dead bracelets (`CertD08`: `25,395 → 9,465`).
2. **Tier 2 (`162,824 → 2,262` canonical sector placements, `0` shard files):** Because satisfied 2-ball witnesses inspect on average only **`3.2` spokes** around $v_0$ (`88.6%` inspect $\le 4$ spokes!), rotation-canonicalizing all `162,824` embedding leaves across `CertD05..14` collapses them to just **`2,262` canonical 2-ball placements** (`234` at $d=5$ down to `2` at $d=14$), eliminating `CertD05..14.lean` (`12,000+` LOC) completely.
3. **Tier 3 (`10` blank `[5..9]^d` wildcard interval-tree roots):** Because `cpVal(a, b, c)` is **100% coordinatewise monotone non-increasing** across all $5^3 = 125$ triples (`0` violations!), a unified 1-ring + 2-ring interval branch-and-bound verifier can start from **just `10` blank wildcard bracelets `[5..9]^d` ($d = 5..14$)** and split spoke/fan intervals on demand.

### 16.2 Summative Interactive Web Apps & Physical Hardware Assets in `docs/navigator/`
All summative interactive visuals and hardware CAD files created across the review sessions are now consolidated in `docs/navigator/`:
- **[docs/navigator/tangles.html](file:///Users/kylemathewson/GraphColourDeductiveSolver/docs/navigator/tangles.html) + `tangles_data.js` + `origami_data.js`:** Upgraded from `586` (`74` tangles, `91` atoms) to all **`633` RSST configurations** (`79` prime tangles, `96` atoms, `25` closed skeletons, `9` wheel cores, `17,269` 3D physical origami triangles) with `All 633 Configs` / `586 Core` / `+47 Restored` filter pills.
- **[docs/navigator/step1_3b1b_player.html](file:///Users/kylemathewson/GraphColourDeductiveSolver/docs/navigator/step1_3b1b_player.html):** 3Blue1Brown-style procedural SVG animation (`912` frames) of **Part I: Easy Maps & Inductive Contraction** (Faces $\ge 4$, Degree $\le 4$ Kempe swap, 3-ring & 5-ring separating fences, and asymmetric tight cores).
- **[docs/navigator/step2_3b1b_player.html](file:///Users/kylemathewson/GraphColourDeductiveSolver/docs/navigator/step2_3b1b_player.html):** 3Blue1Brown-style procedural SVG animation (`960` frames) of **Part II: Tight Cores, 35-Schema Coin Flow & 633-Template Splice** (`10(6 - d)` piggy banks, `+120` Kirchhoff conservation, kernel template scan, and inductive splice loop).
- **[docs/navigator/v4_klein_tetrahedron_3d.html](file:///Users/kylemathewson/GraphColourDeductiveSolver/docs/navigator/v4_klein_tetrahedron_3d.html):** Interactive rotatable **3D $V_4$ Disphenoid Model** ($K_4 \to K_4 / V_4 \cong \text{seedK3}$) with live $a : b : c$ brick stretch slider, 4-edge rectangular slice plane, and animated $180^\circ$ Kempe rotations $\theta_1, \theta_2, \theta_3$.
- **[docs/navigator/magnetic_k3_tile.scad](file:///Users/kylemathewson/GraphColourDeductiveSolver/docs/navigator/magnetic_k3_tile.scad):** Two-piece M2 machine-screwed `72 mm` (`+50%`) cylinder-magnet equilateral `K_3` tile (`magnet_pair_offset = 0.12`, `split_z = 1.4 mm` deep U-pockets, both halves printing split-face down on `z = 0` to prevent around-the-60°-corner magnet jumping).
