# Multiscale Modular FFT & Out-of-Plane Cone/Saddle Resonance on Triangulated Meshes

**Date:** November 18, 2026  
**Status:** Exploratory Research Note (kept orthogonal to the flagship Lean 4 *Forum of Mathematics* submission per `Papers/mentor_office_meeting_2026.md`)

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
