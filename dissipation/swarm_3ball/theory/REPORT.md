# Window3Ball vs Window2Ball Theoretical Bounds (<550 Regime)

All scripts and results live in `/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/theory/`.

## 1. 5/6/7-World (`t >= 0.0063146`) and Single-7-Neighbor Bottleneck

### Data & Structural Profile (`world_567_7_std.pkl`)
- `world_567_7_std.pkl` contains **114,091** rows: `110,087` degree-7 receivers (`R`, 143 distinct canonical 7-links), `2,020` degree-5 senders (`S`), and `1,984` degree-6 `cons2` rows (`C`, `sc` in `{5, 7}`).
- `n7` in link distribution across the `110,087` `R` rows: `0: 94`, `1: 3,114`, `2: 19,258`, `3: 39,185`, `4: 33,217`, `5: 12,753`, `6: 2,268`, `7: 198`.
- Both Stage-1 binding single-7-neighbor rows (`5556676/5776677`, `5556776/5776567`) and all W16 `rrz` core receivers are present (`in_world=True`).

### Do 3-Ball Edge-Coupled Rules Break the Obstructions?
1. **Pure 8-vertex kite rules (`test_567_3ball_lp.py`, `796` free signed variables)** on `world_567_7_std.pkl` achieve only **`t* = 1/7 = 0.1428571429`** (worse than W16's `0.0063146` and Stage 1c's `0.0871`), because kite-only rules cannot read the receiver's full 7-link `w7` (which `q7` uses).
2. **Universal 2-ball LP (`test_universal_2ball_lp.py`, fixed `7<->7` `kite_uv` pairing):**
   - On the 6 `rrz` core receivers (`7` matched `R7` rows + `2,020` `S` + `1,984` `C`, `9,587` vars, `9,131` `mrow`s), the LP hits **`t* = 1/37 = 0.0270270270`**, matching W16's `rrz` certificate.
   - On `full_567_world` (`114,091` rows), this pairwise 2-ball LP hits **`t* = 1/7 = 0.1428571429`** (not `1/37`). W16 (`base = 7/247`, `rrz = 1/37`, `all = 0.00723`, `allK = 0.00631`) beats `1/7` via `l3q`, `pmask`/`f2b`, `xon`, `rr/z/zr`, and `OPUSF=1` admissibility rather than pairwise kite transfers alone.
3. **Minimax Decoupling Theorem for Pairwise `Window3Ball` Edge Rules:**
   Suppose a `Window3Ball` rule $T(u \to v)$ on edge $u-v$ depends only on $B_2(u)$ and the non-overlapping far-side of $B_2(v) \setminus B_2(u)$, and no 3-ball reducible configuration jointly forbids two neighbors' far sides. Note the boundary caveat: adjacent spokes $B_2(w_j)$ and $B_2(w_{j+1})$ share $t(\text{prev}(s_j)), f_{s_j,*}, t(s_j)$ in $R_3(u) = (B_2(w_j) \cap B_2(w_{j+1})) \setminus B_2(u)$, so they are **not** conditionally independent given $B_2(u)$ when rules inspect $s_j$'s outer neighbors (and $B_2(u) \cap B_2(v)$ exceeds the 8-vertex kite). When rules do not couple adjacent spokes through $R_3(u)$'s shared vertices and no 3-ball kills forbid simultaneous worst-case spokes, $m_u(B_2(u), j) \le T(B_2(u), B_2(v_j)) \le M_v(B_2(v_j), i)$ factors through $\Phi(K) = \max_{u \sim K} m_u(B_2(u), j)$.
   - **Consequence:** Without **3-ball kills** (which forbid incompatible $(B_2(u), B_2(v))$ pairs directly) or **multi-spoke coupling** (conditioning $u \to v$ on multiple spokes' 3rd-ring vertices simultaneously), pairwise `Window3Ball` rules **cannot** lower $t^*$ below the 2-ball minimax floor on a kill-free world.
   - **Where `Window3Ball` DOES help (and breaks `Stage 1`'s `10.45`/`5.23` single-7-neighbor bottleneck and `<550` synthesis):**
     1. **Eliminating `open=true` overcounting:** In `Window2Ball` (`fast_compress.cpp`), any incoming rule centered at $w_i$ that touches $B_2(w_i) \setminus B_2(u)$ sets `open=true`, which **drops** all negative-weight incoming rules (`!inst.open`) and **worst-cases** all positive-weight incoming rules. `Window3Ball` sees $B_2(w_i)$ explicitly, eliminating `open=true` overcounting on existing 2-ball/3-ball rules.
     2. **3-ball configuration kills in `<550`:** In the 4CT proof stack (`pool_configs.json`), external configurations in `[633:]` (and RSST configs of ring 8–16) span 3 rings around a hub; `Window3Ball` captures these 3-ring kills directly, excusing edge-coupled realizations that `Window2Ball` could not separate.
     3. **Single-7-neighbor bottleneck (`3,114` `n7=1` rows):** In `Stage 1`, `v` could not see `u`'s far-side hats, so every 7-slot admitting `5556676/5776677` had to budget 100% of its surplus. `Window3Ball` eliminates that view-aliasing AND allows `5->7`/`6->7` rules to see `u`'s full `(n5=3, n7=1)` 2-ball (subject to the 5-star `min` unless 3-ball kills or multi-spoke rules apply).

### Chirality & Face-Curl Symmetry (`test_3ball_vs_2ball_567.py`)
- In `world_567_7_std.pkl`, `107,545 / 110,087` (**97.7%**) of `R7` rows are chiral (not self-mirror).
- **Mirror-Symmetry Convexity Theorem:** Because the admissible world and reducible configuration stack are mirror-closed, if any non-mirror-closed (chiral) rule $D$ satisfies $\text{final}_D(v) \le t^*$ on all admissible graphs $G$ and their mirror images $\bar{G}$, then its mirror average $\tilde{D} = \frac{1}{2}(D + \bar{D})$ is mirror-closed and satisfies $\text{final}_{\tilde{D}}(v) \le t^*$.
  - Therefore, **non-mirror-closed (chiral) rules and face-curl rules CANNOT lower $t^*$** in a mirror-closed LP/world (face-curl either cancels identically around vertices or reduces to edge transfers whose chiral part cancels under mirror averaging).
  - Non-mirror-closed rules can only reduce **part count $R$** (by at most $\le 2\times$ on asymmetric rules).

## 2. Neighborhood-Box Branching Factor & Karp 9+ Tail Limits (`<550` Regime)

### Branching Factor (`analyze_branching_and_karp.py`)
- In `Window2Ball`, a degree-$d$ hub $u$ has $d$ hats + $\sum_i \text{npriv}(w_i)$ private fans ($\approx 11$ vars at $d=5$ to $\approx 22$ vars at $d=10$).
- In `Window3Ball`, each spoke $w_i$ of degree $L \in \{5,6,7,8\}$ has all $L$ link vertices inside $B_2(u)$, and exposes **$L - 4$ new 3rd-ring outer hats** in $B_2(w_i) \setminus B_2(u)$ ($1$ for $L=5$, $2$ for $L=6$, $3$ for $L=7$, $4$ for $L=8$), i.e. $2d$–$3d$ new variables across all spokes (before outer fans).
- **Analytic branching estimate** with $b_{\text{var}} \in \{2, 3\}$ equivalence classes per active outer hat and $2$–$3$ active outer hats per spoke:
  - **Spoke-separable evaluation:** $b_{\text{spoke}} = b_{\text{var}}^{h_{\text{active}}} \in [4\times, 27\times]$ (**10×–30×** branching factor over `Window2Ball`).
  - **Unfactored joint DFS** across $k \ge 3$ coupled spokes explodes as $b_{\text{spoke}}^k \in [64\times, 19683\times]$. Thus `fast_compress_3b` and `@frontier-550` rules should keep 3rd-ring conditions **per-spoke separable** whenever possible.

### Karp 9+ Tail Limits (`karp_sensitivity.py`, `active_588.txt`)
- In `active_588.txt` (all 588 from `RSST[0..632]`): `max_int_deg = {5: 1, 6: 21, 7: 277, 8: 225, 9: 53, 10: 10, 11: 1}` (**64 configs have a `9+` interior vertex**).
- On `synth_rules_588.txt` (`M=60`), `fast_compress` gives `max_cp = 36`, `lambda* = 36/1`, `tail_d0 = 15`, with **6,497** `C+` words across `d = 9..14` (`3,110` at `d=9`, `2,098` at `d=10`, taking `78.09s` in Window2Ball).
- Ablating `ST` (`564` parts), `SP` (`111` parts), or both (`rsst_71`, `71` parts) leaves Karp **unchanged** (`max_cp=36, lambda*=36/1, tail_d0=15`): the 71 RSST rules alone govern the Karp 9+ tail.
- For `M=60`, $\text{tail\_d0} = \lceil 360 / (60 - \lambda^*) \rceil$:
  - $\lambda^* = 36 \implies \text{tail\_d0} = 15$ (baseline)
  - $\lambda^* = 42 \implies \text{tail\_d0} = 20$
  - $\lambda^* = 48 \implies \text{tail\_d0} = 30$ (hard cutoff in `fast_compress.cpp`)
  - $\lambda^* \ge 60 \implies \text{tail\_d0} = \infty$ (fail)
- **Guidance for `@frontier-550`:** Keep `CP` into `9+` $\le 36/60 = 0.60 M$ (so `tail_d0 <= 15`, avoiding `10x–30x` blowup on thousands of extra `d=9..20` `C+` words), and preserve the `64` `9+` configs in `active_588.txt` unless new rules explicitly reduce `CP` into `9+`.

## 3. Negative Controls (`test_negative_controls.py`)
- **NC1** (keep only 1 `rrz` receiver `5556667/7576677`): LP becomes unbounded below ($t \to -\infty$), confirming the `1/37` obstruction requires the multi-receiver core.
- **NC2** (drop `57777` senders): LP becomes unbounded below.
- **NC3** (add weight-60 `5->9+` rule `NC_BAD_9PLUS` to `synth_rules_588.txt`): `fast_compress` fails with `rc=3`, `max_cp=90`, `lambda*=90/1`, `tail_d0=999999`.
