# Team B `@valley-trie-speed` — Does a compiled trie keep `Z = log10(ops)` flat as `R` grows to 2,858?

Everything here was produced by `trie_4ct_engine.cpp` (C++17, `-O3 -march=native`, Apple M4 Pro) driven by `run_trie_speed_benchmark.py`. The raw numbers are in `trie_speed_results.json`, and the intermediate files are in `work/`.

## Verdict (short)

1. **The rule-count penalty in discharging disappears with a compiled trie. This is solid.**
   - Compiled decision DAG: about 18–25 slot probes per vertex at every `R` from 64 to 2,858, with max depth 12–29.
   - Hub-bucketed linear scan: 166 → 6,494 comparisons per vertex over the same range.
   - Trie probes per vertex grow 1.35× between `R = 64` and `R = 2,858`. The linear scan grows 39× (NC2).
   - Charges are bit-identical between trie and linear scan on every vertex of 20 spheres, for 11 rule sets. That is 525,726 vertices per rule set and 0 mismatches. Sphere sums are exactly `+12·SCALE`.
   - 7,986 vertex charges were also recomputed in pure Python with the `verify_3ball.py` matcher (5 spheres × 11 rule sets): 0 mismatches.
2. **The East-valley dip is not confirmed or refuted by end-to-end operation counts.**
   - Measured end-to-end `Z(n = 10⁵)` is flat in `R`: `dZ/d(1000 R) = +0.006 ± 0.002` (p = 0.067), for `R = 64 → 2,858`.
   - It sits at `Z ≈ 8.90–8.93`, extrapolated from `n ≤ 4,000` only.
   - The cause is structural: after compilation, `R` does not enter the operation count. This does not show that the quadratic saddle is right.
   - My op model differs from the explorer's `logOps`, so the absolute levels are not comparable (see §4).
3. **The `@phantom-kempe` `|X| = 2` upgrades did not hold up in my live recursion.**
   - In 12/12 INC_PHANTOM jobs, every graph hit a "halo" class. I will call this the phantom failure.
   - This is either (a) a real limit: the recursion's reduced graphs are not strictly 5-connected, which is the only class their corpus covers; or (b) a mismatch between my Kempe table and `kc`.
   - I could not tell these apart. **Treat it as unresolved, not as a refutation.**
4. **`C_merge` (`ring_merges > 0`) is only partly supported by my engine.** Its Kempe closure is not merge-aware in the `kc` sense. See limitations.

## 1. Compiled decision DAG vs. linear scan (Task 1)

Values below are means over the four 100,000-vertex spheres, in ns per vertex. The `lin` column is the hub-bucketed, short-circuiting scan on the same CSR mesh. "Raw" is the same scan without hub bucketing.

| rule set (R, C, SCALE) | max depth | avg leaf depth | DAG nodes | trie probes/v | lin cmps/v | raw cmps/v | trie ns/v | lin ns/v |
|---|---|---|---|---|---|---|---|---|
| 64, 633, 60 | 12 | 8.4 | 614 | 18.5 | 166 | 480 | 1,585 | 5,137 |
| 71, 633, 60 | 12 | 8.4 | 609 | 18.4 | 190 | 538 | 994 | 3,304 |
| 238, 588, 60 | 24 | 18.5 | 2,906 | 18.8 | 407 | 1,600 | 866 | 6,301 |
| 366, 588, 60 | 24 | 18.7 | 4,951 | 18.9 | 596 | 2,429 | 829 | 9,567 |
| 415, 588, 60 | 17 | 12.0 | 3,283 | 18.9 | 646 | 2,731 | 851 | 8,895 |
| 604, 587, 60 | 24 | 18.8 | 6,026 | 18.9 | 908 | 3,973 | 816 | 13,241 |
| 609, 586, 420 (sub586) | 24 | 18.8 | 6,055 | 18.9 | 923 | 4,008 | 1,630 | 22,075 |
| 670, 584, 420 (sub586, 14 3B parts) | 24 | 18.8 | 6,363 | 19.0 | 1,052 | 4,414 | 1,560 | 23,288 |
| 678, 586, 60 (74 3B parts) | 25 | 18.9 | 6,328 | 20.2 | 1,112 | 4,466 | 1,381 | 17,922 |
| 2,410, 585, 60 (1,806 3B parts) | 29 | 23.6 | 9,316 | 20.1 | 3,063 | 15,323 | 1,185 | 30,191 |
| 2,858, 582, 60 (2,254 3B parts) | 27 | 21.5 | 10,865 | 25.2 | 6,494 | 19,177 | 1,872 | 60,326 |

- The unfolded decision tree is huge: 2.5×10⁴ internal nodes at `R = 64`, 9.95×10⁸ at `R = 2,410`. Only the hash-consed DAG is practical (≤ 10.9 k nodes). It reaches the 2,410-part set through the same DAG engine as the small sets.
- The wall-clock ratio (linear / trie) grows from about 3× at `R = 64` to about 32× at `R = 2,858`. Timings were taken on a shared machine (other agents running), so ns values are noisy. Operation counts are exact.
- The `@valley-sub586` SCALE-420 rule sets are included. The `R = 609` snapshot ended up with 0 parts of type 3B in the file I snapshotted (the file was being rewritten while I worked; I froze a copy in `work/snap_*`).
- RotOcc configuration trie (compiled first-shell trie vs. an O(C) scan, 100,000-vertex sphere):

  | C | trie nodes | ops speedup | wall speedup |
  |---|---|---|---|
  | 529 | 1,292 | 67× | 15× |
  | 588 | 1,502 | 71× | 20× |
  | 633 | 1,589 | 75× | 19× |
  | 2,822 | 5,421 | 28× | 8× |
  | 4,095 | 8,207 | 33× | 11× |
  | 8,202 | 10,628 | 39× | 12× |

  Both scans return identical matches (asserted).

## 2. End-to-end constructive 4-colouring (Task 2)

**What was run.**
- The engine recursively reduces and Kempe-colours random planar triangulations (`Adv5_10`, `Heavy78`, `GoldbergChiral`), with `n = 500, 1,000, 2,000, 4,000`.
- Every run ends with a proper-colouring check on all edges of the original graph.
- Incremental discharging was audited on `n = 500` graphs: 305–310 exact comparisons against full recomputation, 0 mismatches (charge sum `+12·SCALE` each time).
- **Scope reduction.** The task asked for `n` up to 10⁴. A single job at `n = 10⁴` ran for more than 27 minutes on the shared machine, so I capped incremental jobs at `n ≤ 4,000` and textbook jobs at `n ≤ 2,000`. The extrapolation to `10⁵` therefore reaches 25× beyond the largest measured size.

**Fits** (log-log OLS, valid runs only, 12 per job; 95% t-intervals):

| job | R | alpha (95% CI) | R² | `Z(10⁵)` (95% CI) |
|---|---|---|---|---|
| incremental, C_merge pool | 64 | 1.259 (1.218–1.299) | 0.998 | 8.90 (8.82–8.98) |
| incremental, C_merge pool | 238 | 1.265 (1.221–1.309) | 0.998 | 8.91 (8.83–9.00) |
| incremental, C_merge pool | 604 | 1.261 (1.220–1.303) | 0.998 | 8.91 (8.83–8.99) |
| incremental, C_merge pool | 2,410 | 1.259 (1.213–1.304) | 0.997 | 8.93 (8.84–9.01) |
| incremental, C_merge pool | 2,858 | 1.223 (1.189–1.258) | 0.998 | 8.92 (8.86–8.99) |
| Pure-D only (C = 3,463) | 604 | 1.279 (1.243–1.316) | 0.998 | 8.86 (8.80–8.93) |
| Pure-D only (C = 3,463) | 2,410 | 1.273 (1.239–1.308) | 0.999 | 8.87 (8.81–8.94) |
| textbook RSST, compiled trie | 64 | 2.12 (1.57–2.67) | 0.98 | 11.1 (9.9–12.3) |
| textbook RSST, compiled trie | 2,410 | 2.10 (1.51–2.68) | 0.98 | 11.1 (9.8–12.4) |
| textbook RSST, linear scan | 64 | 2.09 (1.36–2.81) | 0.97 | 11.4 (9.8–13.0) |
| textbook RSST, linear scan | 2,410 | 2.00 (0.76–3.23) | 0.90 | 12.2 (9.5–14.9) |

- The textbook-mode fits use only 5 of 9 runs per job, because the other runs aborted (see limitations), so those intervals are wide.
- **Where the operations go** (incremental, `R = 2,410`).

  | at measured `n` | share |
  |---|---|
  | (a) discharging + queue maintenance | 53% |
  | (b) RotOcc matching | 0.6% |
  | (c) graph reduction | 4.9% |
  | (d) Kempe-chain recolouring | 41% |

  Extrapolated to `n = 10⁵`, shares shift to (a) 7%, (b) 0.1%, (c) 0.4%, (d) 92%. This is because the Kempe part fits a steeper exponent than discharging. That extrapolation is only as good as a power law fitted on `n ≤ 4,000`.
- **Textbook mode does not use the incremental queue**, so it pays full-graph rescans. At `R = 2,410`:
  - compiled trie: 84% of operations are reduction scans (c);
  - linear scan: 94% are rule scanning (a).
  - Compilation therefore saves about 1.1 decades at `R = 2,410` (Z 12.2 → 11.1) but only 0.3 at `R = 64`, with large intervals. The slope across `R` for the linear scan is a two-point estimate (`+0.36 per 1,000 rules`, no error bar).
- **Floor.** The lowest measured-and-extrapolated `Z(10⁵)` is **8.86–8.87**, for Pure-D at `R = 604 / 2,410`. For the high-`R`, low-`C` corner the value is 8.92–8.93, with a ±0.08 interval.
  - This is a floor for my engine under my operation counting, not a physical floor.
  - It is set by Kempe chain growth (`alpha ≈ 1.26`), not by `R`.

## 3. `@phantom-kempe` `|X| = 2` upgrades vs. `C_merge`

- **First try, INC_PHANTOM:** 12/12 jobs, every graph (12 per job) failed on the first attempt, and the engine fell back (C_merge pool, then ring_merges = 0 configs only).
  - Therefore the INC_PHANTOM and INC_CMERGE fits above are the same measurement. The identical `Z` values in the table are not independent evidence.
- **Planted stress test** (12 upgraded configs × 3 sphere sizes = 36 runs, each sphere built around one config with a random exterior):
  - C_merge control: 23/36 valid colourings.
  - Phantom version: 3/36 valid colourings.
  - Per-size reduction-operation ratios (C_merge / phantom) range from 0.67 to 3.07 across the JSON summary buckets, with no consistent sign for small spheres. The ratios include runs where the phantom run aborted early (its operation count is then truncated), so they are **not** a clean speedup measurement.
  - Phantom failures were counted as halo hits or aborts by the engine; I did not separately tabulate which.
- **Interpretation, carefully.**
  - Their theorem is that the halo classes are impossible for any planar exterior (LP + Tutte identities), though their corpus was strictly 5-connected.
  - My recursion creates reduced graphs with degree ≤ 4 vertices and non-5-connected exteriors.
  - A Kempe table built differently from `kc` could also produce spurious halo classes.
  - I did not cross-check my tables against `kc` class by class. I recommend the verifier does that for `id = 3` first.

## 4. Do the surface models match? (Task 2 comparison)

The explorer's WLS Plane and WLS Quadratic Saddle were recomputed from `ALL_POINTS` in `pareto_explorer.html`, using its own formulas (46 points, power transform, 12× anchor boost, balanced weights). The RBF layer was **not** recomputed here.

| (C, R) | measured `Z(10⁵)` | explorer plane | explorer quadratic |
|---|---|---|---|
| 633, 64 | 8.90 | 9.50 | 10.36 |
| 588, 238 | 8.91 | 10.85 | 10.23 |
| 587, 604 | 8.91 | 11.57 | 10.07 |
| 585, 2,410 | 8.93 | 11.75 | 10.14 |
| 582, 2,858 | 8.92 | 11.90 | 9.90 |
| 3,463, 604 (Pure-D) | 8.86 | 8.73 | 11.93 |

- **Neither model matches my measurements.** My values are about 0.6–3 decades lower in the high-`R` region, and almost flat in `R`.
- Why this does not decide the question:
  - the explorer's `logOps` uses a different operation model;
  - my numbers are extrapolated from `n ≤ 4,000`;
  - my model measures an engine that calls each compiled rule once.
- What the measurements do say, within my model: the plane's `+u_R` tilt is not reproduced when the rule table is compiled. The quadratic's dip at high `R` is not reproduced either, because there is no dip, only flatness.

## 5. Negative controls (`NC1..NC4`; all can fail and did)

| control | result |
|---|---|
| NC1a: swap two children of one DAG node (`R = 2,410`, 10⁴-vertex sphere) | 1,014 vertices differ from the linear scan |
| NC1b: perturb one leaf weight; and a transfer that credits receivers `+1` extra | 4,373 vertices differ; the asymmetric version sums to 24,491 instead of 720 |
| NC2: grow `R` by 44.7× (64 → 2,858) | trie probes ×1.35, linear scan comparisons ×39.1 (raw ×39.9) |
| NC3: add a crossing edge to a sphere; K₄-pinned non-planar exterior on `2.126` | rejected by the sphere check (`non_triangular_face`); the K₄ exterior's ring colouring is stuck in a halo class. 16 halo classes on `2.126` |
| NC4: contract only `R0–I0` (invalid) on `2.126` | 41 uncovered bad classes; 30/40 planted spheres fail to colour |

## 6. Limitations and things I got wrong along the way

- **Scope cut:** `n ≤ 4,000` (incremental) and `≤ 2,000` (textbook), not 10⁴. Extrapolation is 25× beyond data.
- **Engine support for `C_merge`:** when the Kempe step finds no improving flip, or a contraction produces a degenerate graph, the run throws an abort and is recorded. The fallback chain is: standard C_merge, then ring_merges = 0 configs only. This happened in 7–8 of 12 runs per INC_CMERGE job, and in 4 of 9 textbook runs.
- **I changed the Kempe table twice.**
  - First I forced X-contracted pairs to be equal in the extension set. That produced improper colourings (adjacent vertices with the same colour), so I reverted it.
  - I also fixed a bug where restoring saved adjacency lists could apply a mutated snapshot (duplicates in the saved list; now restored in reverse).
  - Merge-aware flipping of merged ring components was added but not independently validated.
- **Debug overhead in the binary:** `DBG_PROPER` checks exist but are off by default.
- **`trie_speed_results.json` is from one full run** of the final binary, except that `trie-bench` and `color-bench` JSONs were reused for the last assembly step (`--reuse`). The `rotocc-bench` JSON came from a previous full run with unchanged matcher code.
- Planted sphere sizes are the real vertex counts (about 500, 1,000, 2,000); the bucketing by `n` in the JSON summary is noisy because each sphere has a slightly different `n`.
- **Timing noise:** other agents were running throughout; all wall-clock numbers should be treated as ±30%.

## Files

- `trie_4ct_engine.cpp` — engine and CLI (`trie-bench`, `rotocc-bench`, `color-bench`, `neg-controls`)
- `run_trie_speed_benchmark.py` — reproducible driver (`--reuse` skips the long C++ stages)
- `trie_speed_results.json` — all measurements
- `work/` — pools, manifests, per-stage JSONs, rule snapshots, run log
