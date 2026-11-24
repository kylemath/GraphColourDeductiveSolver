# Referee Verification Kit (`referee_kit/`)

This directory provides two independent, automated verification tracks for the deductive Lean 4 proof of the Four-Colour Theorem at $(C, R) = (633, 66)$ (`35` mirror-paired positive schemas at `scale = 10`).

## Track A: Zero-Dependency Python 3 First-Principles Generator & Audit

By default (`--from-scratch`), `verify_standalone.py` and `generate_from_first_principles.py` regenerate and cross-verify all finite combinatorial certificates from scratch using **100% Python 3 standard library** (`0` third-party packages, `0` precompiled binaries):

```bash
# Default mode: full first-principles generation (used for paper reporting & referee verification)
python3 referee_kit/verify_standalone.py

# Fast cached mode: replay committed pure-kernel witness tables
python3 referee_kit/verify_standalone.py --use-cached

# Standalone first-principles generator CLI
python3 referee_kit/generate_from_first_principles.py
```

`verify_standalone.py` independently verifies:
1. **Cone Hygiene & 1-Module Classical Cut (`217` active `.lean` modules, `100,593` LOC)**: Confirms **`0` `native_decide`**, `0` `sorry`, `0` custom macros, `0` `partial`, `0` custom `axiom`, `0` `unsafe`, `0` `@[extern]`, `0` `MinimalCounterexample`, `0` snapshots / `0` hex obfuscation across all `64` zero-snapshot `PureCerts00..63` shards (`89.0 KB` total) and `DischargingData633.lean` / `RotSpecs633.lean`, and verifies that `ClassicalPlanarInterface.lean` is a strict 1-module vertex cut separating Layer 4's `45,138`-LOC deductive proof architecture (`24` modules: `9` novel spec/theorem modules at `7,677` LOC + `15` soundness bridges at `37,461` LOC; `0` `native_decide`) and `35,970` LOC of certificate data (`131` modules, including `64` zero-snapshot `PureCerts00..63` Kempe shards, `K3SynthMarked200.lean`, and `57` pure-kernel `Damped*` 1-root mutex-clique discharging shards; `0` `native_decide`) from the `19,485`-LOC classical planar-graph library (`62` modules; `0` `native_decide`).
2. **100% First-Principles $K_3$ Synthesis (`79` Prime Tangles + `4` Wheel Bimodules + `200` Marked C-Quotients)**: Compiles `K3Prog` triangle programs directly from raw atom subgraphs by triangle-ear peeling + 2-triangle `spokeGadget`, evaluates all `79` prime tangles (`17,620` canonical entries), all `4` wheel-sector bimodules (`wheelDict4`), and all `200` marked C-quotient programs (`17 CapL + 144 Bimod + 39 CapR` in `mdict200`) from `seedK3`, and verifies `0` mismatches and `0` post-forget vertex reuses.
3. **`35`-Schema Discharging Table & Exact 3-Gram Max-SAT**: Parses the `35` human-readable schemas (`schemas35`), expands them into `66` mirror-paired positive rules at `scale = 10` (`w ∈ {1, 2}`), and verifies both exact sector-2 max-SAT and the closed-form 3-gram ceiling `cpVal ≤ 6` (eliminating all $d \ge 15$ via $10(6 - d) + 6d = 60 - 4d \le 0$).
4. **Degree-5..14 Unavoidability & Full `633`-Configuration Verification**: Verifies the exact `rsst633Configs ↔ cf_0..632` rotation bijection, sixth-turn Euler identity, linear/bowtie/cyclic-wheel/marked-quotient tangle evaluation, `CF`/`CM` contraction safety, and Kempe closure across all `633` RSST configurations (`249 D + 333 CF + 51 CM`), and closes all `39,235` canonical link words from scratch alongside cross-verifying all `57` pure-kernel `Damped*` discharging shards (`4,941` embeddings, `6,245` shared dihedral gauge checkpoints, `10` `[5..9]^{5d}` roots, `439,558` leaves).

## Track B: First-Principles Lean 4 Kernel Audit (`SkepticalAudit.lean`, `TriTrieBench.lean`, & `lean4checker`)

Runs the Lean 4 kernel on `referee_kit/SkepticalAudit.lean` (including `SimpleGraph.IsPlanar.colorable_four`, `SimpleGraph.IsPlanar.of_isMinorOf`, `not_isPlanar_of_k5_minor`, `not_isPlanar_of_k33_minor`, `connected_sphericalMap_iff_planeMap_mapIso`, Heawood's $\mathbb{F}_3$ theorems in `SimpleEquivalences`, and choice-free `ConstructiveShowcase` theorems including `autoFourColor_valid`) and `referee_kit/TriTrieBench.lean` (one-sided `TriTrie` and top-down 3-way coupled `TriTrie × ChromTrie³` constructor benchmarks), parses the **complete, untruncated** `#print axioms` footprint of every milestone and top-level theorem (asserting **strictly `0` `native_decide` axioms**—at most `[propext, Classical.choice, Quot.sound]`), and optionally replays `UnconditionalFourColor` when `lean4checker` is installed:

```bash
zsh referee_kit/run_kernel_audit.sh
```

## Reproducible Container

```bash
docker build -f referee_kit/Dockerfile -t four-color-audit .
```
