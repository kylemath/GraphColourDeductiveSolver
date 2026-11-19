# Referee Verification Kit (`referee_kit/`)

This directory provides two independent, automated verification tracks for the deductive Lean 4 proof of the Four-Colour Theorem at $(C, R) = (633, 66)$ (`35` mirror-paired positive schemas at `scale = 10`).

## Track A: Zero-Dependency Python 3 First-Principles Generator & Audit

By default (`--from-scratch`), `verify_standalone.py` and `generate_from_first_principles.py` regenerate all finite combinatorial certificates from scratch using **100% Python 3 standard library** (`0` third-party packages, `0` precompiled binaries):

```bash
# Default mode: full first-principles generation (used for paper reporting & referee verification)
python3 referee_kit/verify_standalone.py

# Fast cached mode: replay pre-generated witness tables after first generation
python3 referee_kit/verify_standalone.py --use-cached

# Standalone generator CLI (optional --emit-shards writes CertD05..14.lean)
python3 referee_kit/generate_from_first_principles.py
```

`verify_standalone.py` independently verifies:
1. **Cone Hygiene & 1-Module Classical Cut (`101` active `.lean` modules, `46,359` LOC)**: Confirms `0` `sorry`, `0` custom `axiom`, `0` `unsafe`, `0` `@[extern]`, `0` `MinimalCounterexample`, `0` hex obfuscation in `DischargingData586.lean` / `RotSpecs586.lean`, and verifies that `ClassicalPlanarInterface.lean` is a strict 1-module vertex cut separating the `2,824`-LOC novel proof core from the `18,035`-LOC classical planar-graph library.
2. **First-Principles $K_3$ Prime-Tangle Compilation & Synthesis (`79/79` atoms)**: Compiles `K3Prog` triangle programs directly from raw atom subgraphs by triangle-ear peeling + 2-triangle `spokeGadget`, evaluates all `79` programs from `seedK3 = [(w,2),(v,1),(u,0)]`, and verifies `0` mismatches across all `17,620` canonical entries.
3. **`35`-Schema Discharging Table & Closed-Form 3-Gram Tail**: Parses the `35` human-readable schemas (`schemas35`), expands them into `66` mirror-paired positive rules at `scale = 10` (`w ∈ {1, 2}`), and verifies the closed-form 3-gram ceiling `cpVal ≤ 6` (eliminating all $d \ge 15$ via $10(6 - d) + 6d = 60 - 4d \le 0$).
4. **Degree-5..14 Unavoidability & `633`-Configuration Registry**: Discovers 2-ball configuration embeddings from `rsst633Configs` by cyclic rotation propagation (`find_2ball_embs`), closes all `39,235` canonical link words (`25,823` zero-witness + `13,412` 2-ball B&B words), and checks all `633` RSST configurations (`249 D + 333 CF + 51 CM`).

## Track B: First-Principles Lean 4 Kernel Audit (`SkepticalAudit.lean`)

Runs the Lean 4 kernel on `referee_kit/SkepticalAudit.lean` and parses the **complete, untruncated** `#print axioms` footprint of every milestone and top-level theorem:

```bash
zsh referee_kit/run_kernel_audit.sh
```

Inside Lean (`DischargingPure.lean`), `def useHardcodedShardCerts : Bool := true` uses the pre-generated shards (`CertD05..14`) for fast incremental rebuilds after first generation, while setting `useHardcodedShardCerts := false` routes Lean's own verifier directly through `find2BallEmbsPure`.

## Reproducible Container

```bash
docker build -f referee_kit/Dockerfile -t four-color-audit .
```
