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
1. **Cone Hygiene & 1-Module Classical Cut (`104` active `.lean` modules, `52,209` LOC)**: Confirms `0` `sorry`, `0` `partial`, `0` custom `axiom`, `0` `unsafe`, `0` `@[extern]`, `0` `MinimalCounterexample`, `0` hex obfuscation in `DischargingData633.lean` / `RotSpecs633.lean`, and verifies that `ClassicalPlanarInterface.lean` is a strict 1-module vertex cut separating Layer 4's `22,434`-LOC deductive proof architecture (`7,446` LOC top-level specs/algebra + `14,988` LOC soundness bridges; `0` `native_decide`) and `11,646` LOC of certificate data from the `18,129`-LOC classical planar-graph library (`0` `native_decide`).
2. **First-Principles $K_3$ Prime-Tangle Compilation & Synthesis (`79/79` atoms)**: Compiles `K3Prog` triangle programs directly from raw atom subgraphs by triangle-ear peeling + 2-triangle `spokeGadget`, evaluates all `79` programs from `seedK3 = [(w,2),(v,1),(u,0)]`, and verifies `0` mismatches and `0` post-forget vertex reuses across all `17,620` canonical entries.
3. **`35`-Schema Discharging Table & Exact 3-Gram Max-SAT**: Parses the `35` human-readable schemas (`schemas35`), expands them into `66` mirror-paired positive rules at `scale = 10` (`w ∈ {1, 2}`), and verifies both exact sector-2 max-SAT and the closed-form 3-gram ceiling `cpVal ≤ 6` (eliminating all $d \ge 15$ via $10(6 - d) + 6d = 60 - 4d \le 0$).
4. **Degree-5..14 Unavoidability & Full `633`-Configuration Verification**: Verifies the exact `rsst633Configs ↔ cf_0..632` rotation bijection, sixth-turn Euler identity, gluing words, `CF`/`CM` contraction safety, and Kempe closure across all `633` RSST configurations (`249 D + 333 CF + 51 CM`), and closes all `39,235` canonical link words (`25,823` zero-witness + `13,412` 2-ball B&B words, decoding `CertD05..14.lean` hex tables in default mode as well).

## Track B: First-Principles Lean 4 Kernel Audit (`SkepticalAudit.lean` & `TriTrieBench.lean`)

Runs the Lean 4 kernel on `referee_kit/SkepticalAudit.lean` and `referee_kit/TriTrieBench.lean`, parsing the **complete, untruncated** `#print axioms` footprint of every milestone and top-level theorem:

```bash
zsh referee_kit/run_kernel_audit.sh
```

Inside Lean (`DischargingPure.lean`), `def useHardcodedShardCerts : Bool := true` uses the pre-generated shards (`CertD05..14`) for fast incremental rebuilds after first generation, while setting `useHardcodedShardCerts := false` routes Lean's own verifier directly through `find2BallEmbsPure`.

## Reproducible Container

```bash
docker build -f referee_kit/Dockerfile -t four-color-audit .
```
