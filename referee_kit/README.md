# Referee Verification Kit (`referee_kit/`)

This directory provides two independent, automated verification tracks for the deductive Lean 4 proof of the Four-Colour Theorem at frozen parameters $(C, R) = (586, 281)$.

## Track A: Zero-Dependency Python 3 Certificate Audit (~8 seconds)

Recomputes every finite combinatorial certificate in the proof from scratch using **100% Python 3 standard library** (`0` third-party packages, `0` precompiled binaries):

```bash
python3 referee_kit/verify_standalone.py
```

`verify_standalone.py` independently verifies:
1. **Cone Hygiene (`141` active `.lean` modules)**: Scans the entire active dependency cone from `UnconditionalFourColor.lean` and confirms `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `@[extern]`, and `0` `@[implemented_by]`.
2. **Single-Rule $K_3$ Prime-Tangle Synthesis (`74/74` atoms)**: Executes all `74` `K3Prog` programs seeded solely by `seedK3 = [[0, 1, 2]]`, verifies `15,567` canonical colorings across `52` distinct boundary spoke gadgets, and checks exact 1-to-1 graph-edge correspondence with `dict74Exec` (`0` mismatches).
3. **281-Rule Discharging Table & Karp 5-Gram Dominance (`3,125` directed transitions)**: Decodes `rules281Hex`, checks exact mirror-involution pairing across all `281` rules, verifies degree-16 and degree-17 $C^+$-word emptiness, and checks the 625-vertex zero potential across all `3,125` transitions ($\max c^+ = 1{,}512$, eliminating $d \ge 16$).
4. **Degree-5..15 Unavoidability & 586-Configuration Registry**: Verifies all `42,328` canonical link words (`25,496` direct immersions + `16,832` branch-and-bound leaves) and checks all `586` reducible configurations (`227` `D` + `309` `CF` + `50` `CM`).

## Track B: First-Principles Lean 4 Kernel Audit (`SkepticalAudit.lean`)

Runs the Lean 4 kernel (`leanprover/lean4:v4.35.0-rc3`) on `referee_kit/SkepticalAudit.lean` and parses the **complete, untruncated** `#print axioms` footprint of every top-level theorem:

```bash
zsh referee_kit/run_kernel_audit.sh
```

`SkepticalAudit.lean` verifies:
- Definitional identity `G.Colorable 4 = Nonempty (G →g (⊤ : SimpleGraph (Fin 4)))` (`rfl`) and explicit proper vertex-coloring extraction `∃ f : Fin n → Fin 4, ∀ u v, M.graph.Adj u v → f u ≠ f v`;
- Universe-polymorphic `[Fintype V]` transfer (`spherical_four_color_fintype`);
- Positive witnesses (`PlaneMap.tetrahedron` on $K_4$ and 5-regular `Icosahedron.sphericalMap` on `Fin 12` with `30` edges) and negative non-planarity exclusion ($K_5$ cannot inhabit `SphericalMap 5`, and an explicit genus-1 toroidal rotation system on $K_5$ with $V=5, E=10, F=5$ fails `.Fills`);
- Pure-kernel (`0` `native_decide`) theorems `kernel_karp_3125_ok` and `kernel_all74_k3progs_cover_atom_graphs`;
- Untruncated `#print axioms` verification confirming `0` `sorryAx`, `0` custom axioms, and deductive inclusion of `K3SynthDict74.seedK3_synthesizes_valid_dict74` inside `sphericalMap_four_color`.

## Reproducible Container

```bash
docker build -f referee_kit/Dockerfile -t four-color-audit .
```
