# Companion Manuscripts & Pure-Kernel Lean 4 Portfolio Index

> **Snapshot:** `13 Dec 2026` — All `6` companion manuscripts compile cleanly with **`0` `[pending]`**, **`0` body `itemize`/`enumerate` lists**, and **`0` undefined references/citations** (audited by [`audit_human_interpretability.py`](../audit_human_interpretability.py), `EXIT 0`).
>
> *Note:* The root-level `Papers/` directory is an obsolete Nov 24 archive — **all active papers live here** (`NewIdeas/active_spine/manuscripts/`).

---

## The Six Companion Papers

| # | Folder & Compiled PDF | Focus & Headline Verified Theorems | Lean 4 / Exact-`ℤ` Verification | Status |
| :---: | :--- | :--- | :--- | :--- |
| **1** | [`paper1_584_lean4/`](paper1_584_lean4/)<br>[`paper1_584_lean4.pdf`](paper1_584_lean4/paper1_584_lean4.pdf) | **Strictly `584`-Config Pure-RSST Lean 4 4CT** (`49` below RSST's `633`, `0` custom configs), bundled **`583`** champion (`50` below RSST), & `288`-sphere `I6C` packing lower bounds ($N^* \ge 11$). | [`Main584.lean`](../route2_sub586_extremal/sub584_bundle/lean584/Main584.lean) (`6/6` zero-trust gates via `run_584_kernel_audit.py`), `verify_sub584_record.py`, `verify_i6c_lower_bound_v2.py` | **Submission-Ready** |
| **2** | [`paper2_g132_zero_kempe_wall/`](paper2_g132_zero_kempe_wall/)<br>[`paper2_g132_zero_kempe_wall.pdf`](paper2_g132_zero_kempe_wall/paper2_g132_zero_kempe_wall.pdf) | **Sharp Degree-14 Static Zero-Kempe Impossibility Wall** on `G132` (`15^12 5^120`) + universal `24/24` IPR fullerene 2-ball & `[15; 5^{15}]` hub-crown phase transitions. | Promoted [`FourColor/ZeroKempe/`](../../../FourColor/ZeroKempe/) (`7` modules, `51` theorems, `run_kernel_audit.sh` `EXIT 0`) + `verify_ipr_and_crown_phase_transitions.py` | **Submission-Ready** |
| **3** | [`paper3_steinberger_r14/`](paper3_steinberger_r14/)<br>[`paper3_steinberger_r14.pdf`](paper3_steinberger_r14/paper3_steinberger_r14.pdf) (`10 pp.`) | **Contraction-Free (`0`-C) $r \le 14$ 4CT Architecture:** exact `{5,6,7}` unavoidability (`1,821` MILP-optimal configs), sharp $r = 13 \to 14$ transition, `464`-tile pure-edge Farkas wall, `147,663`-tile clamped $I$, unconditional $d \ge 10$ closure, `53` exact-$\mathbb{Z}$ free-`al` DW EPs (`z_pure = 0.0`), & PAICE/Vulcan stress-test of the $3^{10}\text{--}3^{16}$ two-ring fan barrier (`1,957` open on $d = 5\text{--}9$). | [`SteinbergerAllDegSpine.lean`](../route3_steinberger_r14/all_degree_r14/lean_steinberger_r14/SteinbergerAllDegSpine.lean) (`23` theorems, `verify_lean_steinberger_spine.py`) + exact-`ℤ` verifiers (`verify_steinberger_567_r14_exact_int.py`, `verify_vulcan_dw_eps_exact_int.py`) | **Submission-Ready** *(open algorithmic sequel: cyclic 2-ring DP `1,957 → 0`)* |
| **4** | [`paper4_tait_moduli_and_quantum_snark/`](paper4_tait_moduli_and_quantum_snark/)<br>[`paper4_tait_moduli_and_quantum_snark.pdf`](paper4_tait_moduli_and_quantum_snark/paper4_tait_moduli_and_quantum_snark.pdf) (`17 pp.`) | **Unitary Tait Moduli & Quantum-Colorable Snark $S_{70}$:** universal $C_p$ Euler localization, complete chiral classification $\mathcal{M}_{\mathbb{C}}(\mathrm{Dodec}) \cong \mathrm{Fl}(\mathbb{C}^3)^{\sqcup 10} \sqcup \mathrm{PU}(3)^{\sqcup 2}$ refuting Zhuang's conjecture, & girth-5 snark $S_{70}$ ($\xi_{\mathbb{R}} = \chi_q = 3 < 4$). | `2` zero-import Lean 4 modules (`18` headline thms): [`ZhuangDodecahedronDisproof.lean`](../definition_hunt/ZhuangDodecahedronDisproof.lean) + [`QuantumSnarkS70.lean`](../definition_hunt/QuantumSnarkS70.lean) (`verify_paper4_lean_axioms.py`) | **Submission-Ready** |
| **5** | [`paper5_barnatan_sln_bernstein/`](paper5_barnatan_sln_bernstein/)<br>[`paper5_barnatan_sln_bernstein.pdf`](paper5_barnatan_sln_bernstein/paper5_barnatan_sln_bernstein.pdf) (`20 pp.`) | **Bar-Natan $\mathfrak{sl}(N)$ Bernstein Excess & $\mathfrak{so}(N)$ vs. $\mathfrak{sp}(2+u)$:** unconditional $b_1(G) \ge 18 > 0$, `Tube4` $24 \times 24$ all-$m$ positivity & BKW limit at $N = 2^-$, Stiefel–Whitney $w_1$ breakdown of $\widehat{W}_{\mathfrak{so}(N)}$ on $J_{84}^*$, & symplectic $\mathfrak{sp}(2+u)$ Taylor positivity (`2,973` graphs). | `1` zero-import Lean 4 module (`10` headline thms): [`BarNatanSlNBernstein.lean`](../definition_hunt/BarNatanSlNBernstein.lean) (`verify_paper5_lean_axioms.py`) | **Submission-Ready** |
| **6** | [`paper6_sp2u_hilbert_positivity/`](paper6_sp2u_hilbert_positivity/)<br>[`paper6_sp2u_hilbert_positivity.pdf`](paper6_sp2u_hilbert_positivity/paper6_sp2u_hilbert_positivity.pdf) | **Symplectic Reflection Positivity, $k^* = 6$ Threshold, All-$[0,\infty)$ $C_6$ Cross-Pairings, $\mathbb{R}^{130}$ 36-Op Tait Cone, & `I6C` Genus-2/3 Charging:** $S_4/S_5$ positivity ($k \le 5$), constant `130 = 115 + 15` Pfaffian splitting, `185.9M`-tangle Vulcan audit, $k = 8$ (`6,202`-dim) Wallach staircase, unconditional `I6C` $b_2 \ge 228 > 0$, all-$[0,\infty)$ non-commuting $C_6$ cross-pairings, `96`-ray $\mathbb{R}^{130}$ 36-op Tait cone, & universal 130D no-go theorems. | `7` zero-import Lean 4 modules (`79` headline / `398` total thms): `SymplecticHilbertPositivity`, `UnconditionalI6CB2AndFanoE6`, `K6SchurPfaffianSplitting`, `K6ForwardConePositivity`, `K6CrossPairingPositivity`, `K6BrauerSynthesisAnd130dNoGo`, `K6SubUnitaryCrossAndR130Tait` | **Submission-Ready** *(open frontier: Conjecture 8.2 on $\mathbb{R}^{130}$ $u \in (0,2)$ & $k \ge 7$)* |

---

## Zero-Import Pure-Kernel Lean 4 Summary (Papers 4–6)

Audited end-to-end by `python3 NewIdeas/active_spine/audit_human_interpretability.py` (`EXIT 0`):
- **`10` standalone zero-import Lean 4 modules** (`0` `import`s, `0 sorry`, `0 native_decide`, `0` custom axioms).
- **`107` headline theorems / `426` total `theorem` declarations** across `10,616` LOC (`24.9` LOC/theorem average; every module `<= 1,500` LOC).
- Plus **`2` additional zero-import Lean 4 modules** in the isolated Erdős coloring package ([`erdos_coloring_frontiers/README.md`](../erdos_coloring_frontiers/README.md)): `SteinerProblem15AllK.lean` (`10` thms) and `PropBLowerM6Ge65.lean`.

## Master Verification Command

```bash
# Run all 14 frontier verification suites (584/585/586, Route 3, Route 4, Papers 4-6 Lean, & Interpretability Gate)
zsh NewIdeas/active_spine/verify_all_frontiers.sh

# Fast 2-second interpretability & anti-bloat gate
python3 NewIdeas/active_spine/audit_human_interpretability.py
```
