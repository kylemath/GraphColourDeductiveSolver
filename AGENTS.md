# Agent Onboarding & Reading Order (`AGENTS.md`)

This repository contains (1) a **complete, unconditionally verified Lean 4 proof of the Four-Colour Theorem** (`FourColor/` + `SimpleGraph/`, `633` RSST configs, `0 sorry`, `0 native_decide`) and (2) an **active simplification program** (`NewIdeas/active_spine/`) aimed at eliminating computer checks and producing human-interpretable proofs.

## Mandatory Reading Funnel (Macro → Narrow)

Always read in this exact order before exploring code or proposing a strategy:

1. **Macro — Verified Baseline (`2 min`):** [`GUIDE.md`](GUIDE.md) (theorem statement, 4-layer architecture, and symbol dictionary; `README.md` for full overview).
2. **Current Status — Open Challenges (`2 min`):** [`STATUS.md`](STATUS.md) (what is proved vs. the **3 exact remaining challenges**).
3. **Proven Dead Ends — Do Not Retry (`2 min`):** [`NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md`](NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md).
4. **Targeted Code Only:** Open only the relevant folder under [`NewIdeas/active_spine/`](NewIdeas/active_spine/) (see [`NewIdeas/RESEARCH_MAP.md`](NewIdeas/RESEARCH_MAP.md)).

## Context Hygiene Rules

- **Do NOT read or scan** `NewIdeas/archive/`, `GCOct26/`, `Papers/`, or `docs/` unless the user explicitly asks for historical data, paper LaTeX, or web assets.
- **Do NOT modify** tracked baseline proof files in `FourColor/`, `SimpleGraph/`, `Challenge.lean`, or `referee_kit/` unless explicitly tasked with modifying the baseline proof.
- **Keep new research isolated** inside the appropriate subfolder of `NewIdeas/active_spine/`.
- **Lean kernel checking:** You may run `lean` / `lake env lean <file.lean>` directly to kernel-typecheck Lean 4 modules.
- **Methodological principle:** The end goal is **human interpretability and eliminating computerized checks** (not opaque codec compression). Low-dimensional compression followed by mathematical re-abstraction into human-readable proofs is encouraged; bit-parallel / binary representations are welcome to speed up verification during search.
- **Never** use BFS depth truncation for UNSAT claims. Do not push to `origin` unless the user asks.
