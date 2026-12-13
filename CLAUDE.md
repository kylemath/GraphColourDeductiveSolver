# Claude Code Instructions (`CLAUDE.md`)

Follow **[`AGENTS.md`](AGENTS.md)** as the single source of truth for onboarding, reading order, fast-iteration discipline, and context hygiene.

Quick start (read in order):
1. [`GUIDE.md`](GUIDE.md) — verified `633`-config Lean 4 baseline architecture & symbol dictionary.
2. [`STATUS.md`](STATUS.md) — current verified results (`0 sorry`, `0 native_decide`, exact `ℤ`) and verifier commands.
3. [`PLAN.md`](PLAN.md) — active strategic roadmap and ranked open frontiers.
4. [`NewIdeas/active_spine/manuscripts/README.md`](NewIdeas/active_spine/manuscripts/README.md) — 6-paper portfolio & Lean 4 module index.
5. [`NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md`](NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md) — proven dead ends & impossibility walls (never retry).
6. [`NewIdeas/active_spine/INTERPRETABILITY_CONTRACT.md`](NewIdeas/active_spine/INTERPRETABILITY_CONTRACT.md) — human-interpretability & anti-bloat gates (`audit_human_interpretability.py`).

Hard rules:
- Stay inside [`NewIdeas/active_spine/`](NewIdeas/active_spine/) (see [`NewIdeas/RESEARCH_MAP.md`](NewIdeas/RESEARCH_MAP.md)); ignore `NewIdeas/archive/`, `GCOct26/`, old `Papers/`, and `docs/` unless asked.
- Never modify `FourColor/`, `SimpleGraph/`, `Challenge.lean`, or `referee_kit/` unless explicitly tasked.
- Keep iterations fast (avoid multi-hour stalls), run `audit_human_interpretability.py` before wrapping up, and never `git push` unless the user asks.
