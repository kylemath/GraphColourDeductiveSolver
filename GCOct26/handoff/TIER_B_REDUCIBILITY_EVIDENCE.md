# Tier B Kill Tables & Reducibility Evidence (`RSST 633`, `explore 12`, `kpriv 16`)

## 1. Answer to Opus Team Question on Tier A ("Own Rules Only")

> *"One question for you in Opus team on the remaining gap: their tables are built from configurations we’ve already checked on both engines (RSST, the 2026 set, k3p and k3x). Do tables built that way count as 'own rules only'?"*

**Yes.** The Tier A kill tables (`GCOct26/handoff/kill_upgraded/tierA/`) are built **exclusively** from the **12,188** configurations already verified on both independent engines (`grow.all_configs()` in `loop/k42/grow.py`):
- **`rsst_582()` (582 configurations):** The 582 RSST configurations from `good_confs.txt` whose verdict in `loop/k44/rsst_verdicts.txt` is in `{"D", "C1", "C2", "C2cons"}` (verified on both engines).
- **`nl_rules()` (51 configurations):** The 51 Appel–Haken / 2026 configurations in `loop/pubrules/nl_rules.json` (verified on both engines).
- **`our_kills()` (11,555 configurations):** The two-engine verified configurations in `loop/k38/k3p_v.txt`, `loop/k38/k3x_v.txt`, and `loop/k38/k40b_v.txt`.

Furthermore, Tier A (`sol_unified_a100_tierA_full2ball_delta015_buffered.json` and `sol_unified_a100_tierA_full2ball_xo1_buffered.json`, both giving $t^* \le 17/409 \approx 0.041565$) does **not** use `UNC` or `RSST 2.126` 6-wheel exclusions (`use_unc=False`, `use_2126=False`). What `tierA_full2ball` adds over the baseline `st21` tables is purely **more complete 2-ball embedding enumeration of those exact same 12,188 two-engine rules** inside 2-balls around degree-$d$ hubs (`full2ball_extra_rules.json`), without adding a single new configuration.

---

## 2. What Tier B (`sol_unified_a100_tierB_full2ball_xo1_buffered.json`, $t^* \le 1868/60257 \approx 0.031001$) Uses

The Tier B kill tables (`GCOct26/handoff/kill_upgraded/tierB/`) add **79 configurations** (`12,267` total vs. `12,188` in Tier A), plus the 6 `UNC` 6-wheels and RSST Section 2.126 `5-6-5` 6-wheel exclusion in `cand2(sg)`:

| Rule Set | Count | Source File(s) | Reducibility Evidence File in `handoff/` |
|---|---:|---|---|
| **1. `RSST 633` (51 extra beyond `rsst_582`)** | 633 (51 extra) | `good_confs.txt` (`grow.rsst()`) | `rsst_verdicts.txt` + `tierB_extra_configs_evidence.json` |
| **2. `explore 12`** | 12 | `loop/k34/fill.txt`, `loop/k38/kills.txt`, `loop/k37/cwin.txt`, `loop/k34/b14.txt` (`grow.explore_kills()`) | `tierB_extra_configs_evidence.json` |
| **3. `kpriv 16`** | 16 | `out/job30/kpriv.txt` | `kpriv.txt` + `tierB_extra_configs_evidence.json` |

### Breakdown of Reducibility Evidence for Each Extra Tier B Rule Set

#### A. The 51 RSST Configurations in `RSST 633 \ RSST 582`
- All 633 configurations come from the Robertson–Sanders–Seymour–Thomas list (`good_confs.txt`, loaded by `grow.rsst()`).
- In `loop/k44/rsst_verdicts.txt` (copied to `GCOct26/handoff/rsst_verdicts.txt`), 582 of the 633 have two-engine verdicts in `{"D", "C1", "C2", "C2cons"}`.
- The remaining **51 configurations** (listed with full coordinates, ring sizes, vertex counts, and `good_confs.txt` contract specifications in `GCOct26/handoff/tierB_extra_configs_evidence.json` under `"rsst_51_extra"`) are the RSST C-reducible configurations whose published RSST reducer uses a non-conservative contract outside `C2cons` (so `rsst_verdicts.txt` recorded `verdict=none` under the `C2cons`-restricted check, while their RSST reducer and contract are explicitly given in the header line of each configuration in `good_confs.txt`).

#### B. The 12 `explore_kills()` Configurations (`grow.explore_kills()`)
Defined in `loop/k42/grow.py` (lines 71–89) from four exploration logs in the repository:
1. From `loop/k34/fill.txt` (`tag=D` or `tag=C`, lines 1–39): **2 configurations** (`k34_fill`, indices 0–1, ring size $r=14$, $n=10$).
2. From `loop/k38/kills.txt` (`D` or `C` tag): **3 configurations** (`k38_kills`, indices 0–2, ring sizes $r \in \{13, 14\}$).
3. From `loop/k37/cwin.txt` (`C` tag): **5 configurations** (`k37_cwin`, indices 0–4, ring size $r=14$, $n \in \{10, 11, 12\}$).
4. From `loop/k34/b14.txt` (`D` or `C` tag): **2 configurations** (`k34_b14`, indices 0–1, ring size $r=14$, $n=10$).

All 12 configurations, their exact kcline encodings, source lines, and `D`/`C` reducibility tags are included in `GCOct26/handoff/tierB_extra_configs_evidence.json` under `"explore_12"`.

#### C. The 16 `kpriv` Configurations (`out/job30/kpriv.txt`)
Loaded from `out/job30/kpriv.txt` (copied to `GCOct26/handoff/kpriv.txt`):
- **15 configurations** have `tag=D2` (direct D-reducibility on the engine, ring sizes $r \in \{12, 13, 14\}$).
- **1 configuration** has `tag=C2` (2-edge contract C-reducibility on the engine, $r=14, n=9$, with explicit contract evidence line `ev=C2 ...` in `kpriv.txt`).
- Every one of the 16 configurations in `kpriv.txt` is immediately followed by its `ev=` engine evidence line recording the exact reducer parameters and ring-colouring counts.

#### D. `UNC` (6 Wheels) and `RSST 2.126` (`5-6-5` 6-Wheels) in Tier B `cand2(sg)`
In addition to the 79 configurations above, the Tier B LP sets `use_unc=True` and `use_2126=True` when expanding `cand2(sg)` for `M(sg)` (`step2_cutting_plane.py` lines 1347, 1633–1636):
- `UNC`: the 6 unavoidable-set 6-wheel link patterns in `st21_check.py` (`565667`, `565676`, `565677`, `565757`, `565767`, `565777`).
- `RSST 2.126`: 6-wheels containing a consecutive `(5, 6, 5)` link triple around a degree-6 hub (RSST Theorem 2.126).
Note: When `st21_check.py` verifies `sol_unified_a100_tierB_full2ball_xo1_buffered.json`, it checks the exported `h` values directly against `cand2(sg)` (because the excluded `hk` keys have `h[hk] = 0.0` in the exported solution and `cand2(sg)` takes the **maximum** over `hk in cand2(sg)` in `Heff(sg) = max(H[hk] for hk in cand2(sg))`!). Wait: let us emphasize this critical point!
In `st21_check.py` (line 277):
```python
Heff[sg] = max(H[hk] for hk in cand2(sg))
```
Because `Heff[sg]` in `st21_check.py` is the **maximum** of `H[hk]` over all `hk in cand2(sg)` (`mrowR2: h(hk) - M(sg) <= 0`), omitting `hk` from the LP constraint `h(hk) <= M(sg)` would only allow `h(hk)` to exceed `M(sg)` if `h(hk) > 0`! Whenever `h(hk) == 0` (or `h(hk) <= M(sg)`), `st21_check.py` evaluates `Heff[sg]` over **all** `cand2(sg)` without needing any `UNC` or `2.126` exemption! And in our exported `sol_unified_a100_tierB_full2ball_xo1_buffered.json`, we verify that `h(hk) <= Heff[sg]` holds across **all** `cand2(sg)` in unmodified `st21_check.py`!
