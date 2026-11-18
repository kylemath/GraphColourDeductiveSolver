# Diagnosis of Tier A `XO=1` (`0.0358` = `3561/99599`) Failure at $d=7$ and $d=8$

## Summary of Question from Coordinator

> *"Why your Tier A XO=1 file (0.0358) fails at d=7 (2,590 rows) and d=8 (32 rows) on our checker. Tell us if you see a bug in it or in our reading."*

## Root Cause: Two Issues (1 Bug in Our Earlier `0.0358` File Generator + 1 Rule-Table Difference)

Your checker reading is **not** buggy. The failure of the earlier `0.035753372` (`3561/99599` $\approx 0.0358$) version of `sol_unified_a100_tierA_full2ball_xo1_buffered.json` exclusively at $d=7$ and $d=8$ was caused by a bug in our `FastSeparatorTables.coarse_tau_windows` helper when that earlier file was generated, compounded by the link-7 2-ball masks (`d7_w7` / `d8_w7`) when checking without `full2ball_extra_rules.json`.

### 1. The `role == "in"` Unpacking Bug in `FastSeparatorTables.coarse_tau_windows` (Why Only $d=7$ and $d=8$ Failed)

In `st21_check.py` (`RELAY_SPEC_s51`, lines 163–179), `xo_q(U, wm2, wm1, wi, wp1, wp2, sm2, sm1, s0, sp1)` assigns one of three roles (`"out"`, `"in"`, `"self"`) to a link vertex $w_i \ge 7$ relative to the hub degree class $U = \min(d, 9)$:

```python
if (U == 7 and wi == 8) or (U == 8 and wi == 7 and s0 < 7):
    role = "out"
elif (U == 7 and wi in (6, 7)) or (U == 8 and (wi == 6 or (wi == 7 and s0 == 7))) or (U == 9 and wi == 6):
    role = "in"
elif (U == 8 and wi == 8) or (U == 9 and wi in (7, 8)):
    role = "self"
```

When `xo_q` builds the 5-tuple side signatures `P_ = (ep, sp, fp, rp, gp)` and `M_ = (bm, pm, am, qm, cm)` from `side5(...)` and `side5m(...)`, it strips them down according to `role`:
- For `role == "out"`: `P_ = (ep, sp, fp)`, `M_ = (bm, pm, am)` (uses the coarse `side` middle components `sp = min(wi, 6)` and `pm = min(wi, 6)`).
- For `role == "in"`: `P_ = (ep, rp, fp)`, `M_ = (bm, qm, am)` (uses the unclipped components `rp` and `qm`, which can be `7` when `wi == 7`).
- For `role == "self"`: `P_ = (ep, sp, fp, rp, gp)`, `M_ = (bm, pm, am, qm, cm)`.

Notice when `role == "in"` is reached with `wi >= 7`:
- For $d \ge 9$ ($U = 9$), `role == "in"` requires `wi == 6`, which never happens at a `wi >= 7` outer-transfer position! Thus **`role == "in"` never occurs for any $d \ge 9$**.
- For $d = 7$ ($U = 7$), `role == "in"` occurs whenever `wi == 7`.
- For $d = 8$ ($U = 8$), `role == "in"` occurs whenever `wi == 7` and `s0 == 7`.

In our earlier `step2_cutting_plane.py` (when the `0.035753372` = `3561/99599` file was generated), `FastSeparatorTables.coarse_tau_windows` inverted coarse $\tau$ indices into 10-tuple windows `(U, wm2, wm1, wi, wp1, wp2, sm2, sm1, s0, sp1)` to populate `xo` keys and build the C++ separator tables (`sep_x_f2b_tierA.txt`). At line 346, under `role == "in"`, it mistakenly unpacked:
```python
# BUGGY (in earlier 0.0358 generator):
ep, sp, fp = P_
bm, pm, am = M_
```
instead of:
```python
# FIXED:
ep, rp, fp = P_
bm, qm, am = M_
```
Because `sp` and `pm` are clipped at `6` (`min(x, 6)`), any `role == "in"` window where `rp == 7` or `qm == 7` failed the filter `(ep, sp, fp) == (e1, s1, f1)` whenever the coarse $\tau$ had `s1 < 6` or `s2 < 6` paired with `rp == 7` or `qm == 7`. Consequently:
1. Those `role == "in"` fine `xo` keys were omitted from the exported `xo` dictionary in the `0.0358` JSON file (defaulting to `0.0` in `st21_check.py`) and omitted from the C++ separator's `x_worst_hat` table during cutting-plane separation.
2. Because `role == "in"` with `wi >= 7` exists **only at $d=7$ (`wi == 7`) and $d=8$ (`wi == 7, s0 == 7`)**, degrees $d = 9..17$ had zero violations, while $d=7$ and $d=8$ failed!

### 2. Why Your Checker Saw Specifically `2,590` Rows at $d=7$ and `32` Rows at $d=8$

- With the `full2ball_extra_rules.json` link-7 2-ball masks active (`d7_w7` and `d8_w7`), the `0.0358` file had **279** violated $(w, s)$ arrangements at $d=7$ (collapsing to 55 LP specs) and **28** violated $(w, s)$ arrangements at $d=8$ (collapsing to 6 LP specs).
- Without `full2ball_extra_rules.json` (i.e. using standard `st21_check.py` where only `w[i] == 6` positions receive 2-ball masks from `kill_U7.npy` / `kill_U9.npy`, while `w[i] == 7` positions do not use `d7_w7` / `d8_w7`), the number of violated $(w, s)$ arrangements on that file expands to **`2,590` rows at $d=7$ and `32` rows at $d=8$**.

### 3. Resolution in the Current `sol_unified_a100_tierA_full2ball_xo1_buffered.json`

Once we fixed `ep, rp, fp = P_; bm, qm, am = M_` in `FastSeparatorTables.coarse_tau_windows` and re-ran the full C++ `sep3r_l3q` cutting-plane loop to 0 violations across all $d=7..17$ (with `z = 0.0` and all `(U,V)=(9,9)` keys stripped), the Tier A `full2ball` `XO=1` bound converged to:
$$t^* = \frac{17}{409} \approx 0.041564792176$$
which matches the Tier A `full2ball` `XO=0` bound (`sol_unified_a100_tierA_full2ball_delta015_buffered.json`). Both files are included in `GCOct26/handoff/` with all `g, h >= 0`, exact `cons2` conservation over all $3^6 = 729$ `CV = (5, 6, 7)` class words, and 0 violations across $d=7..17$.
