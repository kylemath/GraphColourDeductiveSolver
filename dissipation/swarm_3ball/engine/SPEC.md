# Window3Ball Specification (`PARTS3B` & `fast_compress_3b`)

## 1. Rule Format (`PARTS3B`)
`fast_compress_3b` accepts both legacy 2-ball `PARTS` files and native 3-ball `PARTS3B` files:

```text
SCALE <M>
PARTS3B <nparts>
<tag> <n_u> <n_v> <weight> [n_u subs for u] [n_v subs for v]
```

- `M > 0`: integer charge scale (initial charge `M * (6 - d)`).
- `n_u` in `{5, 6, 7, 8}`: degree of sender `u`. `subs_u` has length `n_u`, anchored so `subs_u[2]` is the receiver `v`.
- `n_v` in `{0, 5, 6, 7, 8}`:
  - `n_v == 0`: 2-ball rule (`subs_v` omitted; `v` can have any degree in `subs_u[2].sp`, including `9+`).
  - `n_v in {5, 6, 7, 8}`: 3-ball edge-coupled rule (`subs_v` has length `n_v`, anchored so `subs_v[0]` is the sender `u`).
  - Consistency: `subs_u[2].sp` must contain `n_v`, and `subs_v[0].sp` must contain `n_u`.
- Each `sub` is `sp_lo sp_hi hat_lo hat_hi nf [f_lo f_hi ...]`, with `5 <= lo <= hi <= 9` (`9` means `>= 9`), and if `nf > 0` then `sp_lo == sp_hi in {6,7,8}` and `nf == sp_lo - 5`.
- `weight != 0`: `> 0` pushes `weight` from `u` to `v`; `< 0` retains `|weight|` (anti-rule).

## 2. Mirror Involution
When `--allow-chiral` is NOT passed (default), `parts` must be weighted mirror-closed under the edge reflection `(u, v)`:
- `mirror_u(subs_u)[k] = (subs_u[(4-k)%n_u].sp, subs_u[(5-k)%n_u].hat, reversed(subs_u[(4-k)%n_u].fans))`
- `mirror_v(subs_v)[k] = (subs_v[(-k)%n_v].sp, subs_v[(1-k)%n_v].hat, reversed(subs_v[(-k)%n_v].fans))`
If `--allow-chiral` is passed, mirror-closure is not required and cyclic (instead of dihedral) canonicalization is used for link words.

## 3. Window3Ball Variable Encoding & Soundness
For center `0` of degree `d` and link `link[0..d-1]`:
- `0`: center `0` (`dec`, `min(d, 9)`)
- `1..d`: `w_i = 1+i` (`dec`, `link[i]`)
- `1+d..2d`: `s_i = 1+d+i` (`var`, `100+i`)
- `1+2d..1+5d-1`: private 2-ring `p_{i,j}` (`var`, `200+3i+(j-1)`)
- `t(r)` for `r` at index `m` in `R2(0)`: shared outer 3-ring neighbor across `(r, nxt(r))` (`var`, `300+m`)
- `f_{r,q}` (`q=0..2`): middle outer 3-ring neighbors of `r` (`var`, `400+3m+q`)

Every rule on `0 -> w_i` or `w_i -> 0` only inspects `B_2(0) \cup B_2(w_i)`, so `open == false` ALWAYS: mutually exclusive conditions on `B_2(w_i) \setminus B_2(0)` are branched in `PreparedDFS` (`300+m`, `400+3m+q`) and never overcount.

## 4. Binary & CLI
Binary: `/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b`
Flags:
`--pool <path> --rules <path> --active <path> --mode <sep|profile|degs|cert> [--degs D1,D2] [--k-thin K] [--threads T] [--out <path>] [--allow-chiral]`
Exit codes: `0` pass (`violated=0`), `1` violated leaves found, `3` Karp `tail_d0 > 30`, `4` not weighted mirror-closed (without `--allow-chiral`).
