#!/usr/bin/env python3
"""
Step 3A (strictly isolated in paper3_final_closure/):
  1. Generate all canonical `crown12_9BB` (a >= 9 clamped, b,c in {5,6,7}, p,q,r in {5,6,7,8+}, t1..t4 in {5,6+})
     and `crown12_BBB` (a,b,c in {5,6,7}, >=2 of {p,q,r} are 8+, t0..t5 in {5,6+}),
     and match them with 100%-sound C++ `crown12_extra_matcher` against `unified_pured_r14_bank_alldeg.txt`.
  2. Unit-test exact cyclic orientation & vertex-sum == face-sum conservation (0.00e+00 error!)
     for BOTH `crown12_9BB` and `crown12_BBB` on the real 642-vertex mixed sphere `G_mix`!
  3. Test `tier<=1 + H23` and `tier<=2 + H23` (ZERO `tier 3` `bb_hat567`!) + `crown12(8BB + 9BB + BBB)`
     on the 2,383-shell `T3` barrier (with ALL 25,395 `d = 8` words locked AND `f(9+) == 0` identically!).
"""
from __future__ import annotations

from collections import Counter, defaultdict
import itertools
import json
from pathlib import Path
import subprocess
import sys
import time
import warnings
import numpy as np

warnings.filterwarnings("ignore", category=RuntimeWarning)
warnings.filterwarnings("ignore", message=".*Unrecognized options.*")
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
P3 = OUT / "paper3_final_closure"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP), str(P3)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import test_HB_rsst8_bridge as br
import verify_steinberger_all_deg_r14_exact_int as vs_mix
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import (
    build_airtight_hb_basis_bb_hat567_h23,
    build_exact_5g_h23_coupling,
    exact_seam_terms_for_word,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
SCALE_FIN = 720_720
CAP_5G = 0.59992


# --- Exact corner key canonicalizers ---
def canon_9bb_corner(d: int, adj_b: int, w_opp: int, w_9: int, t_opp: int, t_9: int) -> tuple[int, ...]:
    """
    Corner key for a B-vertex `u` (deg d in {5,6,7}) on a (9+, B, B) face `(a >= 9, u, v)`!
    Because `a >= 9` and `v in {5,6,7}` are distinguishable (one is 9+, one is <= 7), the corner has a
    canonical chiral-invariant orientation: always list `(d, v, w_opp, w_9, t_opp, t_9)` where:
      - `v = adj_b` in {5, 6, 7} is the other B-vertex of the face,
      - `w_opp` in {5,6,7,8} is the wing across edge `(u, v)` (`q`),
      - `w_9` in {5,6,7,8} is the wing across edge `(u, a)` (`p` for b, `r` for c),
      - `t_opp` in {5,6} is the outer flank adjacent to `w_opp` (`t2` for b, `t3` for c),
      - `t_9` in {5,6} is the outer flank adjacent to `w_9` (`t1` for b, `t4` for c).
    Note: for `d == 5`, `t_opp == t_9` is the SAME vertex (5th neighbor of `u`)!
    Invariance under global reflection of the face `(a, b, c) <-> (a, c, b)`:
      - At `b` in `(a,b,c)`: CCW around `b` is `... -> t2 -> q -> c -> a -> p -> t1 -> ...`
        (Wait: check! Around `a`: `p -> b -> c -> r`. Around `b`: `a` is followed CCW by `p`, preceded by `c`,
         Wait: check exact CCW from `test_crown12_8BB_on_T3.py` lines 160-173!!)
      Let's verify against G_mix EXACTLY:
        Around `a`: `t0 -> p -> b -> c -> r -> t5`
        `next_ccw(b, a) == p`, `prev_ccw(b, c) == q`, `t1 = next_ccw(b, p)`, `t2 = prev_ccw(b, q)`.
        So CCW around `b` is: `... -> t2 -> q -> c -> a -> p -> t1 -> ...`!
        And around `c`: `next_ccw(c, b) == q`, `prev_ccw(c, a) == r`, `t3 = next_ccw(c, q)`, `t4 = prev_ccw(c, r)`.
        So CCW around `c` is: `... -> t4 -> r -> a -> b -> q -> t3 -> ...`!
      Under reflection `(a, b, c) <-> (a, c, b)`, `b` and `c` swap, `p <-> r`, `t1 <-> t4`, `t2 <-> t3`, `q <-> q`:
        - `b`'s key `(b, c, q, p, t2, t1)` maps to `c`'s key `(c, b, q, r, t3, t4)`!
      100% CHIRAL-INVARIANT!!
    """
    return (
        d, adj_b,
        8 if w_opp >= 8 else w_opp,
        8 if w_9 >= 8 else w_9,
        6 if t_opp >= 6 else t_opp,
        6 if t_9 >= 6 else t_9,
    )


def corner_9bb_ids_for_word(d: int, lk: list[int], k9_id: dict[tuple[int, ...], int]) -> Counter[int]:
    """Extract all (9+, B, B) face corners incident to B-vertex u of deg d in {5,6,7} with CCW link `lk`."""
    cnt: Counter[int] = Counter()
    if d < 5 or d > 7:
        return cnt
    for j in range(d):
        # Face is (u, lk[j], lk[(j+1)%d]) in CCW order around u!
        # Case 1: lk[j] >= 9 and lk[(j+1)%d] <= 7 -> face is (a=lk[j], c=u, b=lk[(j+1)%d])!
        #   CCW around u: ... -> t4=lk[j-2] -> r=lk[j-1] -> a=lk[j] -> b=lk[j+1] -> q=lk[j+2] -> t3=lk[j+3] -> ...
        #   So w_9 = lk[j-1], t_9 = lk[j-2], v = lk[j+1], w_opp = lk[j+2], t_opp = lk[j+3]!
        v1 = lk[j]
        v2 = lk[(j + 1) % d]
        if v1 >= 9 and v2 <= 7:
            k = canon_9bb_corner(d, v2, lk[(j + 2) % d], lk[(j - 1) % d], lk[(j + 3) % d], lk[(j - 2) % d])
            cnt[k9_id[k]] += 1
        # Case 2: lk[j] <= 7 and lk[(j+1)%d] >= 9 -> face is (a=lk[j+1], b=u, c=lk[j])!
        #   CCW around u: ... -> t2=lk[j-2] -> q=lk[j-1] -> c=lk[j] -> a=lk[j+1] -> p=lk[j+2] -> t1=lk[j+3] -> ...
        #   So v = lk[j], w_opp = lk[j-1], t_opp = lk[j-2], w_9 = lk[j+2], t_9 = lk[j+3]!
        elif v1 <= 7 and v2 >= 9:
            k = canon_9bb_corner(d, v1, lk[(j - 1) % d], lk[(j + 2) % d], lk[(j - 2) % d], lk[(j + 3) % d])
            cnt[k9_id[k]] += 1
    return cnt


def canon_bbb_corner(a: int, b: int, c: int, p: int, r: int, t0: int, t5: int) -> tuple[int, ...]:
    p8 = 8 if p >= 8 else p
    r8 = 8 if r >= 8 else r
    t0c = 6 if t0 >= 6 else t0
    t5c = 6 if t5 >= 6 else t5
    k1 = (a, b, c, p8, r8, t0c, t5c)
    k2 = (a, c, b, r8, p8, t5c, t0c)
    return k1 if k1 <= k2 else k2


def corner_bbb_ids_for_word(d: int, lk: list[int], kb_id: dict[tuple[int, ...], int]) -> Counter[int]:
    """
    WAIT CAREFUL! On a (B, B, B) face (a, b, c in {5,6,7}), vertex `a` ONLY sees wings `p` and `r`,
    NOT the opposite wing `q` across edge (b, c)!
    So for vertex `a`'s 1-ring to KNOW whether the face belongs to our family `crown12_BBB`, the
    membership condition MUST be checkable identically at all 3 vertices a, b, c using ONLY their 1-rings!
    WHAT CONDITION ON (p, q, r) IS 100% VISIBLE AT ALL THREE VERTICES a, b, c?!
    Answer: `p >= 8 AND q >= 8 AND r >= 8`? No, a doesn't see q!
    Wait: can a check `p >= 8 and r >= 8` while b only sees `p, q`?! NO — if q <= 7, a thinks it's in, b thinks it's NOT in!
    WHOA!! GOOD CATCH!! ALWAYS CHECK 1-RING VISIBILITY AT ALL 3 VERTICES!
    What IS 100% visible at ALL THREE vertices a, b, c of a face (a, b, c in {5,6,7})?
      - ONLY `(a, b, c)` itself (NOT `p, q, r` unless it's a `(B, B, B)` face where `q` is unconstrained in `a`'s corner)!
      - If we fire on ALL `(a, b, c <= 7)` faces, we must NOT leak onto `I`!
      - HOW do we fire on `(a, b, c <= 7)` faces with **ZERO `I`-LEAK**?!
        SET **`f_BBB(corner) == 0` (HARD ZERO!) WHENEVER `max(p, r, t0, t5) <= 7` (wait: or even simpler, whenever `max(p, r) <= 7`, i.e., `u` is NOT guaranteed to be in `B` by `p` or `r`!)**!!
        CHECK THAT!!
        1. Every face `(a, b, c)` with `a, b, c <= 7` is in the sum `f(a) + f(b) + f(c) >= 0`!
        2. If `u` has `max(p, r) <= 7`, we set **`f(u; corner) == 0` HARD**!
           - Wait: if `u ∈ I`, then ALL of `u`'s neighbors are `<= 7`, so `p <= 7` AND `r <= 7` $\implies f(u) == 0$ **IDENTICALLY**! ZERO `I`-LEAK!!
           - If `u ∈ B` has `p >= 8` or `r >= 8`, then `u` IS in `B` (100% guaranteed!), so `f(u)` is FREE!
           - On any face `(a, b, c)` where `p >= 8` and `q <= 7, r <= 7`: `f(a)` and `f(b)` are FREE (`a` and `b` both see `p >= 8`!), `f(c) == 0` (since `c` sees `q, r <= 7`!), so `f(a) + f(b) >= 0` on alive crowns and **UNCONSTRAINED ON DEAD CROWNS**!!
           - On any face `(a, b, c)` where `>= 2` of `{p, q, r}` are `>= 8`: ALL THREE `f(a), f(b), f(c)` are FREE!
           - On any face `(a, b, c)` where `p, q, r <= 7`: ALL THREE `f(a) = f(b) = f(c) = 0`, so `0 + 0 + 0 >= 0` holds trivially and we don't even need to include `(p, q, r <= 7)` crowns in the LP!!
        OH!! GENIUS!! **100% SYMMETRIC, 100% 1-RING VISIBLE, ZERO `I`-LEAK, ZERO `H`-LEAK, COVERS EVERY `(B, B, B)` AND `(B, B, I)` FACE WITH AT LEAST ONE WING `>= 8`!!**
    """
    cnt: Counter[int] = Counter()
    if d < 5 or d > 7:
        return cnt
    for j in range(d):
        b = lk[j]
        c = lk[(j + 1) % d]
        if b <= 7 and c <= 7:
            p = lk[(j - 1) % d]
            r = lk[(j + 2) % d]
            if p >= 8 or r >= 8:  # ONLY nonzero when max(p, r) >= 8 -> GUARANTEED u in B (ZERO I-leak!)
                t0 = lk[(j - 2) % d]
                t5 = lk[(j + 3) % d]
                k = canon_bbb_corner(d, b, c, p, r, t0, t5)
                cnt[kb_id[k]] += 1
    return cnt


def generate_and_match_crowns():
    bin_path = P3 / "crown12_extra_matcher"
    cpp_path = P3 / "crown12_extra_matcher.cpp"
    subprocess.run(
        ["clang++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror", str(cpp_path), "-o", str(bin_path)],
        check=True,
    )

    # 1. Generate all canonical `crown12_9BB` (up to reflection (b,c,p,q,r,t1,t2,t3,t4) <-> (c,b,r,q,p,t4,t3,t2,t1))
    all_9bb_path = P3 / "crown12_9BB_all.txt"
    dead_9bb_path = P3 / "crown12_9BB_dead.txt"
    if not dead_9bb_path.exists():
        seen = set()
        rows = []
        cid = 0
        for b in (5, 6, 7):
            for c in (5, 6, 7):
                for p in (5, 6, 7, 8):
                    for q in (5, 6, 7, 8):
                        for r in (5, 6, 7, 8):
                            for t1 in (5, 6):
                                for t2 in ((t1,) if b == 5 else (5, 6)):
                                    for t3 in (5, 6):
                                        for t4 in ((t3,) if c == 5 else (5, 6)):
                                            k1 = (9, b, c, p, q, r, 6, t1, t2, t3, t4, 6)
                                            k2 = (9, c, b, r, q, p, 6, t4, t3, t2, t1, 6)
                                            ck = k1 if k1 <= k2 else k2
                                            if ck not in seen:
                                                seen.add(ck)
                                                rows.append((cid, *ck))
                                                cid += 1
        with open(all_9bb_path, "w") as f:
            for r_ in rows:
                f.write(" ".join(str(x) for x in r_) + "\n")
        res = subprocess.run([str(bin_path), "9BB", str(BANK_TXT), str(all_9bb_path), str(dead_9bb_path)],
                             capture_output=True, text=True, check=True)
        print(res.stdout.strip(), flush=True)

    # 2. Generate all canonical `crown12_BBB` (a,b,c in {5,6,7}, max(p,q,r) == 8 so at least one wing >= 8!)
    all_bbb_path = P3 / "crown12_BBB_all.txt"
    dead_bbb_path = P3 / "crown12_BBB_dead.txt"
    if not dead_bbb_path.exists():
        seen = set()
        rows = []
        cid = 0
        for a in (5, 6, 7):
            for b in (5, 6, 7):
                for c in (5, 6, 7):
                    for p in (5, 6, 7, 8):
                        for q in (5, 6, 7, 8):
                            for r in (5, 6, 7, 8):
                                if max(p, q, r) < 8:
                                    continue
                                for t0 in (5, 6):
                                    for t5 in ((t0,) if a == 5 else (5, 6)):
                                        for t1 in (5, 6):
                                            for t2 in ((t1,) if b == 5 else (5, 6)):
                                                for t3 in (5, 6):
                                                    for t4 in ((t3,) if c == 5 else (5, 6)):
                                                        rots = (
                                                            (a, b, c, p, q, r, t0, t1, t2, t3, t4, t5),
                                                            (b, c, a, q, r, p, t2, t3, t4, t5, t0, t1),
                                                            (c, a, b, r, p, q, t4, t5, t0, t1, t2, t3),
                                                            (a, c, b, r, q, p, t5, t4, t3, t2, t1, t0),
                                                            (c, b, a, q, p, r, t3, t2, t1, t0, t5, t4),
                                                            (b, a, c, p, r, q, t1, t0, t5, t4, t3, t2),
                                                        )
                                                        ck = min(rots)
                                                        if ck not in seen:
                                                            seen.add(ck)
                                                            rows.append((cid, *ck))
                                                            cid += 1
        with open(all_bbb_path, "w") as f:
            for r_ in rows:
                f.write(" ".join(str(x) for x in r_) + "\n")
        res = subprocess.run([str(bin_path), "BBB", str(BANK_TXT), str(all_bbb_path), str(dead_bbb_path)],
                             capture_output=True, text=True, check=True)
        print(res.stdout.strip(), flush=True)


def load_crown12_9BB():
    dead_ids = {int(ln.split()[0]) for ln in open(P3 / "crown12_9BB_dead.txt") if ln.split()}
    k9_id: dict[tuple[int, ...], int] = {}
    alive_pairs: list[tuple[int, int]] = []
    all_map: dict[tuple[int, ...], int] = {}
    for ln in open(P3 / "crown12_9BB_all.txt"):
        sp = ln.split()
        if not sp: continue
        vals = list(map(int, sp))
        cid = vals[0]
        a, b, c, p, q, r = vals[1:7]
        t0, t1, t2, t3, t4, t5 = vals[7:13]
        for rot in ((9, b, c, p, q, r, 6, t1, t2, t3, t4, 6), (9, c, b, r, q, p, 6, t4, t3, t2, t1, 6)):
            all_map[rot] = cid
        kb_k = canon_9bb_corner(b, c, q, p, t2, t1)
        kc_k = canon_9bb_corner(c, b, q, r, t3, t4)
        for kk in (kb_k, kc_k):
            if kk not in k9_id:
                k9_id[kk] = len(k9_id)
        if cid not in dead_ids:
            alive_pairs.append((k9_id[kb_k], k9_id[kc_k]))
    return k9_id, alive_pairs, dead_ids, all_map


def load_crown12_BBB():
    dead_ids = {int(ln.split()[0]) for ln in open(P3 / "crown12_BBB_dead.txt") if ln.split()}
    kb_id: dict[tuple[int, ...], int] = {}
    alive_tuples: list[tuple[int, ...]] = []
    all_map: dict[tuple[int, ...], int] = {}
    for ln in open(P3 / "crown12_BBB_all.txt"):
        sp = ln.split()
        if not sp: continue
        vals = list(map(int, sp))
        cid = vals[0]
        a, b, c, p, q, r = vals[1:7]
        t0, t1, t2, t3, t4, t5 = vals[7:13]
        for rot in (
            (a, b, c, p, q, r, t0, t1, t2, t3, t4, t5),
            (b, c, a, q, r, p, t2, t3, t4, t5, t0, t1),
            (c, a, b, r, p, q, t4, t5, t0, t1, t2, t3),
            (a, c, b, r, q, p, t5, t4, t3, t2, t1, t0),
            (c, b, a, q, p, r, t3, t2, t1, t0, t5, t4),
            (b, a, c, p, r, q, t1, t0, t5, t4, t3, t2),
        ):
            all_map[rot] = cid
        # Only register corners with max(wing1, wing2) == 8 (hard 0 when both wings <= 7 -> ZERO I-leak!)
        terms = []
        for (aa, bb, cc, pp, rr, tt0, tt5) in (
            (a, b, c, p, r, t0, t5),
            (b, c, a, q, p, t2, t1),
            (c, a, b, r, q, t4, t3),
        ):
            if max(pp, rr) == 8:
                kk = canon_bbb_corner(aa, bb, cc, pp, rr, tt0, tt5)
                if kk not in kb_id:
                    kb_id[kk] = len(kb_id)
                terms.append(kb_id[kk])
        assert len(terms) >= 2  # since max(p, q, r) == 8, at least 2 corners see an 8+ wing!
        if cid not in dead_ids:
            alive_tuples.append(tuple(terms))
    return kb_id, alive_tuples, dead_ids, all_map


def unit_test_gmix_extra(k9_id, map_9, kb_id, map_b):
    adj_mix, _ = vs_mix.build_mixed_spherical_triangulation()
    n = len(adj_mix)
    deg = [len(adj_mix[u]) for u in range(n)]
    pos = [{v: i for i, v in enumerate(adj_mix[u])} for u in range(n)]
    next_ccw = lambda u, v: adj_mix[u][(pos[u][v] + 1) % deg[u]]
    prev_ccw = lambda u, v: adj_mix[u][(pos[u][v] - 1) % deg[u]]

    seen_f = set()
    faces_9bb = []
    faces_bbb = []
    for a in range(n):
        for j, b in enumerate(adj_mix[a]):
            c = adj_mix[a][(j + 1) % deg[a]]
            ft = min((a, b, c), (b, c, a), (c, a, b))
            if ft in seen_f: continue
            seen_f.add(ft)
            ds = (deg[a], deg[b], deg[c])
            if sum(1 for x in ds if x >= 9) == 1 and sum(1 for x in ds if x <= 7) == 2:
                # Rotate so a has deg >= 9
                if deg[b] >= 9: faces_9bb.append((b, c, a))
                elif deg[c] >= 9: faces_9bb.append((c, a, b))
                else: faces_9bb.append((a, b, c))
            elif max(ds) <= 7:
                faces_bbb.append((a, b, c))

    rng = np.random.default_rng(2026)
    f9 = rng.uniform(-1.0, 1.0, size=len(k9_id))
    fb = rng.uniform(-1.0, 1.0, size=len(kb_id))
    cl8 = lambda x: 8 if deg[x] >= 8 else deg[x]
    cl6 = lambda x: 6 if deg[x] >= 6 else deg[x]

    # Check 9BB exact conservation!
    fsum9 = 0.0
    for a, b, c in faces_9bb:
        p = prev_ccw(a, b); r = next_ccw(a, c); q = prev_ccw(b, c)
        t1 = next_ccw(b, p); t2 = prev_ccw(b, q); t3 = next_ccw(c, q); t4 = prev_ccw(c, r)
        tup = (9, deg[b], deg[c], cl8(p), cl8(q), cl8(r), 6, cl6(t1), cl6(t2), cl6(t3), cl6(t4), 6)
        assert tup in map_9, f"Missing 9BB tuple {tup}"
        kb = k9_id[canon_9bb_corner(deg[b], deg[c], deg[q], deg[p], deg[t2], deg[t1])]
        kc = k9_id[canon_9bb_corner(deg[c], deg[b], deg[q], deg[r], deg[t3], deg[t4])]
        fsum9 += f9[kb] + f9[kc]
    vsum9 = 0.0
    for u in range(n):
        if deg[u] <= 7:
            lk = [min(9, deg[nb]) for nb in adj_mix[u]]
            for cid, mult in corner_9bb_ids_for_word(deg[u], lk, k9_id).items():
                vsum9 += mult * f9[cid]
    assert abs(vsum9 - fsum9) < 1e-11, f"9BB mismatch: {abs(vsum9 - fsum9)}"

    # Check BBB exact conservation (AND zero charge on every I-vertex!)
    fsumb = 0.0; n_bbb_active = 0
    for a, b, c in faces_bbb:
        p = prev_ccw(a, b); r = next_ccw(a, c); q = prev_ccw(b, c)
        if max(deg[p], deg[q], deg[r]) < 8:
            continue
        n_bbb_active += 1
        t0 = prev_ccw(a, p); t5 = next_ccw(a, r)
        t1 = next_ccw(b, p); t2 = prev_ccw(b, q); t3 = next_ccw(c, q); t4 = prev_ccw(c, r)
        tup = (deg[a], deg[b], deg[c], cl8(p), cl8(q), cl8(r), cl6(t0), cl6(t1), cl6(t2), cl6(t3), cl6(t4), cl6(t5))
        assert tup in map_b, f"Missing BBB tuple {tup}"
        for (aa, bb, cc, pp, rr, tt0, tt5) in (
            (deg[a], deg[b], deg[c], deg[p], deg[r], deg[t0], deg[t5]),
            (deg[b], deg[c], deg[a], deg[q], deg[p], deg[t2], deg[t1]),
            (deg[c], deg[a], deg[b], deg[r], deg[q], deg[t4], deg[t3]),
        ):
            if max(pp, rr) >= 8:
                fsumb += fb[kb_id[canon_bbb_corner(aa, bb, cc, pp, rr, tt0, tt5)]]
    vsumb = 0.0
    for u in range(n):
        if deg[u] <= 7:
            lk = [min(9, deg[nb]) for nb in adj_mix[u]]
            cnt = corner_bbb_ids_for_word(deg[u], lk, kb_id)
            if max(lk) <= 7:
                assert not cnt, "I-vertex leaked in crown12_BBB!"
            for cid, mult in cnt.items():
                vsumb += mult * fb[cid]
    assert abs(vsumb - fsumb) < 1e-11, f"BBB mismatch: {abs(vsumb - fsumb)}"
    print(f"[G_mix UNIT TEST PASS] 9BB faces={len(faces_9bb)} diff={abs(vsum9-fsum9):.2e} | "
          f"BBB active faces={n_bbb_active} diff={abs(vsumb-fsumb):.2e} (0 I-leaks!)", flush=True)


def main():
    t0 = time.time()
    generate_and_match_crowns()
    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, dead_9bb, map_9 = load_crown12_9BB()
    kb_id, alive_bbb, dead_bbb, map_b = load_crown12_BBB()
    print(f"Loaded: 8BB(vars={len(c6_id)}, alive={len(alive_8bb)}), "
          f"9BB(vars={len(k9_id)}, alive={len(alive_9bb)}, dead={len(dead_9bb)}), "
          f"BBB(vars={len(kb_id)}, alive={len(alive_bbb)}, dead={len(dead_bbb)}) [{time.time()-t0:.2f}s]", flush=True)
    unit_test_gmix_extra(k9_id, map_9, kb_id, map_b)

    # Now test on T3 (2,383 shells) with ZERO tier 3 (tier<=1+H23 and tier<=2+H23)!!
    supp = np.load(EXP / "step2u_dual_support.npz")
    supp_idx = supp["supp_idx"].tolist()
    shells_all = json.loads((EXP / "step2u_laser_shells.json").read_text(encoding="utf-8"))
    shells = [shells_all[i] for i in supp_idx]

    _, _, _, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    keep_names = base_keep | {ep["name"] for ep in ep_data_all if ("fullbf" in ep["name"] or "oneshot_r" in ep["name"])}
    ep_data = [ep for ep in ep_data_all if ep["name"] in keep_names]
    M = len(ep_data)

    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23()
    K = len(hb_basis)
    unit_rules = lp.expand_basis_unit_rules(hb_basis)
    unit_by_nu_tgt = defaultdict(list)
    for k_idx, rls in enumerate(unit_rules):
        nu = rls[0][0]
        sp2_lo = min(rl[2][2][0][0] for rl in rls)
        sp2_hi = max(rl[2][2][0][1] for rl in rls)
        for td in range(max(5, sp2_lo), min(9, sp2_hi) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_idx, rls))

    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_plain = defaultdict(list)
    for rl in ev.expand_signed_schemas(rsst8_sc):
        rsst8_plain[rl[0]].append(rl)

    is_nu8 = np.array([hb_basis[k][1] == 8 for k in range(K)], dtype=bool)
    hits_8 = np.zeros(K, dtype=bool); hits_9 = np.zeros(K, dtype=bool)
    has_sp3 = np.zeros(K, dtype=bool); has_hatfan = np.zeros(K, dtype=bool)
    tier = np.zeros(K, dtype=np.int32)
    for k in range(K):
        conds = hb_basis[k][3]
        for ck, v in conds:
            if ck == ".sp" and v[0] == 2:
                if v[1] <= 8 <= v[2]: hits_8[k] = True
                if v[2] >= 9: hits_9[k] = True
            if ck == ".sp" and v[0] == 3: has_sp3[k] = True
            if ck in (".hat", ".fan"): has_hatfan[k] = True
        if has_hatfan[k]:
            is_bool = all(
                (v[1], v[2]) in ((5, 7), (8, 9)) if ck == ".hat" else (v[2], v[3]) in ((5, 7), (8, 9))
                for ck, v in conds if ck in (".hat", ".fan")
            )
            tier[k] = 2 if is_bool else 3
        elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in conds):
            tier[k] = 1
        else:
            tier[k] = 0
    broad_hat8 = hits_8 & has_hatfan & (~has_sp3)
    broad_hat9 = hits_9 & has_hatfan & (~has_sp3)
    is_h23 = np.arange(K) >= K_base

    envs = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules[:K_base], rsst8_plain) for td in (8, 9)}
    fg_list, fg_id, fg_rows = build_exact_5g_h23_coupling(unit_rules, K_base, envs[9][2])
    n_fg = len(fg_list)
    out8_fixed = [k for k in range(K) if hb_basis[k][1] == 8 and abs(float(hb_w0[k])) > 1e-9
                  and not hits_9[k] and not has_hatfan[k]]

    M0 = {}
    for td in (8, 9):
        ek_t, tg_t, _, rows_t = envs[td]
        m0 = np.full(len(tg_t), -1e9)
        for tid, r8_c, rd in rows_t:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_t[iv]])) if kind == "u" else float(hb_w0[iv]))
                           for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0[td] = np.minimum(m0, CAP_5G if td == 9 else 10.0)

    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    tid8 = envs[8][2]
    pat_min_slack = {}
    for lk in w8_all:
        c6_cnt = corner_c6_ids_for_word(8, lk, c6_id)
        if not c6_cnt: continue
        inc = sum(float(M0[8][tid8[(min(lk[(i - 1) % 8], lk[(i + 1) % 8]), lk[i], max(lk[(i - 1) % 8], lk[(i + 1) % 8]))]])
                  for i in range(8) if lk[i] <= 8)
        fit = gfp._make_sym_fitter(8, lk)
        out_v = sum(float(hb_w0[k]) for k in out8_fixed for i in range(8) for rl in unit_rules[k] if fit(True, i, rl) is not None)
        q_stat = -2.0 + inc - out_v
        sl = (-q_stat - 0.002) if q_stat < -0.002 else 0.0
        sig = tuple(sorted(c6_cnt.items()))
        if sig not in pat_min_slack or sl < pat_min_slack[sig]:
            pat_min_slack[sig] = sl

    by_w = defaultdict(list)
    for idx, s in enumerate(shells):
        by_w[(int(s["d"]), tuple(int(x) for x in s["link"]))].append(idx)
    sh_rd = [None] * len(shells)
    sh_c8 = [None] * len(shells); sh_c9 = [None] * len(shells); sh_cb = [None] * len(shells)
    sh_b0 = np.zeros(len(shells)); sh_sm = np.zeros((len(shells), M))
    for (d, lk_t), idxs in by_w.items():
        lk = list(lk_t); fit = gfp._make_sym_fitter(d, lk)
        r8_all = []
        if d <= 7:
            for i in range(d):
                for rl in rsst8_plain.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None: r8_all.append((-f[0] / 10.0, f[1]))
        for i in range(d):
            if lk[i] <= 7:
                for rl in rsst8_plain.get(lk[i], ()):
                    f = fit(False, i, rl)
                    if f is not None: r8_all.append((+f[0] / 10.0, f[1]))
        b_all = []
        if d <= 8:
            for i in range(d):
                for col, rls in unit_by_nu_tgt.get((d, min(9, lk[i])), ()):
                    for rl in rls:
                        rs = fit(True, i, rl)
                        if rs is not None: b_all.append((col, -1.0, rs[1]))
        for i in range(d):
            if lk[i] <= 8:
                for col, rls in unit_by_nu_tgt.get((lk[i], min(9, d)), ()):
                    for rl in rls:
                        rs = fit(False, i, rl)
                        if rs is not None: b_all.append((col, +1.0, rs[1]))
        ep_terms = [
            exact_seam_terms_for_word(d, lk, ep_data[m]["be_lp"], ep_data[m]["bf_lp"], ep_data[m]["tau_lp"])
            if (d <= 7 and max(lk) >= 8) else () for m in range(M)
        ]
        c8_cnt = corner_c6_ids_for_word(d, lk, c6_id)
        c9_cnt = corner_9bb_ids_for_word(d, lk, k9_id)
        cb_cnt = corner_bbb_ids_for_word(d, lk, kb_id)
        for idx in idxs:
            sh_i = {int(k): int(v) for k, v in shells[idx]["witness_shell"].items()}
            tot = float(6 - d) + sum(val for val, cnds in r8_all if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds))
            rd = {}
            for col, sgn, cnds in b_all:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds):
                    v = rd.get(col, 0.0) + sgn
                    if v == 0.0: rd.pop(col, None)
                    else: rd[col] = v
            sh_rd[idx] = rd; sh_b0[idx] = tot
            sh_c8[idx] = c8_cnt; sh_c9[idx] = c9_cnt; sh_cb[idx] = cb_cnt
            for m in range(M):
                sh_sm[idx, m] = sum(ws for ws, cs in ep_terms[m] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN

    tid9_map = envs[9][2]
    m9_exact = np.array([min(CAP_5G, float(M0[9][tid9_map[(min(b1, b3), b2, max(b1, b3))]])) for b0, b1, b2, b3, b4 in fg_list])
    m9_p03 = np.minimum(CAP_5G, m9_exact + 0.03)

    n_c8 = len(c6_id); n_c9 = len(k9_id); n_cb = len(kb_id)

    def run_test(label: str, free_mask: np.ndarray, m9_cap: np.ndarray, use9: bool, useb: bool, f_box: float = 1.0):
        ts = time.time()
        off_w = 0; off_al = K; off_z = K + M; cur = off_z + 1
        off_u = {}; off_m = {}
        for td in (8, 9):
            off_u[td] = cur; cur += len(envs[td][0])
            off_m[td] = cur; cur += len(envs[td][1])
        off_m9fg = cur; cur += n_fg
        off_f8 = cur; cur += n_c8
        off_f9 = cur
        if use9: cur += n_c9
        off_fb = cur
        if useb: cur += n_cb
        nvars = cur

        c_obj = np.zeros(nvars); c_obj[off_z] = 1.0
        bnds = []
        n_free = 0
        for k in range(K):
            w0 = float(hb_w0[k])
            if (not free_mask[k]) or (is_nu8[k] and not hits_9[k]):
                bnds.append((w0, w0))
            elif is_nu8[k] and hits_9[k]:
                bnds.append((0.0, max(0.0, w0))); n_free += 1
            else:
                lo = w0 - 2.0
                hi = min(w0, w0 + 2.0) if (broad_hat8[k] or broad_hat9[k]) else (w0 + 2.0)
                bnds.append((lo, hi)); n_free += 1
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        for td in (8, 9):
            bnds += [(0.0, None)] * len(envs[td][0])
            if td == 9: bnds += [(-2.0, 2.5)] * len(envs[9][1])
            else: bnds += [(0.0, float(M0[8][i])) for i in range(len(envs[8][1]))]
        bnds += [(0.0, float(m9_cap[i])) for i in range(n_fg)]
        bnds += [(-f_box, f_box)] * n_c8
        if use9: bnds += [(-f_box, f_box)] * n_c9
        if useb: bnds += [(-f_box, f_box)] * n_cb

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for td in (8, 9):
            ek_t, _, _, rows_t = envs[td]
            for i, k in enumerate(ek_t):
                ri.extend([rs, rs]); cj.extend([off_w + k, off_u[td] + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
            for tid, r8_c, rd in rows_t:
                for (kind, iv), val in rd.items():
                    ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_u[td] + iv)); vl.append(val)
                ri.extend([rs, rs]); cj.extend([off_m[td] + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            ri.append(rs); cj.append(off_m[9] + tid); vl.append(1.0)
            for k, mult in h23_terms:
                ri.append(rs); cj.append(off_w + k); vl.append(mult)
            ri.extend([rs, rs]); cj.extend([off_m9fg + fid, off_z]); vl.extend([-1.0, -1.0]); rb.append(0.0); rs += 1
        for idx in range(len(shells)):
            for k, v in sh_rd[idx].items():
                ri.append(rs); cj.append(off_w + k); vl.append(v)
            for m in range(M):
                if sh_sm[idx, m] != 0.0:
                    ri.append(rs); cj.append(off_al + m); vl.append(float(sh_sm[idx, m]))
            for cid, mult in sh_c8[idx].items():
                ri.append(rs); cj.append(off_f8 + cid); vl.append(float(mult))
            if use9:
                for cid, mult in sh_c9[idx].items():
                    ri.append(rs); cj.append(off_f9 + cid); vl.append(float(mult))
            if useb:
                for cid, mult in sh_cb[idx].items():
                    ri.append(rs); cj.append(off_fb + cid); vl.append(float(mult))
            ri.append(rs); cj.append(off_z); vl.append(-1.0); rb.append(-float(sh_b0[idx])); rs += 1
        # Alive crown conservation!
        for ka, kb, kc in alive_8bb:
            for cid, mult in Counter((ka, kb, kc)).items():
                ri.append(rs); cj.append(off_f8 + cid); vl.append(-float(mult))
            rb.append(0.0); rs += 1
        for sig, sl in pat_min_slack.items():
            for cid, mult in sig:
                ri.append(rs); cj.append(off_f8 + cid); vl.append(float(mult))
            rb.append(sl); rs += 1
        if use9:
            for kb, kc in alive_9bb:
                for cid, mult in Counter((kb, kc)).items():
                    ri.append(rs); cj.append(off_f9 + cid); vl.append(-float(mult))
                rb.append(0.0); rs += 1
        if useb:
            for tup in alive_bbb:
                for cid, mult in Counter(tup).items():
                    ri.append(rs); cj.append(off_fb + cid); vl.append(-float(mult))
                rb.append(0.0); rs += 1

        A_ub = csc_matrix((np.array(vl), (np.array(ri), np.array(cj))), shape=(rs, nvars))
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=int), np.arange(off_al, off_al + M))), shape=(1, nvars))
        res = linprog(c_obj, A_ub=A_ub, b_ub=np.array(rb), A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                      method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-7})
        print(f"  [{label:54s}] free_w={n_free:4d} z_pure={float(res.x[off_z]):+.6f} dt={time.time()-ts:.2f}s", flush=True)

    print("\n=== T3 ABLATION WITH ZERO TIER-3 (2-RING) RULES + NEW 9BB & BBB 1-RING CROWNS!! ===", flush=True)
    m_t1 = (tier <= 1) | is_h23
    m_t2 = (tier <= 2) | is_h23
    run_test("1. PURE 1-RING (tier<=1+H23) + 8BB+9BB (M0[9]+0.03)", m_t1, m9_p03, use9=True, useb=False)
    run_test("2. PURE 1-RING (tier<=1+H23) + 8BB+9BB+BBB (M0[9]+0.03)", m_t1, m9_p03, use9=True, useb=True)
    run_test("3. PURE 1-RING (tier<=1+H23) + 8BB+9BB+BBB (M0[9] EXACT!)", m_t1, m9_exact, use9=True, useb=True)
    run_test("4. BOOL-HF (tier<=2+H23) + 8BB+9BB+BBB (M0[9] EXACT!)", m_t2, m9_exact, use9=True, useb=True)


if __name__ == "__main__":
    main()
