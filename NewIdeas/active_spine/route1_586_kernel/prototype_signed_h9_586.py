#!/usr/bin/env python3
"""
Step 3 Prototype: Witness-Free Signed H9CircularDP for the 586-config / rules281 System (SCALE=20).

1. Extracts all embeddings from 4ca57d306 CertD05..14 (on strict >0 positive-charge words),
   converts each to a canonical dihedral topological EmbWildItem, widens non-active spokes,
   and verifies 100% of expanded items against DampedB2Core.checkEmbAtCfg + active586.
2. Compiles rules281 (rescaled /126 to SCALE=20, w in {-2, -1, +1, +2, +4}) into:
   - Signed positive/negative incoming sector buckets (preserving intra-sector R2 mutex
     before projecting out R2 vars -> 100% sound pure 2-ball over-approximation!),
   - Signed positive/negative outgoing rules (d=5..8).
3. Runs witness-free Signed H9CircularDP across ALL canonical positive-charge words for d=5..14,
   tracks exact closure rates, B&B node counts, max fuel, and greedily minimizes topoEmbs per degree.
"""

from __future__ import annotations
import json
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_586_subset_and_rules as v

OUT_DIR = Path(__file__).resolve().parent

CondIv = Tuple[int, int, int]  # (k, lo, hi)
OutRule = Tuple[int, Tuple[CondIv, ...]]  # (wPos, conds)
InRule = Tuple[int, Tuple[Tuple[CondIv, ...], ...]]  # (wPos, branches)
InClique = Tuple[InRule, ...]
EmbWildItem = Tuple[int, Tuple[int, ...], bool, Tuple[int, ...], Tuple[CondIv, ...], Tuple[CondIv, ...]]


# =============================================================================
# 1. Exact Replica of DampedB2Core: checkEmbAtCfg & expandTopoEmbs
# =============================================================================

def dih_idx_fast(d: int, s: int, is_rev: bool, k: int) -> int:
    if is_rev:
        if k == 0:
            return s
        if k <= s:
            return s - k
        return s + d - k
    ks = k + s
    return ks if ks < d else ks - d


def dih_b2_coord(d: int, rot: int, is_rev: bool, link: Tuple[int, ...], k: int) -> Optional[int]:
    if k < d:
        return dih_idx_fast(d, rot, is_rev, k)
    if k < 2 * d:
        i = k - d
        if is_rev:
            i2 = dih_idx_fast(d, rot, True, 0 if i + 1 == d else i + 1)
        else:
            i2 = dih_idx_fast(d, rot, False, i)
        return d + i2
    if k < 5 * d:
        i, r = divmod(k - 2 * d, 3)
        ni = dih_idx_fast(d, rot, is_rev, i)
        if not is_rev:
            return 2 * d + 3 * ni + r
        L = link[ni]
        if 6 <= L <= 8 and r + 5 < L:
            return 2 * d + 3 * ni + (L - 6 - r)
        return None
    return None


def build_z_fast(d: int, link: Sequence[int]) -> List[int]:
    Z = []
    for i, L in enumerate(link):
        if L == 9:
            Z.extend([1 + 2 * d + 3 * i, 1000 + 2 * i, 1000 + 2 * i + 1, 1 + 2 * d + 3 * i + 2, 1 + d + i])
        elif L == 8:
            Z.extend([1 + 2 * d + 3 * i, 1 + 2 * d + 3 * i + 1, 1 + 2 * d + 3 * i + 2, 1 + d + i])
        elif L == 7:
            Z.extend([1 + 2 * d + 3 * i, 1 + 2 * d + 3 * i + 1, 1 + d + i])
        elif L == 6:
            Z.extend([1 + 2 * d + 3 * i, 1 + d + i])
        else:
            Z.append(1 + d + i)
    return Z


def get_sp_iv(sp: Sequence[CondIv], i: int) -> Tuple[int, int]:
    for k, lo, hi in sp:
        if k == i:
            return (lo, hi)
    return (5, 9)


def valid_sp_reqs(d: int, sp: Sequence[CondIv]) -> bool:
    seen = set()
    for k, lo, hi in sp:
        if not (0 <= k < d and 5 <= lo <= hi <= 9) or k in seen:
            return False
        seen.add(k)
    return True


def local_spoke_sound(d: int, phi: Sequence[int], sp: Sequence[CondIv]) -> bool:
    if not valid_sp_reqs(d, sp):
        return False
    for hv in phi:
        if hv == 0:
            continue
        elif 1 <= hv <= d:
            lo, hi = get_sp_iv(sp, hv - 1)
            if not (lo == hi and hi <= 8):
                return False
        elif 1 + d <= hv < 1 + 2 * d:
            i = hv - 1 - d
            ip1 = 0 if i + 1 == d else i + 1
            loI, hiI = get_sp_iv(sp, i)
            loN, hiN = get_sp_iv(sp, ip1)
            if not ((loI == hiI or loI >= 8) and ((loN == 5 and hiN == 5) or loN >= 6)):
                return False
        elif 1 + 2 * d <= hv < 1 + 5 * d:
            i, r = divmod(hv - 1 - 2 * d, 3)
            loI, hiI = get_sp_iv(sp, i)
            if not (loI == hiI and 6 + r <= loI <= 8):
                return False
        else:
            return False
    return True


def check_emb_at_cfg(cfg: v.ConfigSpec, d: int, item: EmbWildItem) -> bool:
    cid, phi, is_pos, shifts, sp_reqs, b2_reqs = item
    if not (5 <= d <= 14 and cfg.ring > 0 and cfg.m > 0):
        return False
    if len(phi) != cfg.m or len(shifts) != cfg.m or len(set(phi)) != cfg.m:
        return False
    if not local_spoke_sound(d, phi, sp_reqs):
        return False
    link = [get_sp_iv(sp_reqs, i)[0] for i in range(d)]
    Z = build_z_fast(d, link)
    M = len(Z)
    if M == 0:
        return False
    z_idx = {val: idx for idx, val in enumerate(Z)}
    pinch_hats = {hv for hv, g in zip(phi, cfg.deg) if 1 + d <= hv < 1 + 2 * d and g == 5}
    if len(pinch_hats) >= M:
        return False

    def walk_right(u: int) -> int:
        for _ in range(M):
            u1 = (u + 1) % M
            if Z[u1] in pinch_hats:
                u = u1
            else:
                return u
        return u

    rf_rows = []
    for a, (hv, g) in enumerate(zip(phi, cfg.deg)):
        if hv == 0:
            if d != g:
                return False
            row = [1 + c for c in range(d)]
        elif 1 <= hv <= d:
            i = hv - 1
            L = link[i]
            if not (L <= 8 and L == g):
                return False
            im1 = d - 1 if i == 0 else i - 1
            ip1 = 0 if i + 1 == d else i + 1
            fans = [1 + 2 * d + 3 * i + r for r in range(L - 5)]
            row = [0, 1 + im1, 1 + d + im1] + fans + [1 + d + i, 1 + ip1]
        elif 1 + d <= hv < 1 + 2 * d:
            if not (5 <= g <= 8) or hv not in z_idx:
                return False
            i = hv - 1 - d
            ip1 = 0 if i + 1 == d else i + 1
            t = z_idx[hv]
            tm1 = (t - 1) % M
            tp1 = (t + 1) % M
            base = [Z[tp1], 1 + ip1, 1 + i, Z[tm1], 2000 + walk_right(tm1)]
            if g == 5:
                row = base
            else:
                priv = [3000 + 10 * a + q for q in range(g - 6)]
                row = base + priv + [2000 + walk_right(t)]
        elif 1 + 2 * d <= hv < 1 + 5 * d:
            if not (5 <= g <= 8):
                return False
            i, r = divmod(hv - 1 - 2 * d, 3)
            if link[i] >= 9 and r == 1:
                return False
            if hv not in z_idx:
                return False
            t = z_idx[hv]
            tm1 = (t - 1) % M
            tp1 = (t + 1) % M
            priv = [3000 + 10 * a + q for q in range(g - 5)]
            row = [Z[tp1], 1 + i, Z[tm1], 2000 + walk_right(tm1)] + priv + [2000 + walk_right(t)]
        else:
            return False
        if len(row) != g or len(set(row)) != g:
            return False
        rf_rows.append(row)

    def slot_idx(sh: int, g: int, k: int) -> int:
        if is_pos:
            s = sh + k
            return s if s < g else s - g
        if k == 0:
            return sh
        if k <= sh:
            return sh - k
        return sh + g - k

    rho = [None] * cfg.ring
    phi_set = set(phi)
    for a in range(cfg.m):
        g = cfg.deg[a]
        sh = shifts[a]
        if not (g > 0 and sh < g and len(cfg.rot[a]) == g):
            return False
        rfa = rf_rows[a]
        for k, (is_r, val) in enumerate(cfg.rot[a]):
            fv = rfa[slot_idx(sh, g, k)]
            if not is_r:
                if not (0 <= val < cfg.m and fv == phi[val]):
                    return False
            else:
                if not (0 <= val < cfg.ring) or fv in phi_set:
                    return False
                if rho[val] is None:
                    rho[val] = fv
                elif rho[val] != fv:
                    return False
    if any(x is None for x in rho):
        return False

    b2_set = set(b2_reqs)
    for hv, g in zip(phi, cfg.deg):
        if 1 + d <= hv < 1 + 2 * d:
            x = d + (hv - 1 - d)
            if (x, g, g) not in b2_set:
                return False
        elif 1 + 2 * d <= hv < 1 + 5 * d:
            x = 2 * d + (hv - 1 - 2 * d)
            if (x, g, g) not in b2_set:
                return False
    return True


def set_sp_iv(sp: Tuple[CondIv, ...], i: int, lo: int, hi: int) -> Tuple[CondIv, ...]:
    out = []
    found = False
    for k, klo, khi in sp:
        if k == i:
            out.append((i, lo, hi))
            found = True
        else:
            out.append((k, klo, khi))
    if not found:
        out.append((i, lo, hi))
    return tuple(sorted(out))


def expand_topo_item(d: int, item: EmbWildItem) -> List[EmbWildItem]:
    def aux(i: int, cur: EmbWildItem) -> List[EmbWildItem]:
        if i == d:
            return [cur]
        cid, phi, is_pos, shs, sp, b2 = cur
        lo, hi = get_sp_iv(sp, i)
        phi_set = set(phi)
        has_f0 = (1 + 2 * d + 3 * i) in phi_set
        has_f1 = (1 + 2 * d + 3 * i + 1) in phi_set
        has_f2 = (1 + 2 * d + 3 * i + 2) in phi_set
        if has_f0 or has_f1 or has_f2:
            min_l = 8 if has_f1 else (7 if (has_f0 and has_f2) else 6)
            res = []
            for target_l, rc in ((6, 0), (7, 1), (8, 2)):
                if min_l <= target_l and lo <= target_l <= hi:
                    nphi = tuple(1 + 2 * d + 3 * i + rc if hv == 1 + 2 * d + 3 * i + 2 else hv for hv in phi)
                    nb2 = tuple((2 * d + 3 * i + rc, a, b) if k == 2 * d + 3 * i + 2 else (k, a, b) for k, a, b in b2)
                    res.extend(aux(i + 1, (cid, nphi, is_pos, shs, set_sp_iv(sp, i, target_l, target_l), nb2)))
            return res
        elif (1 + d + i) in phi_set:
            res = []
            for lv in (5, 6, 7):
                if lo <= lv <= hi:
                    res.extend(aux(i + 1, (cid, phi, is_pos, shs, set_sp_iv(sp, i, lv, lv), b2)))
            if 8 <= hi:
                nlo = max(8, lo)
                res.extend(aux(i + 1, (cid, phi, is_pos, shs, set_sp_iv(sp, i, nlo, hi), b2)))
            return res
        elif (1 + d + (d - 1 if i == 0 else i - 1)) in phi_set:
            res = []
            if lo <= 5 <= hi:
                res.extend(aux(i + 1, (cid, phi, is_pos, shs, set_sp_iv(sp, i, 5, 5), b2)))
            if 6 <= hi:
                nlo = max(6, lo)
                res.extend(aux(i + 1, (cid, phi, is_pos, shs, set_sp_iv(sp, i, nlo, hi), b2)))
            return res
        else:
            return aux(i + 1, cur)

    return aux(0, item)


def cert_emb_to_topo_item(
    d: int, link: Tuple[int, ...], cfg: v.ConfigSpec, emb: Tuple[int, int, Tuple[int, ...], int, Tuple[int, ...]]
) -> EmbWildItem:
    """
    Convert a concrete embedding from CertD{d} into its canonical topological EmbWildItem.
    Also canonicalize under dihedral rotations (and mirror if possible) to maximize deduplication!
    """
    cid, m, phi, sigma, shifts = emb
    is_pos = (sigma == 1)
    # Build minimal spReqs and b2Reqs
    sp_map: Dict[int, Tuple[int, int]] = {}
    b2_list: List[CondIv] = []
    # Map any concrete fan r to topological r_topo if it's the last fan on spoke i with L in {6,7,8}
    # First check direct spoke vertices in phi
    # Map concrete (L=7, r=1) -> topological r_topo=2 immediately so expandTopoItemAux handles L=7!
    phi_list = []
    for a, hv in enumerate(phi):
        g = cfg.deg[a]
        if 1 <= hv <= d:
            sp_map[hv - 1] = (g, g)
            phi_list.append(hv)
        elif 1 + d <= hv < 1 + 2 * d:
            i = hv - 1 - d
            b2_list.append((d + i, g, g))
            phi_list.append(hv)
        elif 1 + 2 * d <= hv < 1 + 5 * d:
            i, r = divmod(hv - 1 - 2 * d, 3)
            L = link[i]
            r_topo = 2 if (L == 7 and r == 1) else r
            sp_map[i] = (L, L)
            phi_list.append(1 + 2 * d + 3 * i + r_topo)
            b2_list.append((2 * d + 3 * i + r_topo, g, g))
        else:
            phi_list.append(hv)

    # For hat spokes not directly in phi, start with link[i] and link[ip1], then try widening!
    for hv in phi_list:
        if 1 + d <= hv < 1 + 2 * d:
            i = hv - 1 - d
            ip1 = (i + 1) % d
            if i not in sp_map:
                sp_map[i] = (link[i], link[i])
            if ip1 not in sp_map:
                sp_map[ip1] = (link[ip1], link[ip1])

    base_sp = tuple(sorted((k, lo, hi) for k, (lo, hi) in sp_map.items()))
    base_b2 = tuple(sorted(b2_list))
    cur_item: EmbWildItem = (cid, tuple(phi_list), is_pos, tuple(shifts), base_sp, base_b2)

    # Try widening non-phi spokes (hat spokes and fan spokes) to widest valid interval
    phi_spokes = {hv - 1 for hv in phi_list if 1 <= hv <= d}
    fan_spokes = set()
    for hv in phi_list:
        if 1 + 2 * d <= hv < 1 + 5 * d:
            fan_spokes.add((hv - 1 - 2 * d) // 3)

    # 1. Try widening hat-only spokes (not in phi_spokes and not in fan_spokes)
    sp_dict = dict(sp_map)
    for i in sorted(list(sp_dict.keys())):
        if i in phi_spokes or i in fan_spokes:
            continue
        # Test widest range [5, 9], then [6, 9], then [5, 8], etc.
        lo0, hi0 = sp_dict[i]
        best = (lo0, hi0)
        for cand in [(5, 9), (6, 9), (5, 8), (6, 8), (7, 9), (8, 9), (5, 7), (5, 6), (6, 7)]:
            if not (cand[0] <= lo0 and hi0 <= cand[1]):
                continue
            test_sp = tuple(sorted((k, cand[0], cand[1]) if k == i else (k, a, b) for k, (a, b) in sp_dict.items()))
            test_item = (cid, tuple(phi_list), is_pos, tuple(shifts), test_sp, base_b2)
            expanded = expand_topo_item(d, test_item)
            if expanded and all(check_emb_at_cfg(cfg, d, ex) for ex in expanded):
                best = cand
                break
        sp_dict[i] = best

    # Remove trivial (5, 9) spoke constraints
    final_sp = tuple(sorted((k, lo, hi) for k, (lo, hi) in sp_dict.items() if not (lo == 5 and hi == 9)))
    cur_item = (cid, tuple(phi_list), is_pos, tuple(shifts), final_sp, base_b2)

    # 2. Try topological firstFan/lastFan widening on fan spokes not in phi_spokes
    for i in sorted(fan_spokes):
        if i in phi_spokes:
            continue
        rs = sorted({((hv - 1 - 2 * d) % 3) for hv in cur_item[1] if 1 + 2 * d <= hv < 1 + 5 * d and (hv - 1 - 2 * d) // 3 == i})
        L = link[i]
        if rs == [0] or rs == [2]:
            # Try keeping current r_topo, and if L==6 and rs==[0] also try r_topo=2 (lastFan)
            variants = [(cur_item[1], cur_item[5])]
            if L == 6 and rs == [0]:
                old_hv = 1 + 2 * d + 3 * i
                new_hv = 1 + 2 * d + 3 * i + 2
                old_k = 2 * d + 3 * i
                new_k = 2 * d + 3 * i + 2
                nphi = tuple(new_hv if hv == old_hv else hv for hv in cur_item[1])
                nb2 = tuple(sorted((new_k, a, b) if k == old_k else (k, a, b) for k, a, b in cur_item[5]))
                variants.append((nphi, nb2))
            widened = False
            for cand in [(6, 8), (6, 7), (7, 8)]:
                if not (cand[0] <= L <= cand[1]):
                    continue
                for vphi, vb2 in variants:
                    nsp = set_sp_iv(cur_item[4], i, cand[0], cand[1])
                    ti = (cur_item[0], vphi, cur_item[2], cur_item[3], nsp, vb2)
                    ex = expand_topo_item(d, ti)
                    if ex and all(check_emb_at_cfg(cfg, d, e) for e in ex):
                        cur_item = ti
                        widened = True
                        break
                if widened:
                    break
        elif rs == [0, 2] and L in (7, 8):
            nsp = set_sp_iv(cur_item[4], i, 7, 8)
            ti = (cur_item[0], cur_item[1], cur_item[2], cur_item[3], nsp, cur_item[5])
            ex = expand_topo_item(d, ti)
            if ex and all(check_emb_at_cfg(cfg, d, e) for e in ex):
                cur_item = ti

    # Sanity check: expanded items must all pass check_emb_at_cfg
    ex_final = expand_topo_item(d, cur_item)
    assert ex_final and all(check_emb_at_cfg(cfg, d, e) for e in ex_final), f"Invalid topo item {cur_item}"
    return cur_item


def rotate_topo_item(d: int, item: EmbWildItem, rot: int) -> EmbWildItem:
    """Rotate a topological EmbWildItem by +rot mod d (preserves validity identically!)."""
    cid, phi, is_pos, shs, sp, b2 = item

    def rot_hv(hv: int) -> int:
        if hv == 0:
            return 0
        if 1 <= hv <= d:
            return 1 + ((hv - 1 + rot) % d)
        if 1 + d <= hv < 1 + 2 * d:
            return 1 + d + ((hv - 1 - d + rot) % d)
        i, r = divmod(hv - 1 - 2 * d, 3)
        return 1 + 2 * d + 3 * ((i + rot) % d) + r

    def rot_k(k: int) -> int:
        if k < d:
            return (k + rot) % d
        if k < 2 * d:
            return d + ((k - d + rot) % d)
        i, r = divmod(k - 2 * d, 3)
        return 2 * d + 3 * ((i + rot) % d) + r

    nphi = tuple(rot_hv(hv) for hv in phi)
    nshs = tuple((sh + rot) % d if hv == 0 else sh for hv, sh in zip(phi, shs))
    nsp = tuple(sorted((rot_k(k), lo, hi) for k, lo, hi in sp))
    nb2 = tuple(sorted((rot_k(k), lo, hi) for k, lo, hi in b2))
    return (cid, nphi, is_pos, nshs, nsp, nb2)


def canonical_rot_key(d: int, item: EmbWildItem) -> Tuple[Tuple[CondIv, ...], EmbWildItem]:
    """Canonicalize an item's requirement set under D_{2d} (rotations + reflection) for deduplication."""
    # Rotate to min (sp, b2) across all rotations, and also check mirrored key!
    best_item = item
    best_req = tuple(sorted(item[4] + item[5]))
    for r in range(1, d):
        ri = rotate_topo_item(d, item, r)
        req = tuple(sorted(ri[4] + ri[5]))
        if req < best_req or (req == best_req and ri < best_item):
            best_req = req
            best_item = ri
    # Compute full D_{2d}-canonical req signature (including reflection when concrete fan lengths allow)
    # Use a sample link where all concrete fans are valid to check mirrored reqs:
    def mirror_req(req: Tuple[CondIv, ...]) -> Optional[Tuple[CondIv, ...]]:
        sp_d = {k: (lo, hi) for k, lo, hi in req if k < d}
        out = []
        for k, lo, hi in req:
            if k < d:
                out.append(((-k) % d, lo, hi))
            elif k < 2 * d:
                i = k - d
                out.append((d + (-(i + 1)) % d, lo, hi))
            else:
                i, r = divmod(k - 2 * d, 3)
                # Under reflection, r_topo=0 <-> r_topo=2, r_topo=1 <-> r_topo=1;
                # if exact L in {6,7,8}, r -> L-6-r
                if i in sp_d and sp_d[i][0] == sp_d[i][1] and 6 <= sp_d[i][0] <= 8:
                    L = sp_d[i][0]
                    nr = L - 6 - r
                else:
                    nr = 2 - r if r in (0, 2) else 1
                out.append((2 * d + 3 * ((-i) % d) + nr, lo, hi))
        return tuple(sorted(out))

    all_keys = []
    for r in range(d):
        ri = rotate_topo_item(d, item, r)
        req = tuple(sorted(ri[4] + ri[5]))
        all_keys.append(req)
        mreq = mirror_req(req)
        if mreq is not None:
            all_keys.append(mreq)
    return min(all_keys), best_item


# =============================================================================
# 2. Signed Rule Compilation (with Intra-Sector R2 Mutex -> Pure 2-Ball Projection!)
# =============================================================================

def norm_conds(raw: List[CondIv]) -> Optional[Tuple[CondIv, ...]]:
    by_k: Dict[int, Tuple[int, int]] = {}
    for k, lo, hi in raw:
        if k in by_k:
            lo = max(lo, by_k[k][0])
            hi = min(hi, by_k[k][1])
        if lo > hi:
            return None
        by_k[k] = (lo, hi)
    return tuple((k, lo, hi) for k, (lo, hi) in sorted(by_k.items()))


def compile_out_at_signed(d: int, i: int, p: v.Part3B, want_pos: bool) -> Optional[OutRule]:
    if p.nV != 0 or p.nU != d or len(p.subsU) != d:
        return None
    if want_pos and p.weight <= 0:
        return None
    if (not want_pos) and p.weight >= 0:
        return None
    w_abs = p.weight if p.weight > 0 else -p.weight
    raw: List[CondIv] = []
    for j, sb in enumerate(p.subsU):
        sj = (d - 2 + j) % d
        k = (i + sj) % d
        if not sb.sp.is_full():
            raw.append((k, sb.sp.lo, sb.sp.hi))
        if not sb.hat.is_full():
            raw.append((d + (k + d - 1) % d, sb.hat.lo, sb.hat.hi))
        if not all(f.is_full() for f in sb.fans):
            if sb.sp.lo == sb.sp.hi and 6 <= sb.sp.lo <= 8 and len(sb.fans) == sb.sp.lo - 5:
                raw.append((k, sb.sp.lo, sb.sp.lo))
                for fi, rf in enumerate(sb.fans):
                    if not rf.is_full():
                        raw.append((2 * d + 3 * k + fi, rf.lo, rf.hi))
            else:
                return None
    cs = norm_conds(raw)
    if cs is None:
        return None
    return (w_abs, cs)


def compile_out_rules_signed(d: int, rules: List[v.Part3B]) -> Tuple[List[OutRule], List[OutRule]]:
    """Returns (outPosRules, outNegRules) with positive magnitudes wAbs."""
    if not (5 <= d <= 8):
        return [], []
    out_pos: List[OutRule] = []
    out_neg: List[OutRule] = []
    for p in rules:
        for i in range(d):
            rp = compile_out_at_signed(d, i, p, want_pos=True)
            if rp is not None:
                out_pos.append(rp)
            rn = compile_out_at_signed(d, i, p, want_pos=False)
            if rn is not None:
                out_neg.append(rn)
    return out_pos, out_neg


def compile_in_at_deg_signed(
    d: int, i: int, target_deg: int, p: v.Part3B, want_pos: bool, keep_r2_tags: bool
) -> Optional[InRule]:
    L = p.nU
    if L != target_deg or p.nV != 0 or L > 8 or len(p.subsU) != L:
        return None
    if want_pos and p.weight <= 0:
        return None
    if (not want_pos) and p.weight >= 0:
        return None
    w_abs = p.weight if p.weight > 0 else -p.weight
    subs = p.subsU

    need_prev_fan = any(((L - 2 + j) % L == 1) and not all(f.is_full() for f in subs[j].fans) for j in range(L))
    need_prev_hat = any(((L - 2 + j) % L == 2) and not subs[j].hat.is_full() for j in range(L))
    need_next_fan = any(((L - 2 + j) % L == L - 1) and not all(f.is_full() for f in subs[j].fans) for j in range(L))
    need_next_hat = any(((L - 2 + j) % L == L - 1) and not subs[j].hat.is_full() for j in range(L))

    cases_prev = [(6, 6, 6), (7, 7, 7), (8, 8, 8)] if need_prev_fan else (
        [(5, 5, 5), (6, 6, 6), (7, 7, 7), (8, 9, 8)] if need_prev_hat else [None]
    )
    cases_next = [(6, 6, 6), (7, 7, 7), (8, 8, 8)] if need_next_fan else (
        [(5, 5, 5), (6, 9, 6)] if need_next_hat else [None]
    )

    im1 = (i + d - 1) % d
    im2 = (i + d - 2) % d
    ip1 = (i + 1) % d
    ip2 = (i + 2) % d
    d_clamp = min(d, 9)

    brs = []
    for cp in cases_prev:
        for cn in cases_next:
            raw: List[CondIv] = [(i, L, L)]
            if cp is not None:
                raw.append((im1, cp[0], cp[1]))
            if cn is not None:
                raw.append((ip1, cn[0], cn[1]))
            ok = True
            for j, sb in enumerate(subs):
                sj = (L - 2 + j) % L
                # Spoke
                if not sb.sp.is_full():
                    if sj == 0:
                        if not (sb.sp.lo <= d_clamp <= sb.sp.hi):
                            ok = False
                            break
                    elif sj == 1:
                        raw.append((im1, sb.sp.lo, sb.sp.hi))
                    elif sj == L - 1:
                        raw.append((ip1, sb.sp.lo, sb.sp.hi))
                    elif sj == 2:
                        raw.append((d + im1, sb.sp.lo, sb.sp.hi))
                    elif sj == L - 2:
                        raw.append((d + i, sb.sp.lo, sb.sp.hi))
                    else:
                        raw.append((2 * d + 3 * i + (sj - 3), sb.sp.lo, sb.sp.hi))
                # Hat
                if not sb.hat.is_full():
                    if sj == 0:
                        raw.append((ip2, sb.hat.lo, sb.hat.hi))
                    elif sj == 1:
                        raw.append((im2, sb.hat.lo, sb.hat.hi))
                    elif sj == L - 1:
                        assert cn is not None
                        tgt = (d + ip1) if cn[2] == 5 else (2 * d + 3 * ip1)
                        raw.append((tgt, sb.hat.lo, sb.hat.hi))
                    elif sj == 2:
                        assert cp is not None
                        tgt = (d + im2) if cp[2] == 5 else (2 * d + 3 * im1 + (cp[2] - 6))
                        raw.append((tgt, sb.hat.lo, sb.hat.hi))
                    else:
                        # R2 hat! Only allowed for positive rules (verified earlier: 0 neg rules touch R2!)
                        assert want_pos, "Negative rule touched R2 hat!"
                        if keep_r2_tags:
                            # Unique intra-sector R2 tag for (i, sj) -> exact same vertex 300 + r2BaseAt(i) + (sj-3)!
                            raw.append((5 * d + 10 * i + sj, sb.hat.lo, sb.hat.hi))
                # Fans
                if not all(f.is_full() for f in sb.fans):
                    if not (sb.sp.lo == sb.sp.hi and 6 <= sb.sp.lo <= 8 and len(sb.fans) == sb.sp.lo - 5):
                        ok = False
                        break
                    for fi, rf in enumerate(sb.fans):
                        if rf.is_full():
                            continue
                        if sj == 0:
                            if 6 <= d <= 8 and fi < d - 5:
                                raw.append(((i + 3 + fi) % d, rf.lo, rf.hi))
                            else:
                                ok = False
                                break
                        elif sj == 1:
                            if cp is not None and cp[0] == cp[1] and 6 <= cp[2] <= 8 and fi < cp[2] - 5:
                                tgt = (d + im2) if fi == 0 else (2 * d + 3 * im1 + (fi - 1))
                                raw.append((tgt, rf.lo, rf.hi))
                            else:
                                ok = False
                                break
                        elif sj == L - 1:
                            if cn is not None and cn[0] == cn[1] and 6 <= cn[2] <= 8 and fi < cn[2] - 5:
                                tgt = (2 * d + 3 * ip1 + (fi + 1)) if fi + 1 < cn[2] - 5 else (d + ip1)
                                raw.append((tgt, rf.lo, rf.hi))
                            else:
                                ok = False
                                break
                        else:
                            # R2 fan! Only allowed for positive rules!
                            assert want_pos, "Negative rule touched R2 fan!"
                            if keep_r2_tags:
                                # Unique intra-sector R2 fan tag (depends on i, sj, nf, fi)
                                raw.append((5 * d + 100 + 30 * i + 3 * sj + fi, rf.lo, rf.hi))
                    if not ok:
                        break
            if ok:
                cs = norm_conds(raw)
                if cs is not None:
                    brs.append(cs)
    if not brs:
        return None
    return (w_abs, tuple(brs))


def cond_lists_disjoint(cs1: Tuple[CondIv, ...], cs2: Tuple[CondIv, ...]) -> bool:
    # Both sorted by k
    i = j = 0
    n1, n2 = len(cs1), len(cs2)
    while i < n1 and j < n2:
        k1, lo1, hi1 = cs1[i]
        k2, lo2, hi2 = cs2[j]
        if k1 == k2:
            if hi1 < lo2 or hi2 < lo1:
                return True
            i += 1
            j += 1
        elif k1 < k2:
            i += 1
        else:
            j += 1
    return False


def in_rules_disjoint(r1: InRule, r2: InRule) -> bool:
    for cs1 in r1[1]:
        for cs2 in r2[1]:
            if not cond_lists_disjoint(cs1, cs2):
                return False
    return True


def build_mutex_cliques(rs: List[InRule]) -> List[List[InRule]]:
    rs_sorted = sorted(rs, key=lambda r: -r[0])
    cliques: List[List[InRule]] = []
    for r in rs_sorted:
        placed = False
        for clq in cliques:
            if all(in_rules_disjoint(r, x) for x in clq):
                clq.append(r)
                placed = True
                break
        if not placed:
            cliques.append([r])
    return cliques


def strip_r2_from_cliques(d: int, clqs: List[List[InRule]]) -> List[List[InRule]]:
    """Strip any k >= 5*d R2 tags AFTER mutex cliquing (100% sound over-approximation!)."""
    out_clqs = []
    for clq in clqs:
        nclq = []
        for w, brs in clq:
            nbrs = []
            for cs in brs:
                cs2 = tuple(c for c in cs if c[0] < 5 * d)
                if not cs2:
                    nbrs = [()]
                    break
                nbrs.append(cs2)
            # Deduplicate identical branches within rule
            nclq.append((w, tuple(dict.fromkeys(nbrs))))
        out_clqs.append(nclq)
    return out_clqs


def compile_in_buckets_signed(d: int, rules: List[v.Part3B]):
    """
    Returns:
      inPosClqBuckets[i][L] = list of 2-ball mutex cliques (with intra-sector R2 mutex preserved!)
      inNegBuckets[i][L]    = list of InRules (all 0 R2 vars!)
    """
    pos_clq_buckets = []
    neg_buckets = []
    for i in range(d):
        p_by_l: Dict[int, List[List[InRule]]] = {}
        n_by_l: Dict[int, List[InRule]] = {}
        for L in (5, 6, 7, 8):
            pr = [x for p in rules if (x := compile_in_at_deg_signed(d, i, L, p, True, True)) is not None]
            nr = [x for p in rules if (x := compile_in_at_deg_signed(d, i, L, p, False, False)) is not None]
            clqs = build_mutex_cliques(pr)
            clqs = strip_r2_from_cliques(d, clqs)
            p_by_l[L] = clqs
            n_by_l[L] = nr
        p_by_l[9] = []
        n_by_l[9] = []
        pos_clq_buckets.append(p_by_l)
        neg_buckets.append(n_by_l)
    return pos_clq_buckets, neg_buckets


# =============================================================================
# 3. Signed Witness-Free H9CircularDP Solver
# =============================================================================

IV_MASK = {}
for _lo in range(5, 10):
    for _hi in range(_lo, 10):
        _m = 0
        for _v in range(_lo, _hi + 1):
            _m |= 1 << (_v - 5)
        IV_MASK[(_lo, _hi)] = _m


def init_narrow_conds_link(d: int, link: Tuple[int, ...], cs: Tuple[CondIv, ...]) -> Optional[Tuple[CondIv, ...]]:
    out = []
    for k, lo, hi in cs:
        if k < d:
            lv = link[k]
            if not (lo <= lv <= hi):
                return None
        else:
            out.append((k, lo, hi))
    return tuple(out)


def mask_of_conds(d: int, cs: Sequence[CondIv]) -> int:
    m = 0
    for k, _, _ in cs:
        m |= 1 << (k - d)
    return m


def narrow_conds_mask(x: int, nm: int, cs: Tuple[CondIv, ...]) -> Optional[Tuple[CondIv, ...]]:
    out = []
    for c in cs:
        k, lo, hi = c
        if k == x:
            inter = nm & IV_MASK[(lo, hi)]
            if inter == 0:
                return None
            if inter == nm:
                continue
            out.append(c)
        else:
            out.append(c)
    return tuple(out)


class SignedH9Solver:
    def __init__(self, d: int, rules: List[v.Part3B], cp3125_s20: List[int]):
        self.d = d
        self.is_large = d >= 9
        self.need_bonus = 20 if d == 5 else 0
        self.thresh_base = 20 * (d - 6) if d >= 6 else 0
        self.cp3125 = cp3125_s20
        self.out_pos, self.out_neg = compile_out_rules_signed(d, rules)
        self.out_neg_clqs = build_mutex_cliques([(w, (cs,)) for w, cs in self.out_neg])
        self.in_pos_clq_b, self.in_neg_b = compile_in_buckets_signed(d, rules)

    def prepare_emb_entries(self, topo_embs: List[EmbWildItem]):
        entries = []
        for tidx, item in enumerate(topo_embs):
            for ex in expand_topo_item(self.d, item):
                _, _, _, _, sp, b2 = ex
                c5 = c6 = c7 = c8 = c9 = 0
                for _, lo, hi in sp:
                    if lo == hi:
                        if lo == 5: c5 += 1
                        elif lo == 6: c6 += 1
                        elif lo == 7: c7 += 1
                        elif lo == 8: c8 += 1
                        elif lo == 9: c9 += 1
                reqs = tuple(sorted(sp + b2))
                entries.append(((c5, c6, c7, c8, c9), reqs, tidx))
        return entries

    def collect_forbids(self, link: Tuple[int, ...], emb_entries, track_tidx: bool = False):
        d = self.d
        lc5 = link.count(5); lc6 = link.count(6); lc7 = link.count(7); lc8 = link.count(8); lc9 = link.count(9)
        fbs_seen: Dict[Tuple[CondIv, ...], int] = {}
        for (c5, c6, c7, c8, c9), reqs, tidx in emb_entries:
            if c5 > lc5 or c6 > lc6 or c7 > lc7 or c8 > lc8 or c9 > lc9:
                continue
            for rot in range(d):
                for is_rev in (False, True):
                    b2 = []
                    ok = True
                    for k, lo, hi in reqs:
                        if k < d:
                            lv = link[dih_idx_fast(d, rot, is_rev, k)]
                            if not (lo <= lv <= hi):
                                ok = False
                                break
                        else:
                            tk = dih_b2_coord(d, rot, is_rev, link, k)
                            if tk is None:
                                ok = False
                                break
                            b2.append((tk, lo, hi))
                    if ok:
                        if not b2:
                            return None, tidx  # Immediate spoke-only hit!
                        fb = tuple(sorted(b2))
                        if fb not in fbs_seen:
                            fbs_seen[fb] = tidx
        fbs = [(mask_of_conds(d, fb), fb, tidx) for fb, tidx in fbs_seen.items()]
        return fbs, None

    def check_word(self, link: Tuple[int, ...], emb_entries, max_fuel: int = 80, track_used: Optional[Set[int]] = None):
        """
        Returns (closed: bool, nodes: int, max_depth: int).
        If track_used is a set, records topoEmb indices that actually caused a forbid hit!
        """
        d = self.d
        is_large = self.is_large

        # Build initial sectors & outgoing/negative rules
        # For d <= 8:
        #   secs: list of (cap, sm, ub, clqs, neg_lb, neg_rules) with is_large=False (cap unused, neg_rules=[])
        #   ao:   list of (om, w, cs) containing BOTH out_pos AND in_neg!
        # For d >= 9:
        #   secs: list of (cap, sm, ub, clqs, neg_lb, neg_rules) with exact per-sector cap!
        #   ao:   []
        ao: List[Tuple[int, int, Tuple[CondIv, ...]]] = []
        out_lb = 0

        if not is_large:
            # Narrow out_pos
            for w, cs in self.out_pos:
                cs2 = init_narrow_conds_link(d, link, cs)
                if cs2 is None:
                    continue
                if not cs2:
                    out_lb += w
                else:
                    ao.append((mask_of_conds(d, cs2), w, cs2))
            # Narrow in_neg into ao / out_lb
            for i in range(d):
                L = link[i]
                for w, brs in self.in_neg_b[i][L]:
                    surv = []
                    forced = False
                    for cs in brs:
                        cs2 = init_narrow_conds_link(d, link, cs)
                        if cs2 is None:
                            continue
                        if not cs2:
                            forced = True
                            break
                        surv.append(cs2)
                    if forced:
                        out_lb += w
                    elif surv:
                        assert len(surv) == 1, f"Expected <=1 branch on concrete link for in_neg, got {len(surv)}"
                        ao.append((mask_of_conds(d, surv[0]), w, surv[0]))

            # Build uncapped positive sectors: d incoming sectors + 1 out_neg sector
            secs = []
            for i in range(d):
                L = link[i]
                clqs_t = []
                sm = 0
                ub = 0
                for clq in self.in_pos_clq_b[i][L]:
                    nclq = []
                    forced_w = None
                    for w, brs in clq:
                        surv = []
                        is_f = False
                        for cs in brs:
                            cs2 = init_narrow_conds_link(d, link, cs)
                            if cs2 is None:
                                continue
                            if not cs2:
                                is_f = True
                                break
                            surv.append(cs2)
                        if is_f:
                            forced_w = w
                            break
                        elif surv:
                            nclq.append((w, tuple(surv)))
                    if forced_w is not None:
                        clqs_t.append((0, [(forced_w, ((),))]))
                        ub += forced_w
                    elif nclq:
                        cm = 0
                        mw = 0
                        for w, brs2 in nclq:
                            if w > mw: mw = w
                            for cs2 in brs2:
                                cm |= mask_of_conds(d, cs2)
                        sm |= cm
                        ub += mw
                        clqs_t.append((cm, nclq))
                secs.append((999, sm, ub, clqs_t, 0, []))

            # Add out_neg as extra uncapped positive sector
            if self.out_neg_clqs:
                clqs_t = []
                sm = 0
                ub = 0
                for clq in self.out_neg_clqs:
                    nclq = []
                    forced_w = None
                    for w, brs in clq:
                        cs2 = init_narrow_conds_link(d, link, brs[0])
                        if cs2 is None:
                            continue
                        if not cs2:
                            forced_w = w
                            break
                        nclq.append((w, (cs2,)))
                    if forced_w is not None:
                        clqs_t.append((0, [(forced_w, ((),))]))
                        ub += forced_w
                    elif nclq:
                        cm = 0
                        mw = 0
                        for w, brs2 in nclq:
                            if w > mw: mw = w
                            for cs2 in brs2:
                                cm |= mask_of_conds(d, cs2)
                        sm |= cm
                        ub += mw
                        clqs_t.append((cm, nclq))
                if clqs_t:
                    secs.append((999, sm, ub, clqs_t, 0, []))

            # Early check before collecting forbids
            if self.need_bonus + sum(s[2] for s in secs) <= self.thresh_base + out_lb:
                return True, 0, 0
            if ao:
                ao, secs = self._cancel_out_in(ao, secs)
                if self.need_bonus + sum(s[2] for s in secs) <= self.thresh_base + out_lb:
                    return True, 0, 0

        else:
            # d >= 9: per-sector cap = cp3125(5-gram) AND per-sector in_neg!
            secs = []
            for i in range(d):
                idx5 = (
                    (link[(i - 2) % d] - 5) * 625
                    + (link[(i - 1) % d] - 5) * 125
                    + (link[i] - 5) * 25
                    + (link[(i + 1) % d] - 5) * 5
                    + (link[(i + 2) % d] - 5)
                )
                cap = self.cp3125[idx5]
                L = link[i]
                # Narrow per-sector in_neg
                neg_lb = 0
                neg_rules = []
                sm = 0
                for w, brs in self.in_neg_b[i][L]:
                    surv = []
                    forced = False
                    for cs in brs:
                        cs2 = init_narrow_conds_link(d, link, cs)
                        if cs2 is None:
                            continue
                        if not cs2:
                            forced = True
                            break
                        surv.append(cs2)
                    if forced:
                        neg_lb += w
                    elif surv:
                        assert len(surv) == 1
                        om = mask_of_conds(d, surv[0])
                        sm |= om
                        neg_rules.append((om, w, surv[0]))

                # Narrow per-sector in_pos cliques
                clqs_t = []
                pos_ub = 0
                pos_forced = 0
                for clq in self.in_pos_clq_b[i][L]:
                    nclq = []
                    forced_w = None
                    for w, brs in clq:
                        surv = []
                        is_f = False
                        for cs in brs:
                            cs2 = init_narrow_conds_link(d, link, cs)
                            if cs2 is None:
                                continue
                            if not cs2:
                                is_f = True
                                break
                            surv.append(cs2)
                        if is_f:
                            forced_w = w
                            break
                        elif surv:
                            nclq.append((w, tuple(surv)))
                    if forced_w is not None:
                        clqs_t.append((0, [(forced_w, ((),))]))
                        pos_ub += forced_w
                        pos_forced += forced_w
                    elif nclq:
                        cm = 0
                        mw = 0
                        for w, brs2 in nclq:
                            if w > mw: mw = w
                            for cs2 in brs2:
                                cm |= mask_of_conds(d, cs2)
                        sm |= cm
                        pos_ub += mw
                        clqs_t.append((cm, nclq))

                # Cancel singleton neg_rules against singleton pos clqs in same sector
                if neg_rules and clqs_t:
                    neg_rules, clqs_t, pos_ub = self._cancel_in_sector(neg_rules, clqs_t)

                # Check if sector is already frozen at cap:
                # even if ALL neg_rules fire, pos_forced - (neg_lb + sum_neg_rules) >= cap
                neg_max = neg_lb + sum(w for _, w, _ in neg_rules)
                raw_ub = pos_ub - neg_lb
                ub = cap if cap <= raw_ub else raw_ub
                if cap == 0 and neg_max == 0:
                    secs.append((0, 0, 0, [], 0, []))
                elif pos_forced - neg_max >= cap:
                    secs.append((cap, 0, cap, [(0, [(cap, ((),))])], 0, []))
                else:
                    secs.append((cap, sm, ub, clqs_t, neg_lb, neg_rules))

            if sum(s[2] for s in secs) <= self.thresh_base:
                return True, 0, 0

        # Collect forbids
        fbs, hit_tidx = self.collect_forbids(link, emb_entries)
        if fbs is None:
            if track_used is not None and hit_tidx is not None:
                track_used.add(hit_tidx)
            return True, 0, 0

        nodes = 0
        max_dep = 0

        def solve(depth: int, dom: Dict[int, int], cur_out_lb: int, cur_ao, cur_secs, cur_fbs) -> bool:
            nonlocal nodes, max_dep
            nodes += 1
            if depth > max_dep:
                max_dep = depth
            if self.need_bonus + sum(s[2] for s in cur_secs) <= self.thresh_base + cur_out_lb:
                return True
            if depth >= max_fuel:
                return False

            def step(x: int, nm: int) -> bool:
                if nm == 0:
                    return True
                x_bit = 1 << (x - d)
                # Narrow forbids
                nfbs = []
                for fm, fb, tidx in cur_fbs:
                    if (fm & x_bit) == 0:
                        nfbs.append((fm, fb, tidx))
                    else:
                        r = narrow_conds_mask(x, nm, fb)
                        if r is None:
                            continue
                        if not r:
                            if track_used is not None:
                                track_used.add(tidx)
                            return True
                        nfbs.append((fm, r, tidx))
                ndom = dom.copy()
                ndom[x] = nm
                # Narrow global ao (for d <= 8)
                nao = []
                nout_lb = cur_out_lb
                for om, w, cs in cur_ao:
                    if (om & x_bit) == 0:
                        nao.append((om, w, cs))
                    else:
                        r = narrow_conds_mask(x, nm, cs)
                        if r is None:
                            continue
                        if not r:
                            nout_lb += w
                        else:
                            nao.append((om, w, r))
                # Narrow sectors
                nsecs = []
                for cap, sm, ub, clqs, neg_lb, neg_rules in cur_secs:
                    if (sm & x_bit) == 0:
                        nsecs.append((cap, sm, ub, clqs, neg_lb, neg_rules))
                        continue
                    nclqs = []
                    pos_ub = 0
                    pos_forced = 0
                    for cm, clq in clqs:
                        if (cm & x_bit) == 0:
                            nclqs.append((cm, clq))
                            mw = max(w for w, _ in clq)
                            pos_ub += mw
                            if len(clq) == 1 and clq[0][1] == ((),):
                                pos_forced += clq[0][0]
                        else:
                            nclq2 = []
                            fw = None
                            for w, brs in clq:
                                if brs == ((),):
                                    fw = w
                                    break
                                nbrs = []
                                is_f = False
                                for cs in brs:
                                    r = narrow_conds_mask(x, nm, cs)
                                    if r is None:
                                        continue
                                    if not r:
                                        is_f = True
                                        break
                                    nbrs.append(r)
                                if is_f:
                                    fw = w
                                    break
                                elif nbrs:
                                    nclq2.append((w, tuple(nbrs)))
                            if fw is not None:
                                nclqs.append((0, [(fw, ((),))]))
                                pos_ub += fw
                                pos_forced += fw
                            elif nclq2:
                                nclqs.append((cm, nclq2))
                                pos_ub += max(w for w, _ in nclq2)
                    nneg_lb = neg_lb
                    nneg_rules = []
                    for om, w, cs in neg_rules:
                        if (om & x_bit) == 0:
                            nneg_rules.append((om, w, cs))
                        else:
                            r = narrow_conds_mask(x, nm, cs)
                            if r is None:
                                continue
                            if not r:
                                nneg_lb += w
                            else:
                                nneg_rules.append((om, w, r))
                    if is_large:
                        neg_max = nneg_lb + sum(w for _, w, _ in nneg_rules)
                        if pos_forced - neg_max >= cap:
                            nsecs.append((cap, 0, cap, [(0, [(cap, ((),))])], 0, []))
                        else:
                            raw_ub = pos_ub - nneg_lb
                            nub = cap if cap <= raw_ub else raw_ub
                            nsecs.append((cap, sm, nub, nclqs, nneg_lb, nneg_rules))
                    else:
                        nsecs.append((cap, sm, pos_ub, nclqs, 0, []))

                if (not is_large) and nao:
                    nao, nsecs = self._cancel_out_in(nao, nsecs)
                return solve(depth + 1, ndom, nout_lb, nao, nsecs, nfbs)

            # 1. Unit forbid propagation
            for _, fb, tidx in cur_fbs:
                if len(fb) == 1:
                    if track_used is not None:
                        track_used.add(tidx)
                    x, lo, hi = fb[0]
                    old_m = dom.get(x, 31)
                    return step(x, old_m & (31 - IV_MASK[(lo, hi)]))

            # 2. Pick branch candidate (exact mirror of H9CircularDP.pickBranchCand!)
            cand = self._pick_branch_cand(cur_ao, cur_secs, cur_fbs)
            if cand is None:
                return False
            x, lo, hi = cand
            old_m = dom.get(x, 31)
            cm = IV_MASK[(lo, hi)]
            if not step(x, old_m & cm):
                return False
            return step(x, old_m & (31 - cm))

        ok = solve(0, {}, out_lb, ao, secs, fbs)
        return ok, nodes, max_dep

    def _cancel_in_sector(self, neg_rules, clqs_t):
        new_neg = []
        clqs_mut = list(clqs_t)
        for om, w_out, cs in neg_rules:
            rem = w_out
            for idx in range(len(clqs_mut)):
                if rem == 0:
                    break
                cm, clq = clqs_mut[idx]
                if len(clq) == 1 and len(clq[0][1]) == 1 and (cm & om) == om and clq[0][1][0] == cs:
                    w_in = clq[0][0]
                    m = min(rem, w_in)
                    rem -= m
                    if w_in == m:
                        clqs_mut[idx] = None
                    else:
                        clqs_mut[idx] = (cm, [(w_in - m, (cs,))])
            clqs_mut = [x for x in clqs_mut if x is not None]
            if rem > 0:
                new_neg.append((om, rem, cs))
        pos_ub = sum(max(w for w, _ in clq) for _, clq in clqs_mut)
        return new_neg, clqs_mut, pos_ub

    def _cancel_out_in(self, ao, secs):
        secs_mut = [list(s) for s in secs]
        new_ao = []
        for om, w_out, cs in ao:
            rem = w_out
            for s in secs_mut:
                if rem == 0:
                    break
                if (s[1] & om) != om:
                    continue
                clqs = s[3]
                changed = False
                new_clqs = []
                for cm, clq in clqs:
                    if rem > 0 and len(clq) == 1 and len(clq[0][1]) == 1 and (cm & om) == om and clq[0][1][0] == cs:
                        w_in = clq[0][0]
                        m = min(rem, w_in)
                        rem -= m
                        changed = True
                        if w_in > m:
                            new_clqs.append((cm, [(w_in - m, (cs,))]))
                    else:
                        new_clqs.append((cm, clq))
                if changed:
                    s[3] = new_clqs
                    s[2] = sum(max(w for w, _ in clq) for _, clq in new_clqs)
            if rem > 0:
                new_ao.append((om, rem, cs))
        return new_ao, [tuple(s) for s in secs_mut]

    def _pick_branch_cand(self, ao, secs, fbs) -> Optional[CondIv]:
        d = self.d
        rvm = 0
        for om, _, _ in ao:
            rvm |= om
        for _, sm, _, _, _, _ in secs:
            rvm |= sm
        fb2_one = None
        fb3 = 0
        for fm, fb, _ in fbs:
            l = len(fb)
            if l == 2:
                b0 = (rvm & (1 << (fb[0][0] - d))) != 0
                b1 = (rvm & (1 << (fb[1][0] - d))) != 0
                if b0 and b1:
                    return fb[0]
                if b0 and fb2_one is None:
                    fb2_one = fb[0]
                elif b1 and fb2_one is None:
                    fb2_one = fb[1]
                fb3 |= fm
            elif l == 3:
                fb3 |= fm

        if self.is_large and fb2_one is not None:
            return fb2_one

        best_sc = 0
        best_c = None
        # Scan global ao
        for om, w, cs in ao:
            l = len(cs)
            base = w * 8 if l == 1 else (w * 4 if l == 2 else w * 2)
            max_sc = base if (om & fb3) == 0 else base + 12
            if max_sc > best_sc:
                for c in cs:
                    sc = base + (12 if (fb3 & (1 << (c[0] - d))) else 0)
                    if sc > best_sc:
                        best_sc = sc
                        best_c = c
        # Scan sectors (both pos clqs and per-sector neg rules)
        for _, sm, _, clqs, _, neg_rules in secs:
            if sm == 0:
                continue
            for om, w, cs in neg_rules:
                l = len(cs)
                base = w * 8 if l == 1 else (w * 4 if l == 2 else w * 2)
                max_sc = base if (om & fb3) == 0 else base + 12
                if max_sc > best_sc:
                    for c in cs:
                        sc = base + (12 if (fb3 & (1 << (c[0] - d))) else 0)
                        if sc > best_sc:
                            best_sc = sc
                            best_c = c
            for cm, clq in clqs:
                if cm == 0:
                    continue
                for w, brs in clq:
                    if brs == ((),):
                        continue
                    for cs in brs:
                        l = len(cs)
                        base = w * 6 if l == 1 else (w * 3 if l == 2 else w)
                        if base + 12 > best_sc:
                            for c in cs:
                                sc = base + (12 if (fb3 & (1 << (c[0] - d))) else 0)
                                if sc > best_sc:
                                    best_sc = sc
                                    best_c = c

        if best_c is not None:
            return best_c
        if fb2_one is not None:
            return fb2_one
        # Fallback: shortest forbid
        best_len = 999
        for _, fb, _ in fbs:
            l = len(fb)
            if l == 2:
                return fb[0]
            if 0 < l < best_len:
                best_len = l
                best_c = fb[0]
        return best_c


# =============================================================================
# 4. End-to-End Prototype Runner across d = 5..14
# =============================================================================

def run_degree(d: int, rules281_s20: List[v.Part3B], cp3125_s20: List[int], head633: List[v.ConfigSpec], active_set: Set[int]):
    t0 = time.time()
    cert_src = v.git_show(f"{v.BASE_4CA}/CertD{d:02d}.lean")
    parsed = v.parse_cert_shard(d, v.extract_lean_string(cert_src, f"certHexD{d:02d}"))

    # Filter to strict >0 words for d >= 9
    if d <= 8:
        words_with_embs = parsed
    else:
        words_with_embs = []
        for w, embs in parsed:
            cs = 20 * (6 - d) + sum(
                cp3125_s20[
                    (w[(i - 2) % d] - 5) * 625
                    + (w[(i - 1) % d] - 5) * 125
                    + (w[i] - 5) * 25
                    + (w[(i + 1) % d] - 5) * 5
                    + (w[(i + 2) % d] - 5)
                ]
                for i in range(d)
            )
            if cs > 0:
                words_with_embs.append((w, embs))

    # Extract & deduplicate topological EmbWildItems (with memoization on local spoke degrees!)
    by_key: Dict[Tuple[CondIv, ...], EmbWildItem] = {}
    key_freq: Counter = Counter()
    topo_cache: Dict[Tuple, Tuple[Tuple[CondIv, ...], EmbWildItem]] = {}
    for w, embs in words_with_embs:
        for emb in embs:
            cid, m, phi, sigma, shifts = emb
            assert cid in active_set
            # Local spoke signature that cert_emb_to_topo_item depends on:
            rel_sp = set()
            for hv in phi:
                if 1 <= hv <= d:
                    rel_sp.add(hv - 1)
                elif 1 + d <= hv < 1 + 2 * d:
                    i = hv - 1 - d
                    rel_sp.add(i)
                    rel_sp.add((i + 1) % d)
                elif 1 + 2 * d <= hv < 1 + 5 * d:
                    rel_sp.add((hv - 1 - 2 * d) // 3)
            cache_k = (cid, phi, sigma, shifts, tuple((i, w[i]) for i in sorted(rel_sp)))
            cached = topo_cache.get(cache_k)
            if cached is None:
                item = cert_emb_to_topo_item(d, w, head633[cid], emb)
                cached = canonical_rot_key(d, item)
                topo_cache[cache_k] = cached
            ckey, canon_item = cached
            key_freq[ckey] += 1
            if ckey not in by_key:
                by_key[ckey] = canon_item

    # Sort topoEmbs: spoke-only first, then highest frequency first (matches HEAD H9Deg heuristic!)
    raw_topo = [by_key[k] for k, _ in sorted(key_freq.items(), key=lambda kv: (len(by_key[kv[0]][5]) > 0, -kv[1]))]
    t_ext = time.time()

    solver = SignedH9Solver(d, rules281_s20, cp3125_s20)
    emb_entries = solver.prepare_emb_entries(raw_topo)

    # Pass 1: solve ALL words with raw_topo and track which topoEmbs are actually hit!
    used_tidx: Set[int] = set()
    failed = []
    tot_nodes = 0
    max_nodes_w = 0
    max_dep_all = 0
    words_needing_bb = 0
    for w, _ in words_with_embs:
        ok, nd, dep = solver.check_word(w, emb_entries, max_fuel=80, track_used=used_tidx)
        tot_nodes += nd
        if nd > 0:
            words_needing_bb += 1
        if nd > max_nodes_w:
            max_nodes_w = nd
        if dep > max_dep_all:
            max_dep_all = dep
        if not ok:
            failed.append(w)
    t_p1 = time.time()

    # Pass 2: prune to ONLY used_tidx (with fixpoint if branching order needs an extra forbid)
    for _ in range(3):
        pruned_topo = [raw_topo[i] for i in sorted(used_tidx)]
        pruned_entries = solver.prepare_emb_entries(pruned_topo)
        pruned_failed_words = []
        pruned_nodes = 0
        pruned_max_dep = 0
        for w, _ in words_with_embs:
            ok, nd, dep = solver.check_word(w, pruned_entries, max_fuel=80, track_used=None)
            pruned_nodes += nd
            if dep > pruned_max_dep:
                pruned_max_dep = dep
            if not ok:
                pruned_failed_words.append(w)
        if not pruned_failed_words or len(failed) > 0:
            break
        # Add all tids triggered on failed words back from Pass 1 (rare branch-order effect)
        for w in pruned_failed_words:
            solver.check_word(w, emb_entries, max_fuel=80, track_used=used_tidx)
    pruned_failed = len(pruned_failed_words)
    t_p2 = time.time()

    # Verify every expanded item of pruned_topo passes check_emb_at_cfg
    expanded_pruned = [ex for item in pruned_topo for ex in expand_topo_item(d, item)]
    assert all(check_emb_at_cfg(head633[ex[0]], d, ex) for ex in expanded_pruned)
    cids_used = sorted({item[0] for item in pruned_topo})
    assert all(c in active_set for c in cids_used)

    res = {
        "d": d,
        "words_strict_gt0": len(words_with_embs),
        "raw_topo_embs": len(raw_topo),
        "pruned_topo_embs": len(pruned_topo),
        "expanded_pruned_embs": len(expanded_pruned),
        "distinct_cids_pruned": len(cids_used),
        "cids_pruned": cids_used,
        "pass1_failed": len(failed),
        "pass2_failed": pruned_failed,
        "words_needing_bb": words_needing_bb,
        "pass2_total_nodes": pruned_nodes,
        "pass2_max_nodes_word": max_nodes_w,
        "pass2_max_depth": pruned_max_dep,
        "time_extract_s": round(t_ext - t0, 2),
        "time_pass1_s": round(t_p1 - t_ext, 2),
        "time_pass2_s": round(t_p2 - t_p1, 2),
        "failed_sample": [list(w) for w in failed[:5]],
    }
    print(
        f"d={d:2d}: words={len(words_with_embs):5d} | rawTopo={len(raw_topo):4d} -> prunedTopo={len(pruned_topo):4d} "
        f"(exp={len(expanded_pruned):4d}, cids={len(cids_used):3d}) | fail1={len(failed)} fail2={pruned_failed} | "
        f"bbWords={words_needing_bb:5d} nodes={pruned_nodes:7d} maxDep={pruned_max_dep:2d} | "
        f"t=({t_ext-t0:.1f}s/{t_p1-t_ext:.1f}s/{t_p2-t_p1:.1f}s)",
        flush=True,
    )
    return res, pruned_topo


def main():
    degs = [int(a) for a in sys.argv[1:]] if len(sys.argv) > 1 else list(range(5, 15))
    data586_src = v.git_show(f"{v.BASE_4CA}/DischargingData586.lean")
    rules281 = v.decode_rules_hex(v.extract_lean_string(data586_src, "rules281Hex"))
    rules281_s20 = [v.Part3B(p.nU, p.nV, p.weight // 126, p.subsU, p.subsV) for p in rules281]
    cp3125_4ca = v.decode_signed_hex6_array(v.extract_lean_string(data586_src, "cp3125Hex"))
    cp3125_s20 = [x // 126 for x in cp3125_4ca]
    cfgs586 = v.decode_cfgs_hex(v.extract_lean_string(data586_src, "activeCfgs586Hex"))
    active_set = {i for i, x in enumerate(cfgs586) if x is not None}
    head633 = v.parse_head_rsst633()

    all_res = {}
    all_topo = {}
    all_cids: Set[int] = set()
    for d in degs:
        res, pruned_topo = run_degree(d, rules281_s20, cp3125_s20, head633, active_set)
        all_res[d] = res
        all_topo[d] = pruned_topo
        all_cids.update(res["cids_pruned"])

    print("\n=== SUMMARY ACROSS TESTED DEGREES ===")
    tot_words = sum(r["words_strict_gt0"] for r in all_res.values())
    tot_pruned = sum(r["pruned_topo_embs"] for r in all_res.values())
    tot_exp = sum(r["expanded_pruned_embs"] for r in all_res.values())
    tot_fail = sum(r["pass2_failed"] for r in all_res.values())
    tot_nodes = sum(r["pass2_total_nodes"] for r in all_res.values())
    print(f"Degrees: {degs}")
    print(f"Total words (>0): {tot_words}")
    print(f"Total pruned topoEmbs: {tot_pruned} (expanded: {tot_exp})")
    print(f"Total distinct cfgIds used: {len(all_cids)} / 586")
    print(f"Total failed words: {tot_fail}")
    print(f"Total B&B nodes: {tot_nodes}")

    (OUT_DIR / "signed_h9_586_results.json").write_text(json.dumps(all_res, indent=2))
    # Also save pruned topoEmbs in JSON for downstream Lean prototype!
    topo_json = {
        str(d): [
            {
                "cid": it[0],
                "phi": list(it[1]),
                "isPos": it[2],
                "shifts": list(it[3]),
                "sp": [list(c) for c in it[4]],
                "b2": [list(c) for c in it[5]],
            }
            for it in items
        ]
        for d, items in all_topo.items()
    }
    (OUT_DIR / "signed_h9_586_topo_embs.json").write_text(json.dumps(topo_json))
    print(f"Saved results to {OUT_DIR / 'signed_h9_586_results.json'} and signed_h9_586_topo_embs.json")


if __name__ == "__main__":
    main()
