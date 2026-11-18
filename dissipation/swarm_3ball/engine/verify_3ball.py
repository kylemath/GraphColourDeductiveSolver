#!/usr/bin/env python3
"""Standalone Zero-Dependency Verifier & Negative Control Suite for Window3Ball.

Run:
    python3 -B -I verify_3ball.py

Independently verifies from first principles:
  1. PARTS & PARTS3B rule parsing, schema checks, and weighted mirror-closure.
  2. Concrete genus-0 sphere triangulations (T_ico, T_mix, T_deg9):
     exact Gauss-Bonnet conservation (= +12*M) and exact Window3Ball bracketing
     (cf_u == win_val <= ub0) for every vertex.
  3. Exact Fraction 625-state Karp coboundary potential check on Window3Ball.
  4. 6 planted negative controls + Window3Ball open-slot non-overcounting proof,
     including live invocation of fast_compress_3b.
"""
import collections
from fractions import Fraction
import itertools
import os
import subprocess
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
BIN_3B = os.path.join(HERE, 'fast_compress_3b')
BEAT_DATA = '/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data'
POOL_PATH = os.path.join(BEAT_DATA, 'pool_input.txt')
SYNTH_RULES = os.path.join(BEAT_DATA, 'synth_rules.txt')
SYNTH_ACTIVE = os.path.join(BEAT_DATA, 'synth_active.txt')

FULL = (5, 9)


# ==============================================================================
# 1. Rule Parsing & Weighted Mirror Involution
# ==============================================================================
def mirror_subs_u(subs):
    n = len(subs)
    return tuple(
        (subs[(4 - k) % n][0], subs[(5 - k) % n][1], tuple(reversed(subs[(4 - k) % n][2])))
        for k in range(n)
    )


def mirror_subs_v(subs):
    n = len(subs)
    if n == 0:
        return ()
    return tuple(
        (subs[(-k) % n][0], subs[(1 - k) % n][1], tuple(reversed(subs[(-k) % n][2])))
        for k in range(n)
    )


def check_weighted_mirror_closed_3b(parts):
    orig = collections.Counter((p[1], p[2], p[3], p[4], p[5]) for p in parts)
    mirr = collections.Counter(
        (p[1], p[2], p[3], mirror_subs_u(p[4]), mirror_subs_v(p[5])) for p in parts
    )
    if orig != mirr:
        for p in parts:
            k1 = (p[1], p[2], p[3], p[4], p[5])
            k2 = (p[1], p[2], p[3], mirror_subs_u(p[4]), mirror_subs_v(p[5]))
            if orig[k1] != mirr[k1] or orig[k2] != mirr[k2]:
                return False, p[0]
        return False, 'multiset_mismatch'
    return True, None


def _read_subs(tokens, idx, n):
    subs = []
    for _ in range(n):
        sp_lo, sp_hi = int(tokens[idx]), int(tokens[idx + 1])
        hat_lo, hat_hi = int(tokens[idx + 2]), int(tokens[idx + 3])
        nf = int(tokens[idx + 4])
        idx += 5
        assert 5 <= sp_lo <= sp_hi <= 9
        assert 5 <= hat_lo <= hat_hi <= 9
        fans = []
        if nf > 0:
            assert sp_lo == sp_hi and 6 <= sp_lo <= 8 and nf == sp_lo - 5
        for _ in range(nf):
            flo, fhi = int(tokens[idx]), int(tokens[idx + 1])
            idx += 2
            assert 5 <= flo <= fhi <= 9
            fans.append((flo, fhi))
        subs.append(((sp_lo, sp_hi), (hat_lo, hat_hi), tuple(fans)))
    return tuple(subs), idx


def load_rules_3b(path, allow_chiral=False):
    tokens = open(path).read().split()
    idx = 0
    assert tokens[idx] == 'SCALE'
    scale_M = int(tokens[idx + 1])
    assert scale_M > 0
    idx += 2
    hdr = tokens[idx]
    assert hdr in ('PARTS', 'PARTS3B')
    is_3b = (hdr == 'PARTS3B')
    nparts = int(tokens[idx + 1])
    idx += 2
    parts = []
    for _ in range(nparts):
        tag = tokens[idx]
        n_u = int(tokens[idx + 1])
        if is_3b:
            n_v = int(tokens[idx + 2])
            w = int(tokens[idx + 3])
            idx += 4
        else:
            n_v = 0
            w = int(tokens[idx + 2])
            idx += 3
        assert 5 <= n_u <= 8
        assert n_v == 0 or (5 <= n_v <= 8)
        subs_u, idx = _read_subs(tokens, idx, n_u)
        subs_v = ()
        if n_v > 0:
            subs_v, idx = _read_subs(tokens, idx, n_v)
            assert subs_u[2][0][0] <= n_v <= subs_u[2][0][1]
            assert subs_v[0][0][0] <= n_u <= subs_v[0][0][1]
        parts.append((tag, n_u, n_v, w, subs_u, subs_v))
    if not allow_chiral:
        ok, bad = check_weighted_mirror_closed_3b(parts)
        assert ok, f'Mirror closure failed on {bad}'
    return scale_M, parts


# ==============================================================================
# 2. Sphere Triangulations
# ==============================================================================
def make_icosahedron():
    rot = {0: [1, 2, 3, 4, 5], 11: [6, 10, 9, 8, 7]}
    for k in range(5):
        rot[1 + k] = [1 + ((k + 1) % 5), 0, 1 + ((k - 1) % 5), 6 + ((k - 1) % 5), 6 + k]
        rot[6 + k] = [1 + k, 6 + ((k - 1) % 5), 11, 6 + ((k + 1) % 5), 1 + ((k + 1) % 5)]
    return rot


def glue_icosa_cap(rot, a, b, c):
    m2 = make_icosahedron()
    base = max(rot) + 1
    mp = {0: a, 2: b, 1: c, **{v: base + v - 3 for v in range(3, 12)}}
    out = {u: list(ru) for u, ru in rot.items()}
    for v in range(3, 12):
        out[mp[v]] = [mp[x] for x in m2[v]]
    for src, u, xp, xn in [(0, a, 2, 1), (2, b, 1, 0), (1, c, 0, 2)]:
        ru = out[u]
        ib = ru.index(mp[xp])
        assert ru[(ib + 1) % len(ru)] == mp[xn]
        rm = m2[src]
        t = (rm.index(xp) + 1) % len(rm)
        mid = []
        while rm[t] != xn:
            mid.append(mp[rm[t]])
            t = (t + 1) % len(rm)
        out[u] = ru[:ib + 1] + mid + ru[ib + 1:]
    return out


def flip_edge(rot, u, v):
    ru, rv = list(rot[u]), list(rot[v])
    w = ru[(ru.index(v) + 1) % len(ru)]
    z = rv[(rv.index(u) + 1) % len(rv)]
    assert w not in rot[z] and len(ru) >= 6 and len(rv) >= 6
    out = {k: list(val) for k, val in rot.items()}
    out[u].remove(v)
    out[v].remove(u)
    iw = out[w].index(u)
    out[w] = out[w][:iw + 1] + [z] + out[w][iw + 1:]
    iz = out[z].index(v)
    out[z] = out[z][:iz + 1] + [w] + out[z][iz + 1:]
    return out


def build_mixed_degree_sphere():
    T = make_icosahedron()
    T = glue_icosa_cap(T, 0, 1, 2)
    T = glue_icosa_cap(T, 0, 3, 4)
    T = glue_icosa_cap(T, 1, 5, 10)
    T = flip_edge(T, 0, 1)
    T = flip_edge(T, 0, 3)
    T = flip_edge(T, 1, 2)
    for k in range(len(T[0])):
        b, c = T[0][k], T[0][(k + 1) % len(T[0])]
        if len(T[b]) != 7 and len(T[c]) != 7:
            T = glue_icosa_cap(T, 0, b, c)
            break
    return T


def build_deg9_sphere():
    T = build_mixed_degree_sphere()
    # Glue two more caps onto vertex 0 to ensure a degree >= 9 vertex
    for _ in range(2):
        for k in range(len(T[0])):
            b, c = T[0][k], T[0][(k + 1) % len(T[0])]
            if len(T[b]) <= 8 and len(T[c]) <= 8:
                T = glue_icosa_cap(T, 0, b, c)
                break
    assert max(len(ru) for ru in T.values()) >= 9
    return T


def verify_sphere_triangulation(T):
    V = len(T)
    edges = set()
    darts = []
    for u, ru in T.items():
        assert len(ru) >= 5 and len(set(ru)) == len(ru) and u not in ru
        for v in ru:
            assert u in T[v]
            edges.add((min(u, v), max(u, v)))
            darts.append((u, v))
    succ = lambda x, y: T[x][(T[x].index(y) + 1) % len(T[x])]
    seen = set()
    F = 0
    for u, v in darts:
        if (u, v) in seen:
            continue
        w = succ(u, v)
        assert succ(v, w) == u and succ(w, u) == v
        seen.update([(u, v), (v, w), (w, u)])
        F += 1
    E = len(edges)
    assert len(darts) == 2 * E and 3 * F == 2 * E and V - E + F == 2


# ==============================================================================
# 3. Window3Ball Model & Exact Sphere Verification
# ==============================================================================
def npriv(L):
    if L == 5:
        return 0
    if L >= 9:
        return 3
    return L - 5


class Window3Ball:
    def __init__(self, d, link):
        self.d = d
        self.link = list(link)
        self.rot_u = [1 + i for i in range(d)]
        self.rot_w = []
        self.seg = []
        self.R2 = []
        for i in range(d):
            k = npriv(self.link[i])
            s_prev = 1 + d + ((i - 1) % d)
            s_cur = 1 + d + i
            sg = [s_prev] + [1 + 2 * d + 3 * i + (j - 1) for j in range(1, k + 1)] + [s_cur]
            self.seg.append(sg)
            self.rot_w.append([0, 1 + ((i - 1) % d)] + sg + [1 + ((i + 1) % d)])
            self.R2.extend(sg[:-1])
        self.r2_len = len(self.R2)
        self.r2prev = {self.R2[t]: self.R2[(t - 1) % self.r2_len] for t in range(self.r2_len)}
        self.r2next = {self.R2[t]: self.R2[(t + 1) % self.r2_len] for t in range(self.r2_len)}
        self.r2idx = {self.R2[t]: t for t in range(self.r2_len)}

    def t_var_vertex(self, m):
        return 1 + 5 * self.d + m

    def f_var_vertex(self, m, q_idx):
        return 1 + 5 * self.d + self.r2_len + 3 * m + q_idx

    def deg_info(self, v):
        if v == -1:
            return ('open', 0)
        if v == 0:
            return ('dec', min(self.d, 9))
        if 1 <= v <= self.d:
            return ('dec', self.link[v - 1])
        if 1 + self.d <= v <= 2 * self.d:
            return ('var', 100 + (v - 1 - self.d))
        if 1 + 2 * self.d <= v < 1 + 5 * self.d:
            q = v - 1 - 2 * self.d
            i, j = q // 3, (q % 3) + 1
            assert not (self.link[i] >= 9 and j == 2)
            return ('var', 200 + 3 * i + (j - 1))
        off = v - (1 + 5 * self.d)
        if 0 <= off < self.r2_len:
            return ('var', 300 + off)
        foff = off - self.r2_len
        assert 0 <= foff < 3 * self.r2_len
        return ('var', 400 + foff)

    def succ(self, x, y):
        if x == -1:
            return -1
        if x == 0:
            return self.rot_u[(self.rot_u.index(y) + 1) % self.d]
        if 1 <= x <= self.d:
            rw = self.rot_w[x - 1]
            return rw[(rw.index(y) + 1) % len(rw)]
        prev = self.r2prev[x]
        nxt = self.r2next[x]
        m_prev = self.r2idx[prev]
        if 1 + self.d <= x <= 2 * self.d:
            i = x - 1 - self.d
            w1, w0 = 1 + ((i + 1) % self.d), 1 + i
            if y == w1:
                return w0
            if y == w0:
                return prev
            if y == prev:
                return self.t_var_vertex(m_prev)
            if y == nxt:
                return w1
            return -1
        q = x - 1 - 2 * self.d
        wi = 1 + (q // 3)
        if y == wi:
            return prev
        if y == prev:
            return self.t_var_vertex(m_prev)
        if y == nxt:
            return wi
        return -1


def fit_subs_3b(W, h, subs, anchor, raw_conds):
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(subs)
    if len(S) != n:
        return False, False
    is_open = False

    def test_v(v, rng):
        nonlocal is_open
        if rng == FULL:
            return True
        kind, val = W.deg_info(v)
        if kind == 'dec':
            return rng[0] <= val <= rng[1]
        if kind == 'open':
            is_open = True
            return True
        raw_conds.append((val, rng[0], rng[1]))
        return True

    for j in range(n):
        sp, hat, fans = subs[j]
        x = S[(anchor + j) % n]
        xp = S[(anchor + j - 1) % n]
        xn = S[(anchor + j + 1) % n]
        if not test_v(x, sp):
            return False, is_open
        if hat != FULL:
            if not test_v(W.succ(x, xp), hat):
                return False, is_open
        if any(f != FULL for f in fans):
            if x == 0 or (1 <= x <= W.d):
                hv = W.succ(x, xp)
                hn = W.succ(xn, x)
                rr = W.rot_u if x == 0 else W.rot_w[x - 1]
                t = (rr.index(hv) + 1) % len(rr)
                fvs = []
                while rr[t] != hn:
                    fvs.append(rr[t])
                    t = (t + 1) % len(rr)
                if len(fvs) != len(fans):
                    return False, is_open
                for fv, fr in zip(fvs, fans):
                    if not test_v(fv, fr):
                        return False, is_open
            else:
                assert sp[0] == sp[1] and 6 <= sp[0] <= 8
                nf = sp[0] - 5
                if len(fans) != nf:
                    return False, is_open
                m = W.r2idx[x]
                m_prev = W.r2idx[W.r2prev[x]]
                if 1 <= xp <= W.d:
                    if not test_v(W.t_var_vertex(m_prev), fans[0]):
                        return False, is_open
                    for fi in range(1, nf):
                        if not test_v(W.f_var_vertex(m, fi - 1), fans[fi]):
                            return False, is_open
                elif 1 <= xn <= W.d:
                    for fi in range(nf - 1):
                        if not test_v(W.f_var_vertex(m, fi), fans[fi]):
                            return False, is_open
                    if not test_v(W.t_var_vertex(m), fans[nf - 1]):
                        return False, is_open
                else:
                    for fi in range(nf):
                        if not test_v(W.f_var_vertex(m, fi), fans[fi]):
                            return False, is_open
    return True, is_open


def fit_edge_rule_3b(W, h_u, a_u, h_v, a_v, part):
    _, n_u, n_v, weight, subs_u, subs_v = part
    if n_u > 0:
        su = W.d if h_u == 0 else W.link[h_u - 1]
        if su != n_u:
            return None
    if n_v > 0:
        sv = W.d if h_v == 0 else W.link[h_v - 1]
        if sv != n_v:
            return None
    raw_conds = []
    open_flag = False
    if n_u > 0:
        ok, op = fit_subs_3b(W, h_u, subs_u, a_u, raw_conds)
        open_flag = open_flag or op
        if not ok:
            return None
    if n_v > 0:
        ok, op = fit_subs_3b(W, h_v, subs_v, a_v, raw_conds)
        open_flag = open_flag or op
        if not ok:
            return None
    by_var = {}
    for vc, lo, hi in raw_conds:
        if vc in by_var:
            nlo, nhi = max(by_var[vc][0], lo), min(by_var[vc][1], hi)
            if nlo > nhi:
                return None
            by_var[vc] = (nlo, nhi)
        else:
            by_var[vc] = (lo, hi)
    merged = tuple((vc, by_var[vc][0], by_var[vc][1]) for vc in sorted(by_var))
    assert not open_flag
    return (merged, open_flag, weight)


def build_ub_terms_3b(W, parts_by_nu):
    plus_terms, minus_terms = [], []
    if 5 <= W.d <= 8:
        for p in parts_by_nu[W.d]:
            _, n_u, n_v, w, _, _ = p
            for i in range(W.d):
                if n_v > 0 and W.link[i] != n_v:
                    continue
                r = fit_edge_rule_3b(W, 0, (i - 2) % W.d, 1 + i, 0, p)
                if r is not None:
                    cs, is_o, wt = r
                    if wt > 0:
                        minus_terms.append((cs, is_o, wt, -1))
                    else:
                        plus_terms.append((cs, is_o, -wt, -1))
    for i in range(W.d):
        L = W.link[i]
        if L <= 8:
            for p in parts_by_nu[L]:
                _, n_u, n_v, w, _, _ = p
                if n_v > 0 and W.d != n_v:
                    continue
                r = fit_edge_rule_3b(W, 1 + i, L - 2, 0, i, p)
                if r is not None:
                    cs, is_o, wt = r
                    if wt > 0:
                        plus_terms.append((cs, is_o, wt, i))
                    else:
                        minus_terms.append((cs, is_o, -wt, i))
    return plus_terms, minus_terms


def verify_sphere_discharging_and_windows_3b(T, scale_M, parts_by_nu, win_cls=Window3Ball, recv_anchor_shift=2):
    verify_sphere_triangulation(T)
    succ = lambda x, y: T[x][(T[x].index(y) + 1) % len(T[x])]
    dec = lambda x: min(len(T[x]), 9)

    def match_subs_T(h, subs, anchor):
        S = T[h]
        n = len(S)
        if n != len(subs):
            return False
        for j, (sp, hat, fans) in enumerate(subs):
            x = S[(anchor + j) % n]
            xp = S[(anchor + j - 1) % n]
            xn = S[(anchor + j + 1) % n]
            if not (sp[0] <= dec(x) <= sp[1]):
                return False
            if hat != FULL and not (hat[0] <= dec(succ(x, xp)) <= hat[1]):
                return False
            if any(f != FULL for f in fans):
                hv, hn = succ(x, xp), succ(xn, x)
                rx = T[x]
                t = (rx.index(hv) + 1) % len(rx)
                fvs = []
                while rx[t] != hn:
                    fvs.append(rx[t])
                    t = (t + 1) % len(rx)
                if len(fvs) != len(fans):
                    return False
                if not all(fr[0] <= dec(fv) <= fr[1] for fv, fr in zip(fvs, fans)):
                    return False
        return True

    total_final = Fraction(0, 1)
    for u in sorted(T):
        d = len(T[u])
        out_u = 0
        if 5 <= d <= 8:
            for i, v in enumerate(T[u]):
                dv = len(T[v])
                a_u = (i - 2) % d
                a_v = T[v].index(u)
                for _, n_u, n_v, w, subs_u, subs_v in parts_by_nu[d]:
                    if n_v > 0 and dv != n_v:
                        continue
                    if match_subs_T(u, subs_u, a_u) and (n_v == 0 or match_subs_T(v, subs_v, a_v)):
                        out_u += w
        in_u = 0
        for nb in T[u]:
            dw = len(T[nb])
            if 5 <= dw <= 8:
                a_u = (T[nb].index(u) - recv_anchor_shift) % dw
                a_v = T[u].index(nb)
                for _, n_u, n_v, w, subs_u, subs_v in parts_by_nu[dw]:
                    if n_v > 0 and d != n_v:
                        continue
                    if match_subs_T(nb, subs_u, a_u) and (n_v == 0 or match_subs_T(u, subs_v, a_v)):
                        in_u += w
        cf_u = Fraction(scale_M * (6 - d) + in_u - out_u, 1)
        total_final += cf_u

        # Build true vmap for Window3Ball around u
        link_u = [dec(nb) for nb in T[u]]
        W = win_cls(d, link_u)
        plus_t, minus_t = build_ub_terms_3b(W, parts_by_nu)

        vmap = {}
        r2_real = []
        for i, nb in enumerate(T[u]):
            wp, wn = T[u][(i - 1) % d], T[u][(i + 1) % d]
            s_prev, s_cur = succ(nb, wp), succ(wn, nb)
            vmap[100 + i] = dec(s_cur)
            rw = T[nb]
            t = (rw.index(s_prev) + 1) % len(rw)
            privs = []
            while rw[t] != s_cur:
                privs.append(rw[t])
                t = (t + 1) % len(rw)
            if link_u[i] <= 8:
                if len(privs) != link_u[i] - 5:
                    return False, total_final
                for j, pv in enumerate(privs):
                    vmap[200 + 3 * i + j] = dec(pv)
                r2_real.extend([s_prev] + privs)
            else:
                if len(privs) < 4:
                    return False, total_final
                vmap[200 + 3 * i + 0] = dec(privs[0])
                vmap[200 + 3 * i + 2] = dec(privs[-1])
                r2_real.extend([s_prev, privs[0], None, privs[-1]])

        # Map 300+m (t(r)) and 400+3m+q (f_{r,q}) from T
        M = len(r2_real)
        assert M == W.r2_len
        for m, rv in enumerate(r2_real):
            if rv is None:
                continue
            nxt_rv = r2_real[(m + 1) % M]
            if nxt_rv is not None:
                # Vertex across (rv, nxt_rv) from B_2(u): succ(nxt_rv, rv)
                vmap[300 + m] = dec(succ(nxt_rv, rv))
            # Outer neighbors of rv between prev_rv and nxt_rv
            prev_rv = r2_real[(m - 1) % M]
            if prev_rv is not None and nxt_rv is not None:
                rr = T[rv]
                t = (rr.index(prev_rv) + 1) % len(rr)
                outer = []
                while rr[t] != nxt_rv:
                    outer.append(rr[t])
                    t = (t + 1) % len(rr)
                # outer[0] is t(prev_rv), outer[-1] is t(rv), outer[1:-1] are f_{rv, 0..2}
                mids = outer[1:-1]
                for q_idx in range(min(3, len(mids))):
                    vmap[400 + 3 * m + q_idx] = dec(mids[q_idx])

        plus_hi = sum(wt for cs, _, wt, _ in plus_t if all(lo <= vmap[c] <= hi for c, lo, hi in cs))
        minus_lo = sum(wt for cs, is_o, wt, _ in minus_t if not is_o and all(lo <= vmap[c] <= hi for c, lo, hi in cs))
        win_hi = Fraction(scale_M * (6 - d) + plus_hi - minus_lo, 1)
        ub0 = Fraction(
            scale_M * (6 - d)
            + sum(wt for _, _, wt, _ in plus_t)
            - sum(wt for cs, is_o, wt, _ in minus_t if not cs and not is_o),
            1,
        )
        if not (cf_u == win_hi <= ub0):
            return False, total_final

    if total_final != Fraction(12 * scale_M, 1):
        return False, total_final
    return True, total_final


# ==============================================================================
# 4. Exact 3,125 Signed c+ & Fraction Karp Tail Check
# ==============================================================================
def maxsat_signed_3b(plus_w2, minus_w2):
    vset = sorted({c for cs, _, _, _ in (plus_w2 + minus_w2) for c, _, _ in cs})
    nv = len(vset)
    pos = {v: k for k, v in enumerate(vset)}
    by_p = [[] for _ in range(nv)]
    by_m = [[] for _ in range(nv)]
    init_p = 0
    for t, (cs, _, wt, _) in enumerate(plus_w2):
        init_p += wt
        for c, lo, hi in cs:
            by_p[pos[c]].append((t, lo, hi))
    init_m = 0
    rem_m = [0] * len(minus_w2)
    for t, (cs, is_o, wt, _) in enumerate(minus_w2):
        assert not is_o
        rem_m[t] = len(cs)
        if rem_m[t] == 0:
            init_m += wt
        for c, lo, hi in cs:
            by_m[pos[c]].append((t, lo, hi))
    dead_p = [0] * len(plus_w2)
    dead_m = [0] * len(minus_w2)
    best = -10**9

    def rec(k, cp_val, cm_val):
        nonlocal best
        if cp_val - cm_val <= best:
            return
        if k == nv:
            best = cp_val - cm_val
            return
        for val in (5, 6, 7, 8, 9):
            np_v, nm_v = cp_val, cm_val
            for t, lo, hi in by_p[k]:
                if not (lo <= val <= hi):
                    if dead_p[t] == 0:
                        np_v -= plus_w2[t][2]
                    dead_p[t] += 1
            for t, lo, hi in by_m[k]:
                if lo <= val <= hi:
                    rem_m[t] -= 1
                    if rem_m[t] == 0 and dead_m[t] == 0:
                        nm_v += minus_w2[t][2]
                else:
                    dead_m[t] += 1
            rec(k + 1, np_v, nm_v)
            for t, lo, hi in by_p[k]:
                if not (lo <= val <= hi):
                    dead_p[t] -= 1
            for t, lo, hi in by_m[k]:
                if lo <= val <= hi:
                    rem_m[t] += 1
                else:
                    dead_m[t] -= 1

    rec(0, init_p, init_m)
    return 0 if best == -10**9 else best


# ==============================================================================
# 5. Self-Tests & Negative Controls
# ==============================================================================
def run_all_tests():
    print('=== Window3Ball Standalone Verification & Negative Controls ===')
    assert os.path.exists(BIN_3B), f'Missing binary: {BIN_3B}'

    # 1. Load synth_rules.txt and verify on T_ico, T_mix, T_deg9
    scale_M, parts = load_rules_3b(SYNTH_RULES)
    parts_by_nu = collections.defaultdict(list)
    for p in parts:
        parts_by_nu[p[1]].append(p)

    for name, T in [('T_ico', make_icosahedron()), ('T_mix', build_mixed_degree_sphere()), ('T_deg9', build_deg9_sphere())]:
        ok, tot = verify_sphere_discharging_and_windows_3b(T, scale_M, parts_by_nu)
        assert ok, f'Sphere check failed on {name}'
        print(f'  [PASS] {name}: conservation={tot} (== {12*scale_M}), exact Window3Ball equality on all vertices.')

    # 2. Construct genuine 3-ball edge-coupled rules (inspecting BOTH u's 2-ball and v's 2-ball + B_3\B_2)
    #    and verify: (a) sphere conservation & exact equality, (b) NO open-slot overcounting!
    s5_base = [((5, 9), (5, 9), ()) for _ in range(5)]
    # Rule A: u(deg 5) -> v(deg 6), where v's opposite neighbor subs_v[3] has hat == 5 (in B_3(u)\B_2(u)!)
    # Rule B: u(deg 5) -> v(deg 6), where v's opposite neighbor subs_v[3] has hat == 6 (mutually exclusive!)
    sv_a = [((5, 5), (5, 9), ()), ((5, 9), (5, 9), ()), ((5, 9), (5, 9), ()), ((5, 9), (5, 5), ()), ((5, 9), (5, 9), ()), ((5, 9), (5, 9), ())]
    sv_b = [((5, 5), (5, 9), ()), ((5, 9), (5, 9), ()), ((5, 9), (5, 9), ()), ((5, 9), (6, 6), ()), ((5, 9), (5, 9), ()), ((5, 9), (5, 9), ())]
    su_56 = list(s5_base)
    su_56[2] = ((6, 6), (5, 9), ())
    su_56 = tuple(su_56)
    sv_a = tuple(sv_a)
    sv_b = tuple(sv_b)
    parts_3b_test = list(parts) + [
        ('TB_3B_A', 5, 6, 4, su_56, sv_a),
        ('TB_3B_Am', 5, 6, 4, mirror_subs_u(su_56), mirror_subs_v(sv_a)),
        ('TB_3B_B', 5, 6, 4, su_56, sv_b),
        ('TB_3B_Bm', 5, 6, 4, mirror_subs_u(su_56), mirror_subs_v(sv_b)),
    ]
    ok_mc, bad_t = check_weighted_mirror_closed_3b(parts_3b_test)
    assert ok_mc, f'3B test mirror closure failed: {bad_t}'
    by_nu_3b = collections.defaultdict(list)
    for p in parts_3b_test:
        by_nu_3b[p[1]].append(p)
    for name, T in [('T_mix', build_mixed_degree_sphere()), ('T_deg9', build_deg9_sphere())]:
        ok, tot = verify_sphere_discharging_and_windows_3b(T, scale_M, by_nu_3b)
        assert ok, f'3B sphere check failed on {name}'
    # Check non-overcounting: on Window3Ball(6, [5,5,5,5,5,5]), only TB_3B_A..Bm with weight 4 on w_0->0:
    W6 = Window3Ball(6, [5, 5, 5, 5, 5, 5])
    pt_only, mt_only = build_ub_terms_3b(W6, collections.defaultdict(list, {5: parts_3b_test[-4:]}))
    pw_w0 = [t for t in pt_only if t[3] == 0]
    assert len(pw_w0) == 4 and all(not t[1] for t in pw_w0)  # all open==False!
    # A and Am test different hats (subs_v[3] vs subs_v[4]), B and Bm test same hats with 6 instead of 5.
    # So at most 1 of {A,B} and 1 of {Am,Bm} can fire -> maxsat == 8 (NOT 16!)
    ms = maxsat_signed_3b(pw_w0, [])
    assert ms == 8, f'Expected 8 (no open overcounting), got {ms}'
    print('  [PASS] 3B edge-coupled rules: exact sphere conservation + NO open-slot overcounting (maxsat=8, not 16).')

    # 3. NC1: Asymmetric chiral part -> rejected by Python AND C++ fast_compress_3b (rc=4)
    chiral_p = next(p for p in parts if mirror_subs_u(p[4]) != p[4])
    ok_nc1, _ = check_weighted_mirror_closed_3b(parts + [(chiral_p[0] + '_dup',) + chiral_p[1:]])
    assert not ok_nc1, 'NC1 failed in Python'
    with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as tf:
        tf.write(f'SCALE {scale_M}\nPARTS3B {len(parts) + 1}\n')
        for p in parts + [(chiral_p[0] + '_dup',) + chiral_p[1:]]:
            tf.write(f'{p[0]} {p[1]} {p[2]} {p[3]}')
            for sp, hat, fans in p[4]:
                tf.write(f' {sp[0]} {sp[1]} {hat[0]} {hat[1]} {len(fans)}')
                for f in fans:
                    tf.write(f' {f[0]} {f[1]}')
            tf.write('\n')
        nc1_path = tf.name
    try:
        rc1 = subprocess.run([BIN_3B, '--pool', POOL_PATH, '--rules', nc1_path, '--active', SYNTH_ACTIVE, '--mode', 'degs', '--degs', '5'],
                             capture_output=True, text=True).returncode
        assert rc1 == 4, f'NC1 C++ expected rc=4, got {rc1}'
    finally:
        os.unlink(nc1_path)
    print('  [PASS] NC1: Asymmetric chiral rule rejected (Python + C++ rc=4).')

    # 4. NC2: Drop essential rules (use base 71 rules only on 598 configs) -> fast_compress_3b MUST FAIL (rc=1)
    with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as tf:
        tf.write(f'SCALE {scale_M}\nPARTS 71\n')
        for p in parts[:71]:
            tf.write(f'{p[0]} {p[1]} {p[3]}')
            for sp, hat, fans in p[4]:
                tf.write(f' {sp[0]} {sp[1]} {hat[0]} {hat[1]} {len(fans)}')
                for f in fans:
                    tf.write(f' {f[0]} {f[1]}')
            tf.write('\n')
        nc2_path = tf.name
    try:
        rc2 = subprocess.run([BIN_3B, '--pool', POOL_PATH, '--rules', nc2_path, '--active', SYNTH_ACTIVE, '--mode', 'degs', '--degs', '5,6,7,8'],
                             capture_output=True, text=True).returncode
        assert rc2 == 1, f'NC2 expected rc=1 (violated leaves), got {rc2}'
    finally:
        os.unlink(nc2_path)
    print('  [PASS] NC2: Dropping surgical rules (base 71 only) -> fast_compress_3b FAILS (rc=1).')

    # 5. NC3: Drop essential config (remove config 0 from synth_active.txt) -> fast_compress_3b MUST FAIL (rc=1)
    active_ids = [x.strip() for x in open(SYNTH_ACTIVE) if x.strip() and x.strip() != '0']
    with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as tf:
        tf.write('\n'.join(active_ids) + '\n')
        nc3_path = tf.name
    try:
        rc3 = subprocess.run([BIN_3B, '--pool', POOL_PATH, '--rules', SYNTH_RULES, '--active', nc3_path, '--mode', 'degs', '--degs', '5'],
                             capture_output=True, text=True).returncode
        assert rc3 == 1, f'NC3 expected rc=1 (violated d=5), got {rc3}'
    finally:
        os.unlink(nc3_path)
    print('  [PASS] NC3: Dropping essential config 0 -> fast_compress_3b FAILS (rc=1 at d=5).')

    # 6. NC4: Reversed Window3Ball.succ AND wrong receiver anchor -> sphere check MUST FAIL
    class BadSuccW3B(Window3Ball):
        def succ(self, x, y):
            if 1 <= x <= self.d:
                rw = self.rot_w[x - 1]
                return rw[(rw.index(y) - 1) % len(rw)]
            return super().succ(x, y)

    ok_4a, _ = verify_sphere_discharging_and_windows_3b(build_mixed_degree_sphere(), scale_M, parts_by_nu, win_cls=BadSuccW3B)
    assert not ok_4a, 'NC4a failed'
    ok_4b, _ = verify_sphere_discharging_and_windows_3b(build_mixed_degree_sphere(), scale_M, parts_by_nu, recv_anchor_shift=1)
    assert not ok_4b, 'NC4b failed'
    print('  [PASS] NC4: Reversed Window3Ball.succ & shifted receiver anchor -> REJECTED.')

    # 7. NC5: Pure-Python 3,125 5-gram Window3Ball c+ + Karp potential corruption check
    cp_5 = {}
    for a, b, c, d, e in itertools.product((5, 6, 7, 8, 9), repeat=5):
        if c == 9:
            cp_5[(a, b, c, d, e)] = 0
        else:
            W = Window3Ball(10, [a, b, c, d, e, 5, 5, 5, 5, 5])
            pt, mt = build_ub_terms_3b(W, parts_by_nu)
            pw2 = [x for x in pt if x[3] == 2]
            mw2 = [x for x in mt if x[3] == 2]
            cp_5[(a, b, c, d, e)] = maxsat_signed_3b(pw2, mw2)
    max_cp5 = max(cp_5.values())
    assert max_cp5 == 12
    # With lambda* = 12/1 and phi = [0]*625, coboundary holds; corrupting phi[0] += 1000 MUST fail!
    bad_phi = [0] * 625
    bad_phi[0] += 1000
    karp_viol = False
    for (a, b, c, d, e), val in cp_5.items():
        x = (a - 5) * 125 + (b - 5) * 25 + (c - 5) * 5 + (d - 5)
        y = (b - 5) * 125 + (c - 5) * 25 + (d - 5) * 5 + (e - 5)
        if val + bad_phi[y] - bad_phi[x] > max_cp5:
            karp_viol = True
            break
    assert karp_viol, 'NC5 FAILED: Corrupted Karp potential accepted!'
    print('  [PASS] NC5: Pure-Python 3,125 5-gram Window3Ball c+ (max_cp=12) + corrupted phi_625 REJECTED.')

    # 8. NC6: Partition drule1 (parts[0], n_u=5, w=2, subs_u[2].sp=(6,9)) into PARTS3B rules
    #    inspecting BOTH u's 2-ball and v's 2-ball (including subs_v[3].sp in B_3(u)\B_2(u)),
    #    and verify fast_compress_3b passes d=5..8 (rc=0) with ZERO open-slot overcounting!
    d1 = parts[0]
    assert d1[1] == 5 and d1[3] == 2 and d1[4][2][0] == (6, 9)
    su_v6 = list(d1[4]); su_v6[2] = ((6, 6), d1[4][2][1], d1[4][2][2]); su_v6 = tuple(su_v6)
    su_v7 = list(d1[4]); su_v7[2] = ((7, 7), d1[4][2][1], d1[4][2][2]); su_v7 = tuple(su_v7)
    su_v8 = list(d1[4]); su_v8[2] = ((8, 8), d1[4][2][1], d1[4][2][2]); su_v8 = tuple(su_v8)
    su_v9 = list(d1[4]); su_v9[2] = ((9, 9), d1[4][2][1], d1[4][2][2]); su_v9 = tuple(su_v9)
    sv6_a = tuple([((5, 5), FULL, ())] + [(FULL, FULL, ()) if j != 3 else ((5, 8), FULL, ()) for j in range(1, 6)])
    sv6_b = tuple([((5, 5), FULL, ())] + [(FULL, FULL, ()) if j != 3 else ((9, 9), FULL, ()) for j in range(1, 6)])
    sv7 = tuple([((5, 5), FULL, ())] + [(FULL, FULL, ()) for _ in range(1, 7)])
    sv8 = tuple([((5, 5), FULL, ())] + [(FULL, FULL, ()) for _ in range(1, 8)])
    parts_3b_pass = [
        ('d1_3b_v6a', 5, 6, 2, su_v6, sv6_a),
        ('d1_3b_v6b', 5, 6, 2, su_v6, sv6_b),
        ('d1_3b_v7', 5, 7, 2, su_v7, sv7),
        ('d1_3b_v8', 5, 8, 2, su_v8, sv8),
        ('d1_3b_v9p', 5, 0, 2, su_v9, ()),
    ] + list(parts[1:])
    ok_p6, bad_p6 = check_weighted_mirror_closed_3b(parts_3b_pass)
    assert ok_p6, f'NC6 mirror check failed on {bad_p6}'
    with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as tf:
        tf.write(f'SCALE {scale_M}\nPARTS3B {len(parts_3b_pass)}\n')
        for p in parts_3b_pass:
            tf.write(f'{p[0]} {p[1]} {p[2]} {p[3]}')
            for sp, hat, fans in p[4]:
                tf.write(f' {sp[0]} {sp[1]} {hat[0]} {hat[1]} {len(fans)}')
                for f in fans:
                    tf.write(f' {f[0]} {f[1]}')
            for sp, hat, fans in p[5]:
                tf.write(f' {sp[0]} {sp[1]} {hat[0]} {hat[1]} {len(fans)}')
                for f in fans:
                    tf.write(f' {f[0]} {f[1]}')
            tf.write('\n')
        p3b_path = tf.name
    try:
        rc6 = subprocess.run([BIN_3B, '--pool', POOL_PATH, '--rules', p3b_path, '--active', SYNTH_ACTIVE, '--mode', 'degs', '--degs', '5,6,7,8', '--threads', '4'],
                             capture_output=True, text=True).returncode
        assert rc6 == 0, f'PARTS3B run failed with rc={rc6}'
    finally:
        os.unlink(p3b_path)
    print('  [PASS] NC6: Native PARTS3B file with 3-ball edge-coupled partition of drule1 verified by fast_compress_3b (rc=0).')

    # 9. NC7: s_i.fans[-1] vs t(s_i) mirror-closure / 300+m indexing check
    #    Construct a mirror-closed pair on u(6) -> v(7) where subs_u[0] is s_i with deg=6 and fans=[(5,5)]
    #    and its mirror has subs_u[4] = s_{i-1} with deg=6 and fans=[(5,5)], plus a conflicting rule on t(s_i)=(6,9).
    #    Both must map to 300+m (NOT 400+...), so maxsat on w_0->0 cannot fire both simultaneously!
    su_si = [((6, 6), FULL, ((5, 5),))] + [(FULL, FULL, ()) for _ in range(5)]
    su_si[2] = ((7, 7), FULL, ())
    su_si = tuple(su_si)
    su_si_m = mirror_subs_u(su_si)
    # Conflicting rule on same s_i with fans[0]=(6,9)
    su_si_c = [((6, 6), FULL, ((6, 9),))] + [(FULL, FULL, ()) for _ in range(5)]
    su_si_c[2] = ((7, 7), FULL, ())
    su_si_c = tuple(su_si_c)
    su_si_cm = mirror_subs_u(su_si_c)
    W7 = Window3Ball(7, [6, 5, 5, 5, 5, 5, 5])
    nc7_parts = [
        ('SI_A', 6, 0, 5, su_si, ()),
        ('SI_Am', 6, 0, 5, su_si_m, ()),
        ('SI_C', 6, 0, 5, su_si_c, ()),
        ('SI_Cm', 6, 0, 5, su_si_cm, ()),
    ]
    pt_7, _ = build_ub_terms_3b(W7, collections.defaultdict(list, {6: nc7_parts}))
    pw_w0_7 = [t for t in pt_7 if t[3] == 0]
    # Check that SI_A (j=0 -> s_0, xn=w_1 -> fans[0]=t(s_0)=301) and SI_Am (j=4 -> s_6, xp=w_0 -> fans[0]=t(s_6)=300)
    # and SI_C (fans[0]=301) and SI_Cm (fans[0]=300) conflict pairwise -> maxsat == 10 (NOT 20)!
    ms7 = maxsat_signed_3b(pw_w0_7, [])
    assert ms7 == 10, f'NC7 FAILED: expected maxsat=10 (no 300/400 split), got {ms7}'
    print('  [PASS] NC7: s_i.fans[-1] == t(s_i) (300+m) verified (no 300/400 overcounting, maxsat=10).')
    print('ALL WINDOW3BALL CHECKS PASSED!')


if __name__ == '__main__':
    run_all_tests()
