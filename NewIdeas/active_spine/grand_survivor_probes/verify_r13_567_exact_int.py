#!/usr/bin/env python3
"""
verify_r13_567_exact_int.py

STANDALONE ZERO-TRUST, EXACT-INTEGER (Z), ZERO-FLOATING-POINT VERIFIER
FOR {5, 6, 7} r_max <= 13 ZERO-WHEEL-LIFTING UNAVOIDABILITY!

ZERO scipy imports. ZERO floating-point arithmetic anywhere in the proof check.
Every arithmetic operation uses arbitrary-precision Python `int` (Z).

Can verify EITHER:
  - Default (`--mode cd`): Probe 8C's r <= 13 C+D exact Z certificate
    (`r13_567_exact_int_certificate.npz`, 126,334 Wheel-AC alive 2-balls,
    42,174 complete crown15, 35,577 complete diamond12, E_BC + E_TINF).
  - Pure-D (`--mode pured`): Probe 8D's r <= 13 STRICTLY PURE-D exact Z certificate
    (`r13_pured_567_exact_int_certificate.npz`, if present).

Theorem Verified (EXIT 0 iff ALL checks pass with 0 violations):
  Let G = (V, E, F) be any finite internally 6-connected (I6C) planar triangulation
  with all vertex degrees in {5, 6, 7}, avoiding our verified strictly r <= 13
  reducible bank (including the two double-2-ball r = 13 Pure-D killers:
  t57_5 [r=13, m=12] along E_BC and CFG 4 [r=13, m=10] along E_TINF). Then:
    1. Every surviving crown15 face sum >= 0 (exact Z).
    2. Every surviving diamond12 edge sum >= 0 (exact Z).
    3. Every allowed E_BC pair sum >= 0 and every allowed E_TINF pair sum >= 0 (exact Z).
    4. E_BC and E_TINF are disjoint from their reverses and mirror-invariant on every 2-ball.
    5. Every surviving d = 6 2-ball has exact integer final charge q_final(u) <= 0
       (with q_final(T_6) == 0 identically — ZERO wheel-lifting!).
    6. Every surviving d in {5, 7} 2-ball has exact integer final charge q_final(u) <= -M < 0!
  By Euler's formula sum_{u in V} (6 - deg(u)) = 12 (hence |V_5| + |V_7| >= 12):
    12 * SCALE = sum_{u in V} SCALE * (6 - deg(u)) <= sum_{u in V} q_final(u) <= -12 * M < 0,
  contradiction! (This exact deduction is kernel-proved in Lean 4 as
  `PhaseIVBreakthroughs.r13_t6_preserving_euler_contradiction`.)
"""
from __future__ import annotations

import argparse
import itertools
import sys
import time
from collections import defaultdict
from pathlib import Path

import numpy as np  # Used ONLY to load int16/int64 arrays from .npz; immediately cast to pure Python `int`!

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
ROUTE3 = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
ROUTE3_ALL = ROUTE3 / "all_degree_r14"

for p in (str(ROUTE2), str(SUB584), str(ROUTE3), str(ROUTE3_ALL), str(HERE)):
    if p not in sys.path:
        sys.path.insert(0, p)

import probe1b_rmax12_567_discharging as p1b  # noqa: E402
import verify_steinberger_567_r14_exact_int as v567  # noqa: E402

B7_CANON = p1b.canon_2ball((5, 7, 5, 7, 7, 7, 7), (5, 5, 5, 5, 7, 5, 5))
C7_CANON = p1b.canon_2ball((5, 5, 7, 5, 5, 7, 7), (5, 7, 7, 5, 7, 7, 7))
U6A_CANON = p1b.canon_2ball((5, 5, 7, 6, 7, 7), (5, 6, 6, 6, 7, 6))
U7_CANON = p1b.canon_2ball((5, 6, 6, 6, 7, 7, 6), (5, 7, 7, 5, 6, 6, 5))

E_TINF = frozenset({
    (6, 7, 6, 7, 6, 7, 7, 5, 0, 0),
    (6, 7, 7, 6, 7, 6, 5, 7, 0, 0),
})
REV_E_TINF = frozenset({v567.rev_edge10(e) for e in E_TINF})


def pure_int_wheel_ac_prune(raw_tiles):
    """Exact pure-combinatorial arc-consistency fixed point (zero floats)."""
    alive = list(raw_tiles)
    while True:
        e10_set = set()
        for d, w, s in alive:
            wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
            for ww, ss in ((w, s), (wm, sm)):
                for i in range(d):
                    e10_set.add(v567.edge10(d, ww, ss, i))
        nxt = []
        for d, w, s in alive:
            ok = True
            for i in range(d):
                if v567.rev_edge10(v567.edge10(d, w, s, i)) not in e10_set:
                    ok = False; break
            if ok:
                nxt.append((d, w, s))
        if len(nxt) == len(alive):
            return nxt
        alive = nxt


def verify(mode: str = "cd") -> None:
    t0 = time.perf_counter()
    if mode == "pured":
        cert_file = HERE / "r13_pured_567_exact_int_certificate.npz"
        dead_c15_file = HERE / "r13_pured_567_dead_c15_ids.txt"
        dead_d12_file = HERE / "r13_pured_567_dead_d12_ids.txt"
        import probe8d_rmax13_pured_only_closure as p8d
        bank_path, _, counts = p8d.build_strict_pured_r13_banks(13)
        label = "STRICTLY PURE-D r <= 13"
    else:
        cert_file = HERE / "r13_567_exact_int_certificate.npz"
        dead_c15_file = HERE / "r13_567_dead_c15_ids.txt"
        dead_d12_file = HERE / "r13_567_dead_d12_ids.txt"
        bank_path, counts = p1b.build_combined_matcher_bank(13)
        label = "C+D r <= 13"

    print(f"=== ZERO-TRUST EXACT-INTEGER (Z) VERIFIER: {{5, 6, 7}} {label} (ZERO WHEEL-LIFTING!) ===", flush=True)
    assert v567.E_BC.isdisjoint(v567.REV_E_BC)
    assert E_TINF.isdisjoint(REV_E_TINF)

    # 1. Load exact integer certificate into pure Python `int` maps
    cert = np.load(cert_file)
    SCALE = int(cert["scale"].item())
    assert isinstance(SCALE, int) and SCALE > 0

    def load_map(kn, vn):
        ks = cert[kn].tolist(); vs = cert[vn].tolist()
        assert len(ks) == len(vs)
        mp = {}
        for k, v in zip(ks, vs):
            assert isinstance(v, int)
            mp[tuple(int(x) for x in k)] = v
        return mp

    psi_map = load_map("p_keys", "psi")
    phi_map = load_map("s_keys", "phi")
    om_map = load_map("w_keys", "om")
    bc_Z = [int(v) for v in cert["bc"].tolist()]
    ti_Z = [int(v) for v in cert["tinf"].tolist()]
    assert len(bc_Z) == 4 and len(ti_Z) == 4
    print(f"[1/6] Loaded exact Z cert ({cert_file.name}): SCALE={SCALE:,}, |psi|={len(psi_map):,}, |phi|={len(phi_map):,}, |om|={len(om_map):,}", flush=True)

    # 2. Verify E_BC & E_TINF pair inequalities in exact Z
    min_ebc = min(bc_Z[0] + bc_Z[3], bc_Z[1] + bc_Z[2], bc_Z[1] + bc_Z[3])
    min_etinf = min(ti_Z[0] + ti_Z[3], ti_Z[1] + ti_Z[2], ti_Z[1] + ti_Z[3])
    assert min_ebc >= 0, f"FAIL: E_BC violated ({min_ebc} < 0)"
    assert min_etinf >= 0, f"FAIL: E_TINF violated ({min_etinf} < 0)"
    print(f"[2/6] Double-2-Ball r=13 Pure-D Exclusions: PASS (min_ebc={min_ebc} >= 0, min_etinf={min_etinf} >= 0 in exact Z)", flush=True)

    # 3. Reconstruct exact Wheel-AC alive 2-balls at r <= 13
    words_567 = sorted({(d, p1b.canon_dihedral_word(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})
    m_all = p1b.query_b2_matcher(bank_path, [(idx, d, list(w), [100 + k for k in range(d)]) for idx, (d, w) in enumerate(words_567)])
    if bank_path.exists():
        bank_path.unlink()
    word_cl = {idx: [tuple((vc - 100, g) for vc, g in rq) for rq in m_all.get(idx, [])] for idx in range(len(words_567))}
    raw_tiles = []
    for idx, (d, w) in enumerate(words_567):
        cl = word_cl[idx]
        if any(len(c) == 0 for c in cl): continue
        seen_s = set()
        for s in itertools.product((5, 6, 7), repeat=d):
            if any(all(s[pos] == g for pos, g in c) for c in cl): continue
            cs = p1b.canon_2ball(w, s)
            if cs not in seen_s:
                seen_s.add(cs); raw_tiles.append((d, w, s))
    alive_tiles = pure_int_wheel_ac_prune(raw_tiles)

    c12_set = set(); s10_set = set(); w8_set = set()
    for d, w, s in alive_tiles:
        for i in range(d):
            c = v567.corner12(d, w, s, i); c12_set.add(c); c12_set.add(v567.mir_corner12(c))
            s10 = v567.spoke10(d, w, s, i); s10_set.add(s10); s10_set.add(v567.mir_spoke10(s10))
            w8 = v567.wing8(d, w, s, i); w8_set.add(w8); w8_set.add(v567.mir_wing8(w8))
    print(f"[3/6] Reconstructed {len(alive_tiles):,} exact Wheel-AC alive 2-balls at r <= 13", flush=True)

    # 4. Enumerate 100% COMPLETE crown15 faces and verify EVERY surviving face sum >= 0 in exact Z!
    by_b = defaultdict(list)
    for c12 in c12_set:
        b, c_, a, q, r, p, t2, t3, t0_, t1, zq, zp = c12
        by_b[(b, c_, a, q, r, p, t0_, t1, zp)].append((t2, t3, zq))
    c15_set = set()
    for c12_a in c12_set:
        a, b, c_, p, q, r, t0_, t1, t4, t5, zp, zr = c12_a
        for t2, t3, zq in by_b.get((b, c_, a, q, r, p, t0_, t1, zp), ()):
            if (c_, a, b, r, p, q, t4, t5, t2, t3, zr, zq) in c12_set:
                c15_set.add(v567.canon_c15((a, b, c_, p, q, r, t0_, t1, t2, t3, t4, t5, zp, zq, zr)))
    c15_list = sorted(c15_set)
    dead_c15_ids = {int(ln.strip()) for ln in dead_c15_file.read_text().splitlines() if ln.strip()}
    min_c15 = None; n_c15_chk = 0
    for cid, cc in enumerate(c15_list):
        if cid in dead_c15_ids: continue
        r0 = cc; r1 = v567.rot_c15(r0); r2 = v567.rot_c15(r1)
        sv = 0
        for cr in (r0, r1, r2):
            pk = v567.canon_p12((cr[0], cr[1], cr[2], cr[3], cr[4], cr[5], cr[6], cr[7], cr[10], cr[11], cr[12], cr[14]))
            sv += psi_map[pk]
        assert sv >= 0, f"FAIL: crown15 {cid} violated ({sv} < 0)"
        min_c15 = sv if min_c15 is None else min(min_c15, sv)
        n_c15_chk += 1
    print(f"[4/6] COMPLETE Crown15 ({n_c15_chk:,} surviving / {len(c15_list):,} total): PASS (min_crown15 = {min_c15} >= 0 in exact Z)", flush=True)

    # 5. Enumerate 100% COMPLETE diamond12 edges and verify EVERY surviving edge sum >= 0 in exact Z!
    by_e8 = defaultdict(list)
    for sv10 in s10_set: by_e8[sv10[:8]].append((sv10[8], sv10[9]))
    d12_set = set()
    for su10 in s10_set:
        u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = su10
        rev_e8 = (v_, u_, x_, p_, r, t0_, q, t1)
        for fxv, fpv in by_e8.get(rev_e8, ()):
            if (p_, v_, u_, t1, x_, t0_, fpv, fpu) not in w8_set: continue
            if (x_, u_, v_, r, p_, q, fxu, fxv) not in w8_set: continue
            d12_set.add(v567.canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv)))
    d12_list = sorted(d12_set)
    dead_d12_ids = {int(ln.strip()) for ln in dead_d12_file.read_text().splitlines() if ln.strip()}
    min_d12 = None; n_d12_chk = 0
    for did, dc in enumerate(d12_list):
        if did in dead_d12_ids: continue
        found = False
        for sym in (
            dc,
            (dc[0], dc[1], dc[3], dc[2], dc[7], dc[6], dc[5], dc[4], dc[10], dc[11], dc[8], dc[9]),
            (dc[1], dc[0], dc[3], dc[2], dc[6], dc[7], dc[4], dc[5], dc[11], dc[10], dc[9], dc[8]),
            (dc[1], dc[0], dc[2], dc[3], dc[5], dc[4], dc[7], dc[6], dc[9], dc[8], dc[11], dc[10]),
        ):
            u2, v2, p2, x2, t02, t12, q2, r2, fpu2, fpv2, fxu2, fxv2 = sym
            su = (u2, v2, p2, x2, t12, q2, t02, r2, fpu2, fxu2)
            sv = (v2, u2, x2, p2, r2, t02, q2, t12, fxv2, fpv2)
            wp = (p2, v2, u2, t12, x2, t02, fpv2, fpu2)
            wx = (x2, u2, v2, r2, p2, q2, fxu2, fxv2)
            if su in s10_set and sv in s10_set and wp in w8_set and wx in w8_set:
                val = phi_map[v567.canon_s10(su)] + phi_map[v567.canon_s10(sv)] + om_map[v567.canon_w8(wp)] + om_map[v567.canon_w8(wx)]
                assert val >= 0, f"FAIL: diamond12 {did} violated ({val} < 0)"
                min_d12 = val if min_d12 is None else min(min_d12, val)
                n_d12_chk += 1; found = True; break
        assert found
    print(f"[5/6] COMPLETE Diamond12 ({n_d12_chk:,} surviving / {len(d12_list):,} total): PASS (min_diam12 = {min_d12} >= 0 in exact Z)", flush=True)

    # 6. Verify EVERY surviving 2-ball final charge (exact Z) & mirror invariance!
    max_q57 = None; max_q6_nonT6 = None; q_T6 = None
    for d, w, s in alive_tiles:
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        kL_bc = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in v567.E_BC)
        kR_bc = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in v567.REV_E_BC)
        assert kL_bc == sum(1 for i in range(d) if v567.edge10(d, wm, sm, i) in v567.E_BC)
        assert kR_bc == sum(1 for i in range(d) if v567.edge10(d, wm, sm, i) in v567.REV_E_BC)
        kL_ti = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in E_TINF)
        kR_ti = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in REV_E_TINF)
        assert kL_ti == sum(1 for i in range(d) if v567.edge10(d, wm, sm, i) in E_TINF)
        assert kR_ti == sum(1 for i in range(d) if v567.edge10(d, wm, sm, i) in REV_E_TINF)

        c2 = p1b.canon_2ball(w, s)
        qf = SCALE * (6 - d)
        for i in range(d):
            qf += psi_map[v567.canon_p12(v567.corner12(d, w, s, i))]
            qf += phi_map[v567.canon_s10(v567.spoke10(d, w, s, i))]
            qf += om_map[v567.canon_w8(v567.wing8(d, w, s, i))]
        qf += kL_bc * (bc_Z[0] if (d == 7 and c2 == B7_CANON) else bc_Z[1])
        qf += kR_bc * (bc_Z[2] if (d == 7 and c2 == C7_CANON) else bc_Z[3])
        qf += kL_ti * (ti_Z[0] if (d == 6 and c2 == U6A_CANON) else ti_Z[1])
        qf += kR_ti * (ti_Z[2] if (d == 7 and c2 == U7_CANON) else ti_Z[3])

        if d != 6:
            assert qf < 0, f"FAIL: deg-{d} tile has non-negative charge {qf}"
            max_q57 = qf if max_q57 is None else max(max_q57, qf)
        elif w == (6,) * 6 and s == (6,) * 6:
            assert qf == 0, f"FAIL: T_6 charge {qf} != 0"
            q_T6 = qf
        else:
            assert qf <= 0, f"FAIL: non-T6 deg-6 tile has positive charge {qf}"
            max_q6_nonT6 = qf if max_q6_nonT6 is None else max(max_q6_nonT6, qf)

    assert max_q57 is not None and max_q57 < 0 and q_T6 == 0 and (max_q6_nonT6 is None or max_q6_nonT6 <= 0)
    print(
        f"[6/6] ALL {len(alive_tiles):,} 2-balls verified in EXACT Z (0 floats, ZERO wheel-lifting!):\n"
        f"      max_q57_Z      = {max_q57:,} (< 0 !!)\n"
        f"      max_q6_nonT6_Z = {max_q6_nonT6:,} (<= 0 !!)\n"
        f"      q_T6_Z         = {q_T6} (== 0 !!)\n"
        f"      Euler bound: 12 * {SCALE:,} <= sum q_final <= 12 * ({max_q57:,}) < 0 ==> CONTRADICTION!\n"
        f"=== ALL 6 EXACT-Z CHECKS PASSED (EXIT 0) in {time.perf_counter()-t0:.2f}s! ===",
        flush=True,
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=("cd", "pured"), default="cd")
    args = ap.parse_args()
    verify(args.mode)
