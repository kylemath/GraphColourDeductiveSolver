#!/usr/bin/env python3
"""Quick pilot: test sample of literal orbits in mc_499 for [5,9] and threshold widening."""
import sys, os, random, subprocess, re, time, tempfile

sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge')
import rules_io

FC_BIN = '/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress'
POOL = '/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt'
ACTIVE = '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/active_588.txt'
MC499 = '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_mirror_closed_499.txt'


def get_mirror_coord(h, j, kind, k=0):
    if kind == 'sp':
        return ((4 - j) % h, 'sp', 0)
    elif kind == 'hat':
        return ((5 - j) % h, 'hat', 0)
    else:
        return None  # handle fan dynamically using spoke nf


def build_orbits(parts_list):
    """Group parts into mirror classes and coordinate orbits."""
    by_key = {}
    for idx, (tag, h, w, subs) in enumerate(parts_list):
        cs = rules_io.clean_slots(subs)
        by_key[(h, cs, w)] = idx

    seen_parts = set()
    classes = []  # list of ([idx1] or [idx1, idx2], is_self_mirror)
    for idx, (tag, h, w, subs) in enumerate(parts_list):
        if idx in seen_parts:
            continue
        cs = rules_io.clean_slots(subs)
        mcs = rules_io.mirror_slots(cs)
        if mcs == cs:
            seen_parts.add(idx)
            classes.append(([idx], True))
        else:
            midx = by_key[(h, mcs, w)]
            seen_parts.add(idx)
            seen_parts.add(midx)
            classes.append(([idx, midx], False))

    # Extract eligible coordinate orbits (non-FULL intervals; note sp pinned by non-empty fans)
    orbits = []
    for cid, (pidxs, is_self) in enumerate(classes):
        idx0 = pidxs[0]
        tag, h, w, subs = parts_list[idx0]
        seen_c = set()
        for j, (sp, hat, fans) in enumerate(subs):
            # Fan coordinates
            if fans:
                nf = len(fans)
                for k, iv in enumerate(fans):
                    if iv != (5, 9) and ('fan', j, k) not in seen_c:
                        mj = (4 - j) % h
                        mk = nf - 1 - k
                        if is_self:
                            seen_c.add(('fan', j, k))
                            seen_c.add(('fan', mj, mk))
                            coords = [(idx0, 'fan', j, k)] if (j, k) == (mj, mk) else [(idx0, 'fan', j, k), (idx0, 'fan', mj, mk)]
                        else:
                            seen_c.add(('fan', j, k))
                            coords = [(pidxs[0], 'fan', j, k), (pidxs[1], 'fan', mj, mk)]
                        orbits.append((cid, tag, h, w, 'fan', iv, coords))
            # Hat coordinate
            if hat != (5, 9) and ('hat', j) not in seen_c:
                mj = (5 - j) % h
                if is_self:
                    seen_c.add(('hat', j))
                    seen_c.add(('hat', mj))
                    coords = [(idx0, 'hat', j, 0)] if j == mj else [(idx0, 'hat', j, 0), (idx0, 'hat', mj, 0)]
                else:
                    seen_c.add(('hat', j))
                    coords = [(pidxs[0], 'hat', j, 0), (pidxs[1], 'hat', mj, 0)]
                orbits.append((cid, tag, h, w, 'hat', hat, coords))
            # Spoke coordinate (only if no non-FULL fans)
            if sp != (5, 9) and not fans and ('sp', j) not in seen_c:
                mj = (4 - j) % h
                if is_self:
                    seen_c.add(('sp', j))
                    seen_c.add(('sp', mj))
                    coords = [(idx0, 'sp', j, 0)] if j == mj else [(idx0, 'sp', j, 0), (idx0, 'sp', mj, 0)]
                else:
                    seen_c.add(('sp', j))
                    coords = [(pidxs[0], 'sp', j, 0), (pidxs[1], 'sp', mj, 0)]
                orbits.append((cid, tag, h, w, 'sp', sp, coords))
    return orbits


def apply_orbit_iv(parts_list, coords, new_iv):
    new_parts = list(parts_list)
    for pidx, kind, j, k in coords:
        tag, h, w, subs = new_parts[pidx]
        s_mut = list(subs)
        sp, hat, fans = s_mut[j]
        if kind == 'sp':
            sp = new_iv
        elif kind == 'hat':
            hat = new_iv
        else:
            fans = fans[:k] + (new_iv,) + fans[k + 1:]
        s_mut[j] = (sp, hat, fans)
        new_parts[pidx] = (tag, h, w, rules_io.clean_slots(s_mut))
    return new_parts


def run_fc_degs(parts_list, scale_M, degs_str, threads=4):
    with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False, dir='/tmp') as tf:
        path = tf.name
    try:
        rules_io.export_txt(parts_list, scale_M, path)
        cmd = [FC_BIN, '--pool', POOL, '--rules', path, '--active', ACTIVE, '--mode', 'degs', '--degs', degs_str, '--threads', str(threads)]
        p = subprocess.run(cmd, capture_output=True, text=True)
        m = re.search(r'lambda\*=(\d+)/(\d+)\s+tail_d0=(\d+)', p.stdout)
        karp_ok = False
        lam = None
        if m:
            pn, qd, td0 = int(m.group(1)), int(m.group(2)), int(m.group(3))
            lam = f'{pn}/{qd}'
            karp_ok = (pn < scale_M * qd) and (td0 <= 30)
        return p.returncode == 0 and karp_ok, lam
    finally:
        if os.path.exists(path):
            os.remove(path)


def main():
    scale_M, parts = rules_io.load_rules_txt(MC499)
    orbits = build_orbits(parts)
    print(f'Total eligible literal orbits in mc_499: {len(orbits)}')
    by_kind = {}
    for o in orbits:
        by_kind[o[4]] = by_kind.get(o[4], 0) + 1
    print('By kind:', by_kind)

    rng = random.Random(123)
    sample = rng.sample(orbits, 60)
    pass56 = 0
    pass_all = 0
    for idx, (cid, tag, h, w, kind, iv, coords) in enumerate(sample):
        np = apply_orbit_iv(parts, coords, (5, 9))
        ok56, lam = run_fc_degs(np, scale_M, '5,6', threads=4)
        if ok56:
            pass56 += 1
            ok_full, _ = run_fc_degs(np, scale_M, '7,8,9,10,11,12,13,14', threads=6)
            if ok_full:
                pass_all += 1
                print(f'  [{idx:2d}] FULL PASS: {tag} h={h} w={w} {kind} {iv} -> (5,9) | lam={lam}')
    print(f'Sample 60 -> pass(Karp+5,6): {pass56}/60 ({pass56/60:.1%}), pass(5..14): {pass_all}/60 ({pass_all/60:.1%})')


if __name__ == '__main__':
    main()
