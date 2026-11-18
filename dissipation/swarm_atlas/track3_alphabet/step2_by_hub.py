"""Break down Step 2 Two-End-Ring ambiguity (exact Extra2Ball equivalence classes) by hub degree d=5..8."""
import collections as C
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from common_rules import FULL, load_outside_588, load_outside_854, load_rsst_71  # noqa: E402
from behav import npriv  # noqa: E402
import itertools  # noqa: E402


def by_hub_ambiguity(rules, n_random_per_deg=1500, n_per_part=10, seed=7):
    rng = random.Random(seed)
    by_hub = C.defaultdict(list)
    for r in rules:
        by_hub[r["hub"]].append(r)

    def part_matches_SR(r, d, link, rec_h0, rec_fans, rec_h1):
        slots = r["slots"]
        for i in range(d):
            j = (2 + i) % d
            lo, hi = slots[j][0], slots[j][1]
            if not (lo <= link[i] <= hi):
                return False
        if not (slots[2][2] <= rec_h0 <= slots[2][3]):
            return False
        if not (slots[3 % d][2] <= rec_h1 <= slots[3 % d][3]):
            return False
        t_fans = slots[2][4]
        if any(f != FULL for f in t_fans):
            if len(t_fans) != len(rec_fans):
                return False
            for fv, (flo, fhi) in zip(rec_fans, t_fans):
                if not (flo <= fv <= fhi):
                    return False
        extra_conds = []
        for i in range(d):
            j = (2 + i) % d
            if i not in (0, 1):
                lo, hi = slots[j][2], slots[j][3]
                if (lo, hi) != FULL:
                    extra_conds.append((("h", i), lo, hi))
            if i != 0:
                fans = slots[j][4]
                if any(f != FULL for f in fans):
                    if len(fans) != npriv(link[i]):
                        return False
                    for fi, (flo, fhi) in enumerate(fans):
                        if (flo, fhi) != FULL:
                            extra_conds.append((("f", i, fi), flo, fhi))
        return extra_conds

    def eval_SR(d, link, rec_h0, rec_fans, rec_h1):
        active = []
        for r in by_hub.get(d, []):
            ec = part_matches_SR(r, d, link, rec_h0, rec_fans, rec_h1)
            if ec is not False:
                active.append((r["w"], ec))
        if not active:
            return {0}, False
        vars_map = C.defaultdict(list)
        for w, ec in active:
            for v, lo, hi in ec:
                vars_map[v].append((lo, hi))
        if not vars_map:
            return {sum(w for w, _ in active)}, False
        var_list = sorted(vars_map.keys())
        classes = []
        for v in var_list:
            ts = vars_map[v]
            pat_d = C.defaultdict(list)
            for x in range(5, 10):
                pat_d[tuple(lo <= x <= hi for lo, hi in ts)].append(x)
            classes.append([xs[0] for xs in pat_d.values()])
        amts = set()
        for ch in itertools.product(*classes):
            asg = dict(zip(var_list, ch))
            amts.add(sum(w for w, ec in active if all(lo <= asg[v] <= hi for v, lo, hi in ec)))
        return amts, len(amts) > 1

    rand_by_d = C.defaultdict(list)
    for d in (5, 6, 7, 8):
        for _ in range(n_random_per_deg):
            link = tuple(rng.randint(5, 9) for _ in range(d))
            rec_h0 = rng.randint(5, 9)
            rec_h1 = rng.randint(5, 9)
            rec_fans = tuple(rng.randint(5, 9) for _ in range(npriv(link[0])))
            rand_by_d[d].append((d, link, rec_h0, rec_fans, rec_h1))

    part_by_d = C.defaultdict(list)
    for r in rules:
        d = r["hub"]
        slots = r["slots"]
        for _ in range(n_per_part):
            link = tuple(rng.randint(slots[(2 + i) % d][0], slots[(2 + i) % d][1]) for i in range(d))
            rec_h0 = rng.randint(slots[2][2], slots[2][3])
            rec_h1 = rng.randint(slots[3 % d][2], slots[3 % d][3])
            nf = npriv(link[0])
            tfans = slots[2][4]
            rec_fans = tuple(
                rng.randint(tfans[fi][0], tfans[fi][1]) if len(tfans) == nf else rng.randint(5, 9)
                for fi in range(nf)
            )
            part_by_d[d].append((d, link, rec_h0, rec_fans, rec_h1))

    def agg(by_d):
        res = {}
        for d in (5, 6, 7, 8):
            seen = set()
            tot = nz = amb = 0
            for k in by_d[d]:
                if k in seen:
                    continue
                seen.add(k)
                tot += 1
                amts, is_a = eval_SR(*k)
                if amts != {0}:
                    nz += 1
                if is_a:
                    amb += 1
            res[str(d)] = dict(
                unique=tot, nonzero=nz, ambig=amb,
                ambig_pct_nz=round(100 * amb / max(1, nz), 2) if nz else 0.0,
            )
        return res

    return dict(random_by_hub=agg(rand_by_d), part_support_by_hub=agg(part_by_d))


def main():
    out = {}
    for name, loader in [("RSST_71", load_rsst_71), ("Outside_854", load_outside_854), ("Outside_588", load_outside_588)]:
        out[name] = by_hub_ambiguity(loader())
    p = os.path.join(HERE, "step2_by_hub.json")
    json.dump(out, open(p, "w"), indent=2)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
