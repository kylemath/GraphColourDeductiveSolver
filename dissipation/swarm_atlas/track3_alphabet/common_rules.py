"""Common loaders and 41-position template mapping for all four 4CT discharging proofs:
1. RSST 71 (71 parts)
2. Outside 854 (79 parts: 71 RSST + 8 N2)
3. Outside 588 (604 parts: 71 RSST + 493 SP_ + 40 ST)
4. Inoue et al. 2026 (84 oriented rules = 43 mirror-pair/singleton graph rules)
"""
import collections as C
import glob
import json
import os
import sys

DISS_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
if DISS_CODE not in sys.path:
    sys.path.insert(0, DISS_CODE)

from parts import parse as parse_txt_parts  # noqa: E402

PATH_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
PATH_71_JSON = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/parts71.json"
PATH_79_JSON = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/fullstack_t0/data/parts79.json"
PATH_NL26_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/loop/pubrules/data/nl2026/R"

FULL = (5, 9)
OFFSETS = [-3, -2, -1, 0, 1, 2, 3, 4]
T_SLOT = 2


def offset_label(o):
    if o == 0:
        return "T"
    return f"R{o}" if o > 0 else f"L{-o}"


def template_positions():
    """Canonical ordered list of all 41 positions on the Discharging Atlas template."""
    pos = [("H",)]
    for o in OFFSETS:
        pos.append(("s", o))
    for o in OFFSETS:
        pos.append(("h", o))
    for o in OFFSETS:
        for k in range(3):
            pos.append(("f", o, k))
    assert len(pos) == 41
    return pos


def pos_name(p):
    if p[0] == "H":
        return "H"
    if p[0] == "s":
        return f"s({offset_label(p[1])})"
    if p[0] == "h":
        return f"h({offset_label(p[1])})"
    return f"f{p[2]+1}({offset_label(p[1])})"


def rng_str(lo, hi):
    if (lo, hi) == FULL:
        return "*"
    if lo == hi:
        return "=9+" if lo == 9 else f"={lo}"
    if hi == 9:
        return f">={lo}"
    if lo == 5:
        return f"<={hi}"
    return f"{lo}..{hi}"


def wrap_off(o, h):
    o = o % h
    if o > h // 2:
        o -= h
    return o


def part_to_41(p):
    """Map a hub-language part dict (hub, slots) onto the 41-position dict {pos: (lo, hi)}.
    Only includes positions structurally present in the part (for fans, only if fans list exists).
    """
    h = p["hub"]
    out = {("H",): (h, h)}
    for j, s in enumerate(p["slots"]):
        o = wrap_off(j - T_SLOT, h)
        out[("s", o)] = (s[0], s[1])
        out[("h", o)] = (s[2], s[3])
        for k, f in enumerate(s[4]):
            out[("f", o, k)] = (f[0], f[1])
    return out


def mirror_slots(slots, t=2):
    """Exact mirror involution used by verify_compact_4ct.py and builddb.py."""
    n = len(slots)
    out = []
    for k in range(n):
        j = (2 * t - k) % n
        jh = (2 * t - k + 1) % n
        out.append((
            slots[j][0], slots[j][1],
            slots[jh][2], slots[jh][3],
            tuple(reversed(slots[j][4])),
        ))
    return tuple(out)


def load_rsst_71():
    raw = json.load(open(PATH_71_JSON))
    out = []
    for p in raw["parts"]:
        slots = tuple(
            (s[0][0], s[0][1], s[1][0], s[1][1], tuple(tuple(f) for f in s[2]))
            for s in p["subs"]
        )
        out.append(dict(
            tag=p["tag"], pre="drule", hub=p["hub"], w=6 * p["weight"],
            slots=slots, pos41=part_to_41(dict(hub=p["hub"], slots=slots)),
        ))
    return out


def load_outside_854():
    raw = json.load(open(PATH_79_JSON))
    out = []
    for p in raw["parts"]:
        slots = tuple(
            (s[0][0], s[0][1], s[1][0], s[1][1], tuple(tuple(f) for f in s[2]))
            for s in p["subs"]
        )
        pre = "N2" if p["tag"].startswith("N2") else "drule"
        out.append(dict(
            tag=p["tag"], pre=pre, hub=p["hub"], w=6 * p["amount"],
            slots=slots, pos41=part_to_41(dict(hub=p["hub"], slots=slots)),
        ))
    return out


def load_outside_588():
    sc, P = parse_txt_parts(PATH_588)
    assert sc == 60
    out = []
    for p in P:
        out.append(dict(
            tag=p["tag"], pre=p["pre"], hub=p["hub"], w=p["w"],
            slots=p["slots"], pos41=part_to_41(p),
        ))
    return out


def load_nl26():
    """Load all 84 Inoue et al. 2026 rules and map each via planar-2-ball BFS from (s, d)
    onto the 41-position template, also recording naive build_atlas.py BFS order.
    """
    out = []
    for f in sorted(glob.glob(os.path.join(PATH_NL26_DIR, "*.rule"))):
        tag = os.path.basename(f)[:-5]
        L = [l.split() for l in open(f) if l.strip()]
        n, s, d, a = map(int, L[0])
        vs = {}
        edges = set()
        for row in L[1:]:
            vid, lo, hi = int(row[0]), int(row[1]), int(row[2])
            nb = [int(x) for x in row[3:]]
            arc = bool(nb and nb[-1] == -1)
            nb = [x for x in nb if x != -1]
            hi9 = min(hi, 9) if hi > 0 else 9
            lo9 = min(lo, 9)
            vs[vid] = dict(lo=lo9, hi=hi9, nb=nb, arc=arc)
            for x in nb:
                edges.add((min(vid, x), max(vid, x)))

        # Naive BFS roles as in build_atlas.py (order starting from [s, d], sorted neighbors)
        adj = C.defaultdict(list)
        for u, v in sorted(edges):
            adj[u].append(v)
            adj[v].append(u)
        bfs_order = [s, d]
        q = [s, d]
        while q:
            u = q.pop(0)
            for x in sorted(adj[u]):
                if x not in bfs_order:
                    bfs_order.append(x)
                    q.append(x)
        bfs_order += [v for v in sorted(vs) if v not in bfs_order]
        bfs_roles = [(k, (vs[v]["lo"], vs[v]["hi"])) for k, v in enumerate(bfs_order)]

        # Geometric 2-ball mapping around hub s anchored at target d = offset 0
        sp = vs[s]["nb"]
        arc_s = vs[s]["arc"]
        idx_d = sp.index(d)
        h = vs[s]["lo"] if vs[s]["lo"] == vs[s]["hi"] else None
        offs = [wrap_off(i - idx_d, h) if h is not None else (i - idx_d) for i in range(len(sp))]

        v_to_pos = {s: ("H",)}
        for u, o in zip(sp, offs):
            v_to_pos[u] = ("s", o)

        def assign(v, role):
            if v in v_to_pos:
                assert v_to_pos[v] == role, (tag, v, v_to_pos[v], role)
            else:
                v_to_pos[v] = role

        for i, u in enumerate(sp):
            o = offs[i]
            o_next = wrap_off(o + 1, h) if h is not None else (o + 1)
            unb = vs[u]["nb"]
            uarc = vs[u]["arc"]
            is_u = unb.index(s)
            ulo, uhi = vs[u]["lo"], vs[u]["hi"]
            if not uarc:
                assert ulo == uhi and len(unb) == ulo
                rot = unb[is_u:] + unb[:is_u]
                assign(rot[2], ("h", o))
                assign(rot[-2], ("h", o_next))
                for fi, fv in enumerate(rot[3:-2]):
                    assign(fv, ("f", o, fi))
            else:
                after = unb[is_u + 1:]
                before = list(reversed(unb[:is_u]))
                if len(after) >= 2:
                    assign(after[1], ("h", o))
                    for fi, fv in enumerate(after[2:]):
                        if ulo == uhi and fi == ulo - 5:
                            assign(fv, ("h", o_next))
                        else:
                            assign(fv, ("f", o, fi))
                if len(before) >= 2:
                    assign(before[1], ("h", o_next))
                    if len(before) >= 3:
                        assert ulo == uhi
                        nf = ulo - 5
                        for bi, fv in enumerate(before[2:]):
                            if bi == nf:
                                assign(fv, ("h", o))
                            else:
                                assign(fv, ("f", o, nf - 1 - bi))

        assert len(v_to_pos) == len(vs), (tag, set(vs) - set(v_to_pos))
        pos41 = {}
        for v, role in v_to_pos.items():
            pos41[role] = (vs[v]["lo"], vs[v]["hi"])

        base = tag.split("_")[0]
        out.append(dict(
            tag=tag, base=base, pre="2026", hub=(vs[s]["lo"], vs[s]["hi"]),
            w=6 * a, pos41=pos41, bfs_roles=bfs_roles, nv=n,
            s_arc=arc_s, s_deg=(vs[s]["lo"], vs[s]["hi"]),
        ))
    return out
