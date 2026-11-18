"""Step 1: 41-position Discharging Atlas template occupancy, degree-interval alphabet usage,
and dihedral/mirror symmetries across all four proofs:
  - RSST 71
  - Outside 854 (79 parts)
  - Outside 588 (604 parts)
  - Inoue et al. 2026 (84 oriented graph rules = 43 mirror-pair/singleton rules)
"""
import collections as C
import json
import os
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from common_rules import (  # noqa: E402
    FULL,
    OFFSETS,
    load_nl26,
    load_outside_588,
    load_outside_854,
    load_rsst_71,
    mirror_slots,
    pos_name,
    rng_str,
    template_positions,
    wrap_off,
)


def mirror_pos41(pos41, h_interval):
    """Reflect a 41-position dict across the H-T mirror axis.
    If h_interval = (h, h) is exact (h in 5..8), wrap offsets mod h.
    If h_interval is not exact (e.g. rule002..004 with h=(5,6) and partial arc), reflect -o directly.
    """
    h = h_interval[0] if h_interval[0] == h_interval[1] else None
    out = {}
    for k, iv in pos41.items():
        if k[0] == "H":
            out[k] = iv
        elif k[0] == "s":
            o = k[1]
            mo = wrap_off(-o, h) if h is not None else -o
            out[("s", mo)] = iv
        elif k[0] == "h":
            o = k[1]
            # hat at o sits between o-1 and o; mirror sits between -o and -(o-1) = -o+1 -> hat index -o+1
            mo = wrap_off(1 - o, h) if h is not None else (1 - o)
            out[("h", mo)] = iv
        else:
            _, o, fi = k
            mo = wrap_off(-o, h) if h is not None else -o
            # Need spoke's fan count to reverse fan index if spoke is exact 6..8!
            sp_iv = pos41.get(("s", o))
            if sp_iv is not None and sp_iv[0] == sp_iv[1] and 6 <= sp_iv[0] <= 8:
                nf = sp_iv[0] - 5
                mfi = nf - 1 - fi
            else:
                mfi = fi
            out[("f", mo, mfi)] = iv
    return out


def canonical_dihedral_slots(slots, h):
    """For a full hub-language part, compute canonical dihedral hub picture (forgetting target T)
    and target orbit index under D_h."""
    def refl_t0(S):
        return mirror_slots(S, t=0)

    cands = []
    for is_ref, base in [(False, slots), (True, refl_t0(slots))]:
        for r in range(h):
            rot = base[r:] + base[:r]
            # where did original T=2 go?
            # in base=slots: slots[(j+r)%h] at j, so j_T satisfies (j_T + r)%h == 2 -> j_T = (2 - r)%h
            # in base=refl_t0(slots): refl_t0 puts slots[(-k)%h] at k, then rotated by r puts slots[(-(j+r))%h] at j -> j_T = (-2 - r)%h
            j_t = ((-2 - r) % h) if is_ref else ((2 - r) % h)
            cands.append((rot, j_t))
    best_pic = min(c[0] for c in cands)
    t_orbits = sorted({c[1] for c in cands if c[0] == best_pic})
    unref_pics = {c[0] for c in cands[:h]}
    ref_pics = {c[0] for c in cands[h:]}
    is_pic_mirror_sym = bool(unref_pics & ref_pics)
    return best_pic, tuple(t_orbits), is_pic_mirror_sym


def analyze_proof(name, rules, is_nl26=False):
    pos_list = template_positions()
    n = len(rules)

    # Occupancy
    struct_occ = C.Counter()
    cond_occ = C.Counter()
    conds_per_part_nohub = []
    conds_per_part_withhub = []

    # Alphabet usage
    alpha_all = C.Counter()       # including hub
    alpha_slots = C.Counter()     # 40 outer positions only (non-wildcard)
    alpha_by_layer = C.defaultdict(C.Counter)  # H, spoke, hat, fan
    wildcards_present = 0

    hub_hist = C.Counter()
    weight_hist = C.Counter()
    kind_hist = C.Counter()

    for r in rules:
        kind_hist[r["pre"]] += 1
        weight_hist[r["w"]] += 1
        hub_hist[r["hub"] if isinstance(r["hub"], int) else rng_str(*r["hub"])] += 1

        p41 = r["pos41"]
        n_nohub = 0
        n_withhub = 0
        for p in pos_list:
            if p in p41:
                struct_occ[p] += 1
                iv = p41[p]
                lbl = rng_str(*iv)
                layer = {"H": "hub", "s": "spoke", "h": "hat", "f": "fan"}[p[0]]
                if iv != FULL:
                    cond_occ[p] += 1
                    n_withhub += 1
                    alpha_all[lbl] += 1
                    alpha_by_layer[layer][lbl] += 1
                    if p[0] != "H":
                        n_nohub += 1
                        alpha_slots[lbl] += 1
                else:
                    wildcards_present += 1
                    alpha_by_layer[layer]["*"] += 1
        conds_per_part_nohub.append(n_nohub)
        conds_per_part_withhub.append(n_withhub)

    # Mirror symmetry analysis
    if not is_nl26:
        idx_map = C.defaultdict(list)
        for i, r in enumerate(rules):
            idx_map[(r["pre"], r["hub"], r["w"], r["slots"])].append(i)
        used = set()
        self_mir = 0
        mir_pairs = 0
        unpaired = 0
        for i, r in enumerate(rules):
            if i in used:
                continue
            ms = mirror_slots(r["slots"], t=2)
            if ms == r["slots"]:
                # Check if duplicated (like drule1 / drule1#2)
                dups = [j for j in idx_map[(r["pre"], r["hub"], r["w"], ms)] if j not in used]
                used.update(dups)
                self_mir += len(dups)
            else:
                mates = [j for j in idx_map.get((r["pre"], r["hub"], r["w"], ms), []) if j not in used and j != i]
                if mates:
                    used.add(i)
                    used.add(mates[0])
                    mir_pairs += 1
                else:
                    used.add(i)
                    unpaired += 1
    else:
        # Verify mirror involution directly on pos41 AND compare with _1/_2 naming!
        by_pos = C.defaultdict(list)
        for i, r in enumerate(rules):
            key = (r["w"], frozenset(r["pos41"].items()))
            by_pos[key].append(i)
        used = set()
        self_mir = 0
        mir_pairs = 0
        unpaired = 0
        name_match_ok = 0
        for i, r in enumerate(rules):
            if i in used:
                continue
            mp = mirror_pos41(r["pos41"], r["hub"])
            mkey = (r["w"], frozenset(mp.items()))
            if frozenset(mp.items()) == frozenset(r["pos41"].items()):
                used.add(i)
                self_mir += 1
                assert "_" not in r["tag"], r["tag"]
                name_match_ok += 1
            else:
                mates = [j for j in by_pos.get(mkey, []) if j not in used and j != i]
                assert mates, f"Unpaired nl26 rule {r['tag']}"
                j = mates[0]
                used.add(i)
                used.add(j)
                mir_pairs += 1
                assert r["base"] == rules[j]["base"], (r["tag"], rules[j]["tag"])
                name_match_ok += 2
        assert name_match_ok == len(rules)

    # Dihedral / hub-picture / retarget analysis (for full hub-language rules)
    dihedral_info = {}
    if not is_nl26:
        pic_groups = C.defaultdict(list)
        ledger_groups = C.defaultdict(list)
        for i, r in enumerate(rules):
            h = r["hub"]
            pic, t_orbs, pic_sym = canonical_dihedral_slots(r["slots"], h)
            pic_groups[(h, pic)].append((i, r["tag"], r["pre"], r["w"], t_orbs, pic_sym))
            ledger_groups[(h, pic)].append((t_orbs[0], r["w"]))
        retarget_pics = sum(1 for v in pic_groups.values() if len({x[4] for x in v}) > 1)
        sym_pic_count = sum(1 for v in pic_groups.values() if any(x[5] for x in v))
        dihedral_info = dict(
            distinct_hub_pictures=len(pic_groups),
            distinct_ledgers=len({(k, tuple(sorted(v))) for k, v in ledger_groups.items()}),
            pictures_with_retargeting=retarget_pics,
            mirror_symmetric_pictures=sym_pic_count,
            ledger_target_multisets={str(k): v for k, v in C.Counter(tuple(sorted(x[3] for x in v)) for v in pic_groups.values()).most_common(10)},
        )
    else:
        # Check whether any two distinct base rules in nl26 share pos41 up to H-only rotation/reflection?
        # Since nl26 uses arcs (-1) on hub, compare canonical pos41 up to mirror only (already done)
        # Also report build_atlas.py naive BFS role occupancy for comparison
        bfs_occ = C.Counter()
        for r in rules:
            for k, iv in r["bfs_roles"]:
                if iv != FULL:
                    bfs_occ[k] += 1
        dihedral_info = dict(
            naive_bfs_role_cond_occ={str(k): v for k, v in sorted(bfs_occ.items())},
            exact_43_base_rules=len({r["base"] for r in rules}),
            full_hub_rules=sum(1 for r in rules if not r["s_arc"]),
            partial_arc_hub_rules=sum(1 for r in rules if r["s_arc"]),
        )

    # Layer summary of conditioned occupancy
    layer_cond = {
        "hub": cond_occ[("H",)],
        "target_T": cond_occ[("s", 0)],
        "adj_spokes_L1_R1": cond_occ[("s", -1)] + cond_occ[("s", 1)],
        "outer_spokes": sum(cond_occ[("s", o)] for o in OFFSETS if o not in (-1, 0, 1)),
        "target_hats_h0_h1": cond_occ[("h", 0)] + cond_occ[("h", 1)],
        "other_hats": sum(cond_occ[("h", o)] for o in OFFSETS if o not in (0, 1)),
        "target_fans": sum(cond_occ[("f", 0, k)] for k in range(3)),
        "adj_fans_L1_R1": sum(cond_occ[("f", o, k)] for o in (-1, 1) for k in range(3)),
        "outer_fans": sum(cond_occ[("f", o, k)] for o in OFFSETS if o not in (-1, 0, 1) for k in range(3)),
    }

    return dict(
        proof=name,
        total_rules=n,
        kinds=dict(kind_hist),
        hub_degrees={str(k): v for k, v in sorted(hub_hist.items(), key=lambda kv: str(kv[0]))},
        weights={str(k): v for k, v in sorted(weight_hist.items())},
        conds_per_part_slots=dict(
            total=sum(conds_per_part_nohub),
            mean=round(statistics.mean(conds_per_part_nohub), 2),
            median=statistics.median(conds_per_part_nohub),
            min=min(conds_per_part_nohub),
            max=max(conds_per_part_nohub),
        ),
        conds_per_part_with_hub=dict(
            total=sum(conds_per_part_withhub),
            mean=round(statistics.mean(conds_per_part_withhub), 2),
            median=statistics.median(conds_per_part_withhub),
            min=min(conds_per_part_withhub),
            max=max(conds_per_part_withhub),
        ),
        pos41_conditioned={pos_name(p): cond_occ[p] for p in pos_list},
        pos41_structural={pos_name(p): struct_occ[p] for p in pos_list},
        layer_conditioned_counts=layer_cond,
        alphabet_slots_only=dict(alpha_slots.most_common()),
        alphabet_with_hub=dict(alpha_all.most_common()),
        alphabet_by_layer={k: dict(v.most_common()) for k, v in alpha_by_layer.items()},
        mirror_symmetry=dict(
            self_mirror=self_mir,
            mirror_pairs=mir_pairs,
            mirror_classes=self_mir + mir_pairs,
            unpaired=unpaired,
        ),
        dihedral_info=dihedral_info,
    )


def main():
    proofs = [
        ("RSST_71", load_rsst_71(), False),
        ("Outside_854", load_outside_854(), False),
        ("Outside_588", load_outside_588(), False),
        ("Inoue_2026", load_nl26(), True),
    ]
    results = {}
    for name, rules, is_nl in proofs:
        res = analyze_proof(name, rules, is_nl)
        results[name] = res
        print(f"\n==================== {name} ({res['total_rules']} parts) ====================")
        print("  Kinds:", res["kinds"])
        print("  Hub degs:", res["hub_degrees"], "| Weights (1/60):", res["weights"])
        print("  Non-wildcard conds/part (slots only):", res["conds_per_part_slots"])
        print("  Mirror symmetry:", res["mirror_symmetry"])
        print("  Dihedral / extra:", res["dihedral_info"])
        print("  Layer cond totals:", res["layer_conditioned_counts"])
        print("  Alphabet (slots only):", res["alphabet_slots_only"])
        print("  Alphabet (incl hub):", res["alphabet_with_hub"])

    # Also print side-by-side 41-position occupancy table
    pos_list = template_positions()
    print("\n=== 41-Position Template Conditioned Occupancy (count & %) ===")
    hdr = f"{'Pos':8s} | {'RSST 71':>12s} | {'Out 854 (79)':>12s} | {'Out 588 (604)':>13s} | {'Inoue26 (84)':>12s}"
    print(hdr)
    print("-" * len(hdr))
    for p in pos_list:
        pn = pos_name(p)
        cols = []
        for name in ["RSST_71", "Outside_854", "Outside_588", "Inoue_2026"]:
            c = results[name]["pos41_conditioned"][pn]
            tot = results[name]["total_rules"]
            cols.append(f"{c:3d} ({100*c/tot:5.1f}%)")
        print(f"{pn:8s} | {cols[0]:>12s} | {cols[1]:>12s} | {cols[2]:>13s} | {cols[3]:>12s}")

    # Check Outside 588 breakdown by rule kind (RSST / SP_ / ST)
    p588 = load_outside_588()
    by_kind = {}
    for kname, pred in [
        ("588_RSST", lambda r: r["pre"] == "drule"),
        ("588_SP", lambda r: r["pre"] == "SP_"),
        ("588_ST", lambda r: r["pre"].startswith("ST")),
    ]:
        sub = [r for r in p588 if pred(r)]
        by_kind[kname] = analyze_proof(kname, sub, False)
    results["Outside_588_breakdown"] = {
        k: {
            "total_rules": v["total_rules"],
            "alphabet_slots_only": v["alphabet_slots_only"],
            "conds_per_part_slots": v["conds_per_part_slots"],
            "mirror_symmetry": v["mirror_symmetry"],
            "dihedral_info": v["dihedral_info"],
        }
        for k, v in by_kind.items()
    }

    out_path = os.path.join(HERE, "step1_results.json")
    json.dump(results, open(out_path, "w"), indent=2)
    print("\nSaved:", out_path)


if __name__ == "__main__":
    main()
