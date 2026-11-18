#!/usr/bin/env python3
"""Self-contained deterministic macro-expander for L * M^k * R tau-bimodule WFSA schemas.

Zero external dependencies (Python 3 stdlib only). Reads ONLY the compact JSON schema
(`schema_c587.json`, `schema_c588.json`, `schema_c633.json`, etc.), validates structural
and strict-indecomposability invariants, expands every L * M^k * R path (plus exact tau
edge-reflection `mirror_slots` for `tau_mode == "pair"` schemas) into standard flat
`SCALE <S> / PARTS <R>` format, and optionally verifies exact multiset identity against
a reference `.txt` table.

Usage examples:
  python3 expand_bimodule_schema.py schema_c587.json expanded_c587_306.txt
  python3 expand_bimodule_schema.py schema_c587.json -o expanded_c587_306.txt
  python3 expand_bimodule_schema.py schema_c587.json --verify-against /path/to/ref.txt
  python3 expand_bimodule_schema.py --all
"""

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
from typing import Dict, List, Optional, Sequence, Tuple

FULL = (5, 9)
HERE = Path(__file__).resolve().parent

Slot = Tuple[Tuple[int, int], Tuple[int, int], Tuple[Tuple[int, int], ...]]
Subs = Tuple[Slot, ...]


def clean_slots(slots: Sequence) -> Subs:
    out: List[Slot] = []
    for sp, hat, fans in slots:
        sp_t = (int(sp[0]), int(sp[1]))
        hat_t = (int(hat[0]), int(hat[1]))
        assert 5 <= sp_t[0] <= sp_t[1] <= 9, f"Invalid sp range: {sp_t}"
        assert 5 <= hat_t[0] <= hat_t[1] <= 9, f"Invalid hat range: {hat_t}"
        if fans and any((int(f[0]), int(f[1])) != FULL for f in fans):
            assert sp_t[0] == sp_t[1] and 6 <= sp_t[0] <= 8, (sp_t, fans)
            assert len(fans) == sp_t[0] - 5, (sp_t, fans)
            f_clean = []
            for a, b in fans:
                ia, ib = int(a), int(b)
                assert 5 <= ia <= ib <= 9, f"Invalid fan range: {(ia, ib)}"
                f_clean.append((ia, ib))
            out.append((sp_t, hat_t, tuple(f_clean)))
        else:
            out.append((sp_t, hat_t, ()))
    return tuple(out)


def mirror_slots(slots: Subs) -> Subs:
    """Exact tau edge-reflection across oriented dart (u -> v) at local spoke 2."""
    n = len(slots)
    return tuple(
        (
            slots[(4 - k) % n][0],
            slots[(5 - k) % n][1],
            tuple(reversed(slots[(4 - k) % n][2])),
        )
        for k in range(n)
    )


def format_part_line(tag: str, h: int, w: int, subs: Subs) -> str:
    toks = [tag, str(h), str(w)]
    for sp, hat, fans in subs:
        if fans:
            toks.extend([str(sp[0]), str(sp[1]), str(hat[0]), str(hat[1]), str(len(fans))])
            for a, b in fans:
                toks.extend([str(a), str(b)])
        else:
            toks.extend([str(sp[0]), str(sp[1]), str(hat[0]), str(hat[1]), "0"])
    return " ".join(toks)


def load_ref_rules_multiset(path: Path) -> Tuple[int, Counter]:
    lines = [
        ln.strip()
        for ln in path.read_text().splitlines()
        if ln.strip() and not ln.strip().startswith("#")
    ]
    assert lines[0].startswith("SCALE ")
    scale_m = int(lines[0].split()[1])
    assert lines[1].startswith("PARTS ")
    nparts = int(lines[1].split()[1])
    assert len(lines) == 2 + nparts
    mult: Counter = Counter()
    for ln in lines[2:]:
        toks = ln.split()
        h = int(toks[1])
        w = int(toks[2])
        idx = 3
        subs = []
        for _ in range(h):
            sp = (int(toks[idx]), int(toks[idx + 1]))
            hat = (int(toks[idx + 2]), int(toks[idx + 3]))
            nf = int(toks[idx + 4])
            idx += 5
            fans = []
            for _ in range(nf):
                fans.append((int(toks[idx]), int(toks[idx + 1])))
                idx += 2
            subs.append((sp, hat, tuple(fans)))
        assert idx == len(toks)
        mult[(h, w, clean_slots(subs))] += 1
    return scale_m, mult


def expand_schema_dict(
    schema_doc: dict,
    ablate_tau_fan_reversal: bool = False,
) -> Tuple[int, List[Tuple[str, int, int, Subs]]]:
    """Deterministically expand an L * M^k * R schema JSON document into flat PARTS rules."""
    assert schema_doc.get("format") == "agy.4ct.tau_bimodule_lmkr_schema.v1", (
        f"Unsupported schema format: {schema_doc.get('format')}"
    )
    scale_m = int(schema_doc["scale"])
    assert scale_m > 0

    bimodules: Dict[int, Slot] = {}
    for b_obj in schema_doc["elementary_bimodules"]:
        bid = int(b_obj["id"])
        sp = (int(b_obj["sp"][0]), int(b_obj["sp"][1]))
        hat = (int(b_obj["hat"][0]), int(b_obj["hat"][1]))
        fans = tuple((int(f[0]), int(f[1])) for f in b_obj["fans"])
        bimodules[bid] = clean_slots([(sp, hat, fans)])[0]

    rcaps: Dict[int, Tuple[Tuple[int, int], Tuple[Tuple[int, int], ...]]] = {}
    for r_obj in schema_doc["right_caps"]:
        rid = int(r_obj["id"])
        hat2 = (int(r_obj["hat2"][0]), int(r_obj["hat2"][1]))
        fans2 = tuple((int(f[0]), int(f[1])) for f in r_obj["fans2"])
        rcaps[rid] = (hat2, fans2)

    schemas = schema_doc["schemas"]
    assert len(schemas) == int(schema_doc["R_schema"]), (
        f"R_schema mismatch: header={schema_doc['R_schema']} vs len(schemas)={len(schemas)}"
    )

    emitted_records: List[Tuple[str, int, int, Subs]] = []
    orbit_serial = 0

    for s_obj in schemas:
        sid = s_obj["schema_id"]
        w = int(s_obj["weight"])
        assert w != 0
        tau_mode = s_obj["tau_mode"]
        assert tau_mode in ("pair", "single"), tau_mode
        sp2 = (int(s_obj["receiver_sp2"][0]), int(s_obj["receiver_sp2"][1]))
        d_states = int(s_obj["bond_states"])
        assert d_states >= 1

        adj: Dict[int, List[Tuple[int, int, int]]] = defaultdict(list)
        for src, bid, dst, mult in s_obj["M_transitions"]:
            assert 0 <= src < d_states and 0 <= dst < d_states
            assert bid in bimodules and int(mult) > 0
            adj[int(src)].append((int(bid), int(dst), int(mult)))

        caps: Dict[int, List[Tuple[int, int]]] = defaultdict(list)
        for src, rid, mult in s_obj["R_caps"]:
            assert 0 <= src < d_states
            assert rid in rcaps and int(mult) > 0
            caps[int(src)].append((int(rid), int(mult)))

        l_vec = [(int(st), int(c)) for st, c in s_obj["L_vec"] if int(c) != 0]
        assert l_vec, f"Empty L_vec in {sid}"

        # Acyclicity check (DFS 3-coloring) to guarantee finite language L(S)
        color = [0] * d_states

        def check_dag(u: int) -> None:
            color[u] = 1
            for _, v, _ in adj[u]:
                if color[v] == 1:
                    raise ValueError(f"Cycle detected in schema {sid} at state {v}")
                if color[v] == 0:
                    check_dag(v)
            color[u] = 2

        for st0, _ in l_vec:
            if color[st0] == 0:
                check_dag(st0)

        # Enumerate all weighted paths v_L^T * M^k * w_R
        schema_orbits: List[Tuple[int, Subs, int, List[int]]] = []

        def dfs_paths(u: int, path_bids: List[int], path_states: List[int], acc_mult: int) -> None:
            for rid, r_mult in caps[u]:
                total_mult = acc_mult * r_mult
                k = len(path_bids)
                h = k + 1
                assert 5 <= h <= 8, f"Schema {sid} generated invalid hub degree h={h} (k={k})"
                hat2, fans2 = rcaps[rid]
                raw_slots: List[Slot] = [((5, 9), (5, 9), ())] * h
                raw_slots[2] = (sp2, hat2, fans2)
                for t, bid in enumerate(path_bids):
                    raw_slots[(3 + t) % h] = bimodules[bid]
                subs = clean_slots(raw_slots)
                schema_orbits.append((h, subs, total_mult, list(path_states)))

            for bid, v, e_mult in adj[u]:
                dfs_paths(v, path_bids + [bid], path_states + [v], acc_mult * e_mult)

        for st0, l_mult in l_vec:
            assert l_mult > 0
            dfs_paths(st0, [], [st0], l_mult)

        # Verify strict indecomposability on genuine internal bond states Q \ (root_states U sink_states)
        root_set = set(st0 for st0, _ in l_vec)
        sink_set = set(st for st in range(d_states) if len(adj[st]) == 0)
        if len(schema_orbits) > 1:
            n_orb = len(schema_orbits)
            parent = list(range(n_orb))

            def find(x: int) -> int:
                while parent[x] != x:
                    parent[x] = parent[parent[x]]
                    x = parent[x]
                return x

            owner: Dict[int, int] = {}
            for idx_o, (_, _, _, p_states) in enumerate(schema_orbits):
                for st in p_states:
                    if st not in root_set and st not in sink_set:
                        if st in owner:
                            parent[find(idx_o)] = find(owner[st])
                        else:
                            owner[st] = idx_o
            n_pieces = len(set(find(i) for i in range(n_orb)))
            assert n_pieces == 1, (
                f"Schema {sid} violated strict indecomposability ({n_pieces} disconnected pieces)!"
            )

        # Deterministic sort by (h, subs) before emitting flat PARTS lines
        schema_orbits.sort(key=lambda item: (item[0], item[1]))
        for h, subs, total_mult, _ in schema_orbits:
            for _ in range(total_mult):
                if tau_mode == "pair":
                    if ablate_tau_fan_reversal:
                        # For NC1 behavioral negative control ONLY: omit fan reversal in tau!
                        ms = tuple(
                            (subs[(4 - j) % h][0], subs[(5 - j) % h][1], subs[(4 - j) % h][2])
                            for j in range(h)
                        )
                    else:
                        ms = mirror_slots(subs)
                    assert ms != subs, f"Self-palindromic rule found inside pair schema {sid}"
                    s_a, s_b = (subs, ms) if subs < ms else (ms, subs)
                    emitted_records.append((f"{sid}_h{h}_{orbit_serial:04d}a", h, w, s_a))
                    emitted_records.append((f"{sid}_h{h}_{orbit_serial:04d}b", h, w, s_b))
                else:
                    ms = mirror_slots(subs)
                    suf = "" if ms == subs else "_chiral"
                    emitted_records.append((f"{sid}_h{h}_{orbit_serial:04d}{suf}", h, w, subs))
                orbit_serial += 1

    # Deterministic canonical order sorted by (h, subs, w, tag)
    emitted_records.sort(key=lambda rec: (rec[1], rec[3], rec[2], rec[0]))
    if "R_flat" in schema_doc:
        assert len(emitted_records) == int(schema_doc["R_flat"]), (
            f"Expanded rule count {len(emitted_records)} != expected R_flat {schema_doc['R_flat']}"
        )
    return scale_m, emitted_records


def write_flat_rules(out_path: Path, scale_m: int, records: List[Tuple[str, int, int, Subs]]) -> None:
    lines = [f"SCALE {scale_m}", f"PARTS {len(records)}"]
    for tag, h, w, subs in records:
        lines.append(format_part_line(tag, h, w, subs))
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(lines) + "\n")


def expand_one_file(
    schema_path: Path,
    out_path: Optional[Path] = None,
    verify_ref: Optional[Path] = None,
) -> Path:
    doc = json.loads(schema_path.read_text())
    scale_m, records = expand_schema_dict(doc)
    if out_path is None:
        cfgs = doc.get("cfgs") or "x"
        out_path = schema_path.parent / f"expanded_c{cfgs}_{len(records)}.txt"
    write_flat_rules(out_path, scale_m, records)

    if verify_ref is not None:
        ref_scale, ref_mult = load_ref_rules_multiset(verify_ref)
        exp_mult = Counter((h, w, subs) for _, h, w, subs in records)
        assert scale_m == ref_scale, f"Scale mismatch: {scale_m} vs {ref_scale}"
        false_positives = sum((exp_mult - ref_mult).values())
        missing_rules = sum((ref_mult - exp_mult).values())
        assert false_positives == 0 and missing_rules == 0, (
            f"Multiset mismatch vs {verify_ref}: false_positives={false_positives}, missing={missing_rules}"
        )
        print(
            f"[expand+verify] {schema_path.name} (R_schema={doc['R_schema']}) -> {out_path.name} "
            f"(PARTS={len(records)}): 0 false positives, 0 missing vs {verify_ref.name}"
        )
    else:
        print(
            f"[expand] {schema_path.name} (R_schema={doc['R_schema']}) -> {out_path.name} "
            f"(SCALE={scale_m}, PARTS={len(records)})"
        )
    return out_path


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Deterministic macro-expander from compact L*M^k*R schema JSON to flat PARTS .txt."
    )
    parser.add_argument("schema_json", nargs="?", type=Path, help="Input schema_c*.json file.")
    parser.add_argument("output_txt", nargs="?", type=Path, help="Optional positional output .txt path.")
    parser.add_argument("-o", "--out", dest="out_opt", type=Path, help="Optional flag output .txt path.")
    parser.add_argument(
        "--verify-against",
        type=Path,
        default=None,
        help="Optional reference flat PARTS .txt file to verify exact multiset identity.",
    )
    parser.add_argument(
        "--all",
        action="store_true",
        help="Expand primary schema_c587.json, schema_c588.json, schema_c633.json and work/ shelf schemas.",
    )
    args = parser.parse_args()

    if args.all:
        defaults = [
            (
                HERE / "schema_c587.json",
                HERE / "expanded_c587_306.txt",
                Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_c587_306.txt"),
            ),
            (
                HERE / "schema_c587_s2_hull254.json",
                HERE / "expanded_c587_254.txt",
                Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_hull_c587_254.txt"),
            ),
            (
                HERE / "schema_c588.json",
                HERE / "expanded_c588_366.txt",
                Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k0_fable_u.txt"),
            ),
            (
                HERE / "schema_c633.json",
                HERE / "expanded_c633_64.txt",
                Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"),
            ),
        ]
        shelf_refs = [
            (587, "schema_c587_mc.json", "expanded_c587_mc_311.txt",
             Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_mc_c587_311.txt")),
            (593, "schema_c593.json", "expanded_c593_278.txt",
             Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k5_fable_u.txt")),
            (597, "schema_c597_a1.json", "expanded_c597_a1_170.txt",
             Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/pareto_points/pareto_drop619_k10_s2_fable_u.txt")),
            (598, "schema_c598.json", "expanded_c598_244.txt",
             Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k10_fable_u.txt")),
            (602, "schema_c602_a1.json", "expanded_c602_a1_147.txt",
             Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/pareto_points/pareto_drop619_k15_s2_fable_u.txt")),
            (603, "schema_c603.json", "expanded_c603_200.txt",
             Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k15_fable_u.txt")),
            (608, "schema_c608.json", "expanded_c608_164.txt",
             Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k20_fable_u.txt")),
            (613, "schema_c613.json", "expanded_c613_137.txt",
             Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k25_fable_u.txt")),
            (618, "schema_c618.json", "expanded_c618_111.txt",
             Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k30_fable_u.txt")),
            (623, "schema_c623.json", "expanded_c623_91.txt",
             Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k35_fable_u.txt")),
            (627, "schema_c627_a1.json", "expanded_c627_a1_94.txt",
             Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/pareto_points/pareto_drop619_k45_s2_fable_u.txt")),
        ]
        for s_path, o_path, r_path in defaults:
            expand_one_file(s_path, o_path, r_path if r_path.exists() else None)
        work_dir = HERE / "work"
        for _, s_name, o_name, r_path in shelf_refs:
            sp = work_dir / s_name
            if sp.exists():
                expand_one_file(sp, work_dir / o_name, r_path if r_path.exists() else None)
        return

    if args.schema_json is None:
        parser.print_help()
        sys.exit(2)

    out_target = args.out_opt if args.out_opt is not None else args.output_txt
    expand_one_file(args.schema_json, out_target, args.verify_against)


if __name__ == "__main__":
    main()
