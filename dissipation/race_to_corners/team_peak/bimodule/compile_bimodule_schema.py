#!/usr/bin/env python3
"""Compile explicit 4CT discharging tables into minimal strictly-indecomposable
L * M^k * R tau-bimodule WFSA / Matrix-Product schemas (schema_c*.json).

Mathematical Architecture (Palindromic Receiver-Pole 2-Cut Decomposition):
  Around an oriented hub->receiver dart (u -> v) where deg(u) = h in {5, 6, 7, 8}
  and v sits at local CCW spoke slot 2:
    - Edge reflection tau acts on slot predicates subs[0..h-1] by:
        tau(subs)[j] = (subs[(4-j)%h].sp, subs[(5-j)%h].hat, rev(subs[(4-j)%h].fans))
      preserving receiver spoke 2 (tau(subs)[2].sp = subs[2].sp,
      tau(subs)[2].fans = rev(subs[2].fans), tau(subs)[2].hat = subs[3].hat)
      and reversing the k = h - 1 non-receiver spokes (subs[3], subs[4], ..., subs[0], subs[1]).
    - Factoring out tau-symmetry ("pair" enantiomeric orbits {r, tau(r)} vs "single"
      self-palindromic or enantiopure-chiral orbits {r}) and minimizing the exact
      Z-semiring weighted finite-state automaton (WFSA) over elementary slot bimodules
      B = {(sp_range, hat_range, fan_ranges)} yields a homogeneous Matrix-Product /
      WFSA operator for each strictly indecomposable schema S:

        Phi_S^fwd(u -> v) = 1_{deg(v) in sp2_S} * (v_L^T * M_S(m_0) ... M_S(m_{k-1}) * w_{R,S}(hat_2, fans_2))

      where k = deg(u) - 1 in {4, 5, 6, 7} is determined automatically by hub degree!
      For tau_mode == "pair", evaluating the SAME (v_L, M_S, w_{R,S}) on the tau-reflected
      neighborhood W^rev evaluates tau(S) with zero duplicated matrices.
    - Anti-Goodharting Strict Indecomposability Invariant:
      Two orbits are placed in the same schema S IF AND ONLY IF their paths in the
      minimized Z-WFSA share at least one genuine internal bond state q in Q \\ {q_root}.
      Direct sums of unrelated rules are forbidden: on an unfactorizable synthetic rule
      set of N orbits, the compiler provably emits R_schema = N (1.00x internal compression).
"""

import argparse
from collections import Counter, defaultdict, deque
import json
from pathlib import Path
import random
from typing import Dict, List, Optional, Sequence, Tuple

FULL = (5, 9)
HERE = Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/bimodule")
WORK = HERE / "work"

Slot = Tuple[Tuple[int, int], Tuple[int, int], Tuple[Tuple[int, int], ...]]
Subs = Tuple[Slot, ...]


def clean_slots(slots: Sequence) -> Subs:
    out: List[Slot] = []
    for sp, hat, fans in slots:
        sp_t = (int(sp[0]), int(sp[1]))
        hat_t = (int(hat[0]), int(hat[1]))
        if fans and any((int(f[0]), int(f[1])) != FULL for f in fans):
            assert sp_t[0] == sp_t[1] and 6 <= sp_t[0] <= 8, (sp_t, fans)
            assert len(fans) == sp_t[0] - 5, (sp_t, fans)
            out.append((sp_t, hat_t, tuple((int(a), int(b)) for a, b in fans)))
        else:
            out.append((sp_t, hat_t, ()))
    return tuple(out)


def mirror_slots(slots: Subs) -> Subs:
    n = len(slots)
    return tuple(
        (
            slots[(4 - k) % n][0],
            slots[(5 - k) % n][1],
            tuple(reversed(slots[(4 - k) % n][2])),
        )
        for k in range(n)
    )


def load_rules_txt(path: Path) -> Tuple[int, List[Tuple[str, int, int, Subs]]]:
    lines = [
        ln.strip()
        for ln in path.read_text().splitlines()
        if ln.strip() and not ln.strip().startswith("#")
    ]
    assert lines[0].startswith("SCALE "), lines[0]
    scale_m = int(lines[0].split()[1])
    assert lines[1].startswith("PARTS "), lines[1]
    nparts = int(lines[1].split()[1])
    assert len(lines) == 2 + nparts, f"Expected {2 + nparts} lines, got {len(lines)}"
    parts: List[Tuple[str, int, int, Subs]] = []
    for ln in lines[2:]:
        toks = ln.split()
        tag = toks[0]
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
        assert idx == len(toks), (tag, idx, len(toks))
        parts.append((tag, h, w, clean_slots(subs)))
    return scale_m, parts


def extract_tau_orbits(
    parts: List[Tuple[str, int, int, Subs]]
) -> List[Tuple[int, int, str, str, List[Subs]]]:
    """Partition flat PARTS multiset into exact tau-orbits.
    Returns list of (hub_deg, weight, tau_mode, sub_kind, candidate_reps).
      - tau_mode == "pair": {r, tau(r)} with r != tau(r), candidate_reps = [r_min, r_max]
      - tau_mode == "single" & sub_kind == "self_palindromic": r == tau(r), candidate_reps = [r]
      - tau_mode == "single" & sub_kind == "enantiopure_chiral": r != tau(r) unpaired, candidate_reps = [r]
    """
    mult = Counter((h, w, subs) for _, h, w, subs in parts)
    seen: Counter = Counter()
    orbits: List[Tuple[int, int, str, str, List[Subs]]] = []
    for _, h, w, subs in parts:
        key = (h, w, subs)
        if seen[key] >= mult[key]:
            continue
        ms = mirror_slots(subs)
        mkey = (h, w, ms)
        if subs == ms:
            seen[key] += 1
            orbits.append((h, w, "single", "self_palindromic", [subs]))
        elif mult[mkey] - seen[mkey] > 0:
            seen[key] += 1
            seen[mkey] += 1
            cands = [subs, ms] if subs < ms else [ms, subs]
            orbits.append((h, w, "pair", "enantiomeric_pair", cands))
        else:
            seen[key] += 1
            orbits.append((h, w, "single", "enantiopure_chiral", [subs]))
    return orbits


def count_rank1_d1_schemas(orbits: List[Tuple[int, int, str, str, List[Subs]]]) -> int:
    """Count exact Rank-1 (D=1) cross-degree wildcard-spine L * W^(h-5) * R schemas."""
    wild: Slot = (FULL, FULL, ())
    groups = set()
    for idx, (h, w, tau_mode, _, cands) in enumerate(orbits):
        # Canonicalize candidate
        best_keys = []
        for s in cands:
            seq = [s[(3 + t) % h] for t in range(h - 1)]
            mid = seq[2 : h - 3]  # length h - 5
            if all(x == wild for x in mid):
                best_keys.append(("WILD_SPINE", w, tau_mode, s[2], seq[0], seq[1], seq[-2], seq[-1]))
            else:
                best_keys.append(("FIXED", idx, h, w, tau_mode, s))
        groups.add(min(best_keys))
    return len(groups)


def _build_minimized_wfsa(
    chosen_orbits: List[Tuple[int, str, Subs]],
    rcap_includes_fans2: bool = True,
):
    """Build exact Myhill-Nerode / Schutzenberger suffix-minimized acyclic Z-WFSA
    for a list of (hub_deg, sub_kind, subs) sharing (pole, weight, tau_mode).
    Returns:
      root_id, states_dict {sid: {"transitions": [(Slot, dst_sid, mult)], "caps": [(rcap, mult)]}},
      orbit_internal_states [set of sid != root_id visited by orbit i],
      max_cut_bond_rank (max active states across any layer cut t in 1..k-1).
    """
    trie_tr: Dict[int, Dict[Slot, int]] = defaultdict(dict)
    trie_cap: Dict[int, Counter] = defaultdict(Counter)
    orbit_trie_paths: List[List[int]] = []
    nxt = 1
    for h, _, s in chosen_orbits:
        cur = 0
        pth = []
        for t in range(h - 1):
            b = s[(3 + t) % h]
            if b not in trie_tr[cur]:
                trie_tr[cur][b] = nxt
                nxt += 1
            cur = trie_tr[cur][b]
            pth.append(cur)
        rcap = (s[2][1], s[2][2]) if rcap_includes_fans2 else (s[2][1], ())
        trie_cap[cur][rcap] += 1
        orbit_trie_paths.append(pth)

    sig_to_id: Dict[Tuple, int] = {}
    u_to_id: Dict[int, int] = {}

    def minimize_u(u: int) -> int:
        if u in u_to_id:
            return u_to_id[u]
        es = tuple(sorted((b, minimize_u(v), 1) for b, v in trie_tr[u].items()))
        cs = tuple(sorted((rc, m) for rc, m in trie_cap[u].items() if m != 0))
        sig = (cs, es)
        if sig not in sig_to_id:
            sig_to_id[sig] = len(sig_to_id)
        u_to_id[u] = sig_to_id[sig]
        return u_to_id[u]

    raw_root = minimize_u(0)

    # Re-index states in topological BFS order from root = 0 for clean matrix representation
    adj_raw: Dict[int, List[Tuple[Slot, int, int]]] = {}
    cap_raw: Dict[int, List[Tuple[Tuple, int]]] = {}
    for (cs, es), sid in sig_to_id.items():
        adj_raw[sid] = list(es)
        cap_raw[sid] = list(cs)

    remap: Dict[int, int] = {raw_root: 0}
    q = deque([raw_root])
    while q:
        u = q.popleft()
        for _, v, _ in adj_raw[u]:
            if v not in remap:
                remap[v] = len(remap)
                q.append(v)

    states_dict = {}
    for old_id, new_id in remap.items():
        states_dict[new_id] = {
            "transitions": sorted((b, remap[v], m) for b, v, m in adj_raw[old_id]),
            "caps": sorted(cap_raw[old_id]),
        }

    sink_ids = {
        sid for sid, info in states_dict.items() if len(info["transitions"]) == 0
    }
    orbit_internal: List[set] = []
    layer_sets: Dict[int, set] = defaultdict(set)
    for pth in orbit_trie_paths:
        mapped = [remap[u_to_id[x]] for x in pth]
        for step_idx, st_id in enumerate(mapped, start=1):
            if st_id not in sink_ids:
                layer_sets[step_idx].add(st_id)
        orbit_internal.append(
            set(st_id for st_id in mapped if st_id != 0 and st_id not in sink_ids)
        )

    max_cut_rank = max((len(s) for s in layer_sets.values()), default=1)
    return 0, states_dict, orbit_internal, max_cut_rank


def _partition_connected_orbits(n_orbits: int, orbit_internal: List[set]) -> List[List[int]]:
    """Partition orbits into strictly indecomposable components on Q \\ {root=0}.
    Orbits i and j are merged iff they share >= 1 internal state in the minimized WFSA."""
    parent = list(range(n_orbits))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    owner: Dict[int, int] = {}
    for i, st_set in enumerate(orbit_internal):
        for st in st_set:
            if st in owner:
                ri, rj = find(i), find(owner[st])
                if ri != rj:
                    parent[ri] = rj
            else:
                owner[st] = i

    comps: Dict[int, List[int]] = defaultdict(list)
    for i in range(n_orbits):
        comps[find(i)].append(i)
    return [comps[k] for k in sorted(comps.keys())]


def compile_rule_table(
    scale_m: int,
    parts: List[Tuple[str, int, int, Subs]],
    source_label: str,
    cfgs_count: Optional[int] = None,
) -> dict:
    """Compile a flat PARTS table into strictly indecomposable L * M^k * R WFSA schemas."""
    orbits = extract_tau_orbits(parts)
    r_flat = len(parts)
    r_tau_orbit = len(orbits)
    r_rank1_d1 = count_rank1_d1_schemas(orbits)

    # Also compute Hierarchy Levels 3 & 4 (pole = (sp2, fans2)) for complete transparency
    fixed_k_pole_groups = set()
    pole_buckets: Dict[Tuple, List[Tuple[int, str, List[Subs]]]] = defaultdict(list)
    for h, w, tau_mode, sub_kind, cands in orbits:
        cands_sorted = sorted(cands, key=lambda s: (s[2][0], s[2][2], s))
        best_pole = (cands_sorted[0][2][0], cands_sorted[0][2][2])
        valid_cands = [s for s in cands_sorted if (s[2][0], s[2][2]) == best_pole]
        fixed_k_pole_groups.add((h, best_pole, w, tau_mode))
        pole_buckets[(best_pole, w, tau_mode)].append((h, sub_kind, valid_cands))
    r_fixed_k_pole = len(fixed_k_pole_groups)

    r_indecomp_pole_sp2_fans2 = 0
    for _, p_items in sorted(pole_buckets.items()):
        ch = [0] * len(p_items)

        def eval_pole_choice(choices):
            chosen = [(p_items[i][0], p_items[i][1], p_items[i][2][choices[i]]) for i in range(len(p_items))]
            _, st_d, orb_int, _ = _build_minimized_wfsa(chosen, rcap_includes_fans2=False)
            nc = len(_partition_connected_orbits(len(p_items), orb_int))
            m_cnt = sum(len(v["transitions"]) for v in st_d.values())
            return (nc, len(st_d), m_cnt)

        cur_score = eval_pole_choice(ch)
        for _ in range(3):
            improved = False
            for i in range(len(p_items)):
                if len(p_items[i][2]) == 2:
                    ch[i] ^= 1
                    sc2 = eval_pole_choice(ch)
                    if sc2 < cur_score:
                        cur_score = sc2
                        improved = True
                    else:
                        ch[i] ^= 1
            if not improved:
                break
        r_indecomp_pole_sp2_fans2 += cur_score[0]

    # Level 5 (Primary Canonical R_schema):
    # Bucket by (sp2, weight, tau_mode), align pair orientations to maximize genuine internal state sharing,
    # and split into STRICTLY INDECOMPOSABLE connected components on Q \ {root=0}!
    sp2_buckets: Dict[Tuple, List[Tuple[int, str, List[Subs]]]] = defaultdict(list)
    for h, w, tau_mode, sub_kind, cands in orbits:
        sp2_buckets[(cands[0][2][0], w, tau_mode)].append((h, sub_kind, cands))

    raw_indecomp_components: List[Tuple[Tuple[int, int], int, str, List[Tuple[int, str, Subs]]]] = []
    for (sp2, w, tau_mode), b_items in sorted(
        sp2_buckets.items(), key=lambda kv: (kv[0][2], kv[0][1], kv[0][0])
    ):
        ch = [0] * len(b_items)

        def eval_sp2_choice(choices):
            chosen = [(b_items[i][0], b_items[i][1], b_items[i][2][choices[i]]) for i in range(len(b_items))]
            _, st_d, orb_int, _ = _build_minimized_wfsa(chosen, rcap_includes_fans2=True)
            comps = _partition_connected_orbits(len(b_items), orb_int)
            m_cnt = sum(len(v["transitions"]) for v in st_d.values())
            return (len(comps), len(st_d), m_cnt), comps

        cur_score, best_comps = eval_sp2_choice(ch)
        for _ in range(4):
            improved = False
            for i in range(len(b_items)):
                if len(b_items[i][2]) == 2:
                    ch[i] ^= 1
                    sc2, comps2 = eval_sp2_choice(ch)
                    if sc2 < cur_score:
                        cur_score = sc2
                        best_comps = comps2
                        improved = True
                    else:
                        ch[i] ^= 1
            if not improved:
                break

        for comp_indices in best_comps:
            comp_orbits = [(b_items[i][0], b_items[i][1], b_items[i][2][ch[i]]) for i in comp_indices]
            raw_indecomp_components.append((sp2, w, tau_mode, comp_orbits))

    # Build global Elementary Bimodule Vocabulary B and Right-Cap Vocabulary R_vocab
    bimodule_set = set()
    rcap_set = set()
    compiled_schemas_internal = []

    for sp2, w, tau_mode, comp_orbits in raw_indecomp_components:
        root_id, st_dict, orb_int, max_cut_rank = _build_minimized_wfsa(
            comp_orbits, rcap_includes_fans2=True
        )
        # Verify strict indecomposability invariant!
        sub_comps = _partition_connected_orbits(len(comp_orbits), orb_int)
        assert len(sub_comps) == 1, f"Component failed strict indecomposability: {len(sub_comps)} pieces!"
        for v in st_dict.values():
            for b, _, _ in v["transitions"]:
                bimodule_set.add(b)
            for rc, _ in v["caps"]:
                rcap_set.add(rc)
        compiled_schemas_internal.append((sp2, w, tau_mode, comp_orbits, root_id, st_dict, max_cut_rank))

    sorted_bimodules = sorted(bimodule_set)
    bimodule_to_id = {b: idx for idx, b in enumerate(sorted_bimodules)}
    sorted_rcaps = sorted(rcap_set)
    rcap_to_id = {rc: idx for idx, rc in enumerate(sorted_rcaps)}

    vocab_bimodules_json = [
        {
            "id": idx,
            "sp": [b[0][0], b[0][1]],
            "hat": [b[1][0], b[1][1]],
            "fans": [[f[0], f[1]] for f in b[2]],
        }
        for idx, b in enumerate(sorted_bimodules)
    ]
    vocab_rcaps_json = [
        {
            "id": idx,
            "hat2": [rc[0][0], rc[0][1]],
            "fans2": [[f[0], f[1]] for f in rc[1]],
        }
        for idx, rc in enumerate(sorted_rcaps)
    ]

    schemas_json = []
    total_states = 0
    total_m_nnz = 0
    total_r_nnz = 0
    max_cut_rank_global = 0
    max_states_global = 0

    for s_idx, (sp2, w, tau_mode, comp_orbits, root_id, st_dict, max_cut_rank) in enumerate(
        compiled_schemas_internal
    ):
        d_states = len(st_dict)
        m_transitions = []
        r_caps = []
        for u_id in sorted(st_dict.keys()):
            for b, v_id, mult in st_dict[u_id]["transitions"]:
                m_transitions.append([u_id, bimodule_to_id[b], v_id, mult])
            for rc, mult in st_dict[u_id]["caps"]:
                r_caps.append([u_id, rcap_to_id[rc], mult])

        hub_degs = sorted(set(h for h, _, _ in comp_orbits))
        k_steps = [h - 1 for h in hub_degs]
        n_orbits_in_schema = len(comp_orbits)
        n_flat_in_schema = n_orbits_in_schema * (2 if tau_mode == "pair" else 1)
        sub_kinds = sorted(set(sk for _, sk, _ in comp_orbits))

        total_states += d_states
        total_m_nnz += len(m_transitions)
        total_r_nnz += len(r_caps)
        max_cut_rank_global = max(max_cut_rank_global, max_cut_rank)
        max_states_global = max(max_states_global, d_states)

        schemas_json.append(
            {
                "schema_id": f"S_{s_idx:02d}",
                "weight": w,
                "tau_mode": tau_mode,
                "orbit_kinds": sub_kinds,
                "receiver_sp2": [sp2[0], sp2[1]],
                "active_hub_degs": hub_degs,
                "active_k_steps": k_steps,
                "bond_states": d_states,
                "max_cut_bond_rank": max_cut_rank,
                "L_vec": [[root_id, 1]],
                "M_transitions": m_transitions,
                "R_caps": r_caps,
                "orbit_count": n_orbits_in_schema,
                "flat_rule_count": n_flat_in_schema,
            }
        )

    # Check Closed-Kite 22-slot support
    outer_hat_parts = 0
    outer_fan_parts = 0
    for _, _, _, subs in parts:
        if any(hat != FULL for j, (_, hat, _) in enumerate(subs) if j not in (1, 2, 3, 4)):
            outer_hat_parts += 1
        if any(any(fr != FULL for fr in fans) for j, (_, _, fans) in enumerate(subs) if j not in (1, 2, 3)):
            outer_fan_parts += 1

    flat_total_slots = sum(h for _, h, _, _ in parts)
    total_schema_edges = len(schemas_json) + total_m_nnz + total_r_nnz

    payload = {
        "format": "agy.4ct.tau_bimodule_lmkr_schema.v1",
        "source_label": source_label,
        "cfgs": cfgs_count,
        "scale": scale_m,
        "R_schema": len(schemas_json),
        "R_flat": r_flat,
        "hierarchy": {
            "L0_flat_parts": r_flat,
            "L1_tau_orbits": r_tau_orbit,
            "L2_rank1_d1_boxes": r_rank1_d1,
            "L3_fixed_k_pole_wfsa": r_fixed_k_pole,
            "L4_indecomp_pole_sp2_fans2_wfsa": r_indecomp_pole_sp2_fans2,
            "L5_indecomp_lmkr_schema": len(schemas_json),
        },
        "compression_metrics": {
            "rule_to_schema_ratio": round(r_flat / max(1, len(schemas_json)), 4),
            "orbit_to_schema_ratio": round(r_tau_orbit / max(1, len(schemas_json)), 4),
            "flat_total_slots": flat_total_slots,
            "elementary_bimodule_vocab_size": len(vocab_bimodules_json),
            "vocab_compression_ratio": round(flat_total_slots / max(1, len(vocab_bimodules_json)), 4),
            "rcap_vocab_size": len(vocab_rcaps_json),
            "total_bond_states": total_states,
            "max_schema_bond_states": max_states_global,
            "max_cut_bond_rank": max_cut_rank_global,
            "M_nnz_transitions": total_m_nnz,
            "R_nnz_caps": total_r_nnz,
            "total_wfsa_edges": total_schema_edges,
            "slot_to_edge_ratio": round(flat_total_slots / max(1, total_schema_edges), 4),
            "outer_hat_parts": outer_hat_parts,
            "outer_fan_parts": outer_fan_parts,
            "is_strictly_closed_kite": (outer_hat_parts == 0 and outer_fan_parts == 0),
        },
        "elementary_bimodules": vocab_bimodules_json,
        "right_caps": vocab_rcaps_json,
        "schemas": schemas_json,
    }
    return payload


def run_null_unfactorizable_control(seed: int = 42, n_orbits: int = 20) -> dict:
    """Anti-Goodharting Null Control: construct n_orbits synthetic rules that all share the SAME
    (sp2=(7,7), weight=+6, tau_mode='pair', hat2=(5,9)) outer bucket AND identical sink cap,
    yet have pairwise disjoint slot predicates (under both r and tau(r)) so ZERO internal
    WFSA bond states in Q \\ ({root} U Q_sink) can be shared.
    Verify R_schema == n_orbits (1.00x orbit compression), proving zero fake bucket/sink merging!"""
    rng = random.Random(seed)
    # Build pool of distinct single-spoke predicates using fans on exact sp=(7,7) and (8,8)
    box_pool: List[Slot] = []
    for f0_lo in range(5, 9):
        for f0_hi in range(f0_lo, 10):
            for f1_lo in range(5, 9):
                for f1_hi in range(f1_lo, 10):
                    if (f0_lo, f0_hi) == FULL and (f1_lo, f1_hi) == FULL:
                        continue
                    for h_lo in (5, 6, 7, 8):
                        box_pool.append(((7, 7), (h_lo, h_lo), ((f0_lo, f0_hi), (f1_lo, f1_hi))))
    rng.shuffle(box_pool)

    used_non_recv_boxes = set()
    synth_parts: List[Tuple[str, int, int, Subs]] = []
    ptr = 0
    while len(synth_parts) < 2 * n_orbits and ptr + 7 <= len(box_pool):
        h = 7
        s_list = list(box_pool[ptr : ptr + h])
        ptr += 1
        # Force identical outer bucket sp2=(7,7) AND identical sink cap hat2=(5,9), fans2=()!
        s_list[2] = ((7, 7), FULL, ())
        subs = clean_slots(s_list)
        ms = mirror_slots(subs)
        if subs == ms:
            continue
        non_recv = {subs[j] for j in range(h) if j != 2} | {ms[j] for j in range(h) if j != 2}
        if non_recv & used_non_recv_boxes:
            continue
        used_non_recv_boxes |= non_recv
        idx = len(synth_parts) // 2
        synth_parts.append((f"NULL_{idx:03d}a", h, 6, subs))
        synth_parts.append((f"NULL_{idx:03d}b", h, 6, ms))
        ptr += h - 1

    assert len(synth_parts) == 2 * n_orbits
    res = compile_rule_table(60, synth_parts, "synthetic_unfactorizable_null", cfgs_count=None)
    assert res["R_schema"] == n_orbits, (
        f"Anti-Goodharting violation: expected R_schema={n_orbits} on unfactorizable null, got {res['R_schema']}"
    )
    return {
        "n_synthetic_flat_rules": len(synth_parts),
        "n_synthetic_tau_orbits": n_orbits,
        "compiled_R_schema": res["R_schema"],
        "orbit_to_schema_ratio": res["compression_metrics"]["orbit_to_schema_ratio"],
        "passed": (res["R_schema"] == n_orbits),
    }


PRIMARY_TARGETS = [
    (
        587,
        "tier_s2_c587_306",
        Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_c587_306.txt"),
        HERE / "schema_c587.json",
    ),
    (
        588,
        "regC_k0_fable_u",
        Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k0_fable_u.txt"),
        HERE / "schema_c588.json",
    ),
    (
        633,
        "regC_k45_fable_u",
        Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"),
        HERE / "schema_c633.json",
    ),
]

SHELF_TARGETS = [
    (
        587,
        "tier_s2_hull_c587_254",
        Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_hull_c587_254.txt"),
        HERE / "schema_c587_s2_hull254.json",
    ),
    (
        587,
        "tier_mc_c587_311",
        Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_mc_c587_311.txt"),
        WORK / "schema_c587_mc.json",
    ),
    (
        593,
        "regC_k5_fable_u",
        Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k5_fable_u.txt"),
        WORK / "schema_c593.json",
    ),
    (
        598,
        "regC_k10_fable_u",
        Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k10_fable_u.txt"),
        WORK / "schema_c598.json",
    ),
    (
        603,
        "regC_k15_fable_u",
        Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k15_fable_u.txt"),
        WORK / "schema_c603.json",
    ),
    (
        608,
        "regC_k20_fable_u",
        Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k20_fable_u.txt"),
        WORK / "schema_c608.json",
    ),
    (
        613,
        "regC_k25_fable_u",
        Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k25_fable_u.txt"),
        WORK / "schema_c613.json",
    ),
    (
        618,
        "regC_k30_fable_u",
        Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k30_fable_u.txt"),
        WORK / "schema_c618.json",
    ),
    (
        623,
        "regC_k35_fable_u",
        Path("/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k35_fable_u.txt"),
        WORK / "schema_c623.json",
    ),
    (
        597,
        "pareto_drop619_k10_s2_fable_u",
        Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/pareto_points/pareto_drop619_k10_s2_fable_u.txt"),
        WORK / "schema_c597_a1.json",
    ),
    (
        602,
        "pareto_drop619_k15_s2_fable_u",
        Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/pareto_points/pareto_drop619_k15_s2_fable_u.txt"),
        WORK / "schema_c602_a1.json",
    ),
    (
        627,
        "pareto_drop619_k45_s2_fable_u",
        Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/pareto_points/pareto_drop619_k45_s2_fable_u.txt"),
        WORK / "schema_c627_a1.json",
    ),
]


def main() -> None:
    parser = argparse.ArgumentParser(description="Compile 4CT discharging tables into L*M^k*R schemas.")
    parser.add_argument("--input", type=Path, help="Optional single flat PARTS .txt file to compile.")
    parser.add_argument("--output", type=Path, help="Output schema .json path when --input is given.")
    parser.add_argument("--cfgs", type=int, default=None, help="Optional C count annotation.")
    args = parser.parse_args()

    null_ctrl = run_null_unfactorizable_control()
    print(
        f"[null-check] Synthetic unfactorizable control: "
        f"{null_ctrl['n_synthetic_tau_orbits']} orbits -> R_schema={null_ctrl['compiled_R_schema']} "
        f"(ratio={null_ctrl['orbit_to_schema_ratio']:.2f}x) PASS"
    )

    if args.input:
        assert args.output, "--output required with --input"
        scale_m, parts = load_rules_txt(args.input)
        payload = compile_rule_table(scale_m, parts, args.input.stem, cfgs_count=args.cfgs)
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(payload, indent=2) + "\n")
        print(f"[compiled] {args.input.name} -> {args.output} (R_flat={payload['R_flat']} -> R_schema={payload['R_schema']})")
        return

    HERE.mkdir(parents=True, exist_ok=True)
    WORK.mkdir(parents=True, exist_ok=True)

    summary_rows = []
    for cfgs, label, in_path, out_path in PRIMARY_TARGETS + SHELF_TARGETS:
        scale_m, parts = load_rules_txt(in_path)
        payload = compile_rule_table(scale_m, parts, label, cfgs_count=cfgs)
        out_path.write_text(json.dumps(payload, indent=2) + "\n")
        h = payload["hierarchy"]
        cm = payload["compression_metrics"]
        print(
            f"[compiled] C={cfgs:3d} ({label:18s}): "
            f"R_flat={h['L0_flat_parts']:3d} -> tau_orb={h['L1_tau_orbits']:3d} -> "
            f"D1={h['L2_rank1_d1_boxes']:3d} -> fixed_k={h['L3_fixed_k_pole_wfsa']:2d} -> "
            f"pole_ind={h['L4_indecomp_pole_sp2_fans2_wfsa']:2d} -> "
            f"R_schema={payload['R_schema']:2d} ({cm['rule_to_schema_ratio']:5.2f}x) | "
            f"|B|={cm['elementary_bimodule_vocab_size']:3d}, states={cm['total_bond_states']:3d}, "
            f"cut_D_max={cm['max_cut_bond_rank']:2d}, edges={cm['total_wfsa_edges']:3d} -> {out_path.name}"
        )
        summary_rows.append(
            {
                "cfgs": cfgs,
                "label": label,
                "schema_file": str(out_path),
                "hierarchy": h,
                "compression_metrics": cm,
            }
        )

    (WORK / "compiler_summary.json").write_text(
        json.dumps({"null_control": null_ctrl, "compiled_targets": summary_rows}, indent=2) + "\n"
    )


if __name__ == "__main__":
    main()
