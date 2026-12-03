#!/usr/bin/env python3
"""
Phase 3 Prong 1B: Exact `0 + w + s + p` (Full 2-Ball + 1-Ring 7-Wheel) Audit
on Surviving `d = 7` Open Words (Baseline 117 AND Post-Prong-2A Survivors!).

Uses `b2_emb_matcher` with `nv = -1` (ZERO `var_set` filtering -> returns 100% of ALL
minimal `r <= 14` Pure-D embeddings anywhere in `0 + w + s + p`, including ALL `100+` hats
AND ALL `200+` fan (`p`) vertices across the full ~11,326+ verified bank!).

Evaluates 4 mathematically exact, zero-truncation regimes on every surviving `d = 7` word:
  - Regime A (`B2_rule_vars`, `{5..9+}`): standard rule-mentioned `var_set` only.
  - Regime B (`B3_all_sp`, `{5..9+}`): ALL `0 + w + s + p` embeddings (`nv = -1`), all `s, p ∈ {5..9+}`.
  - Regime C (`B3_567_wheel`, `{5, 6, 7}`): on `link ⊆ {5, 6, 7}` words, ALL `s, p ∈ {5, 6, 7}` —
    exact 1-ring 7-wheel closure WITHOUT changing any discharging rule!
  - Regime D (`B3_s567_pAll`, `s ∈ {5,6,7}, p ∈ {5..9+}`): isolates whether surviving `{5,6,7}`-link
    leaves have a `deg >= 8` vertex in `s` (hat, `100+`) vs `p` (fan, `200+`)!
Also cross-checks 100% of surviving `{5, 6, 7}` `(w, s)` 2-balls against Route 3's certified
Phase 11 exact-integer universe `post_phase11_alive.txt` (strictly READ-ONLY).
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
ROUTE3 = REPO / "NewIdeas" / "active_spine" / "route3_steinberger_r14"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp  # noqa: E402
import eval_r14_bank_on_frontier as ev  # noqa: E402
import solve_signed_b2_r14_lp as lp  # noqa: E402


def all_sp_vars(d: int, link: list[int]) -> tuple[list[int], list[int]]:
    s_vars = [100 + i for i in range(d)]
    p_vars = []
    for i in range(d):
        L = link[i]
        if L == 6:
            p_vars.append(200 + 3 * i)
        elif L == 7:
            p_vars.extend([200 + 3 * i, 200 + 3 * i + 1])
        elif L == 8:
            p_vars.extend([200 + 3 * i, 200 + 3 * i + 1, 200 + 3 * i + 2])
        elif L >= 9:
            p_vars.extend([200 + 3 * i, 200 + 3 * i + 2])
    return s_vars, p_vars


def check_word_sp_exact(
    scale: int,
    d: int,
    plus_l: list,
    minus_l: list,
    rqs: list,
    init_dom_map: dict[int, int],
    keep_all_rqs: bool = True,
) -> tuple[bool, dict[int, int] | None, int, int]:
    """
    100% exact B&B over `var_set` (optionally including ALL variables appearing in `rqs`!)
    with custom per-variable domain masks `init_dom_map[vc]` (default `31` = `{5..9}`, `7` = `{5,6,7}`).
    Returns `(closed, witness_shell, witness_q, nodes)`.
    """
    const_shift, pl, ml = ev.aggregate_rules(plus_l, minus_l)
    base = scale * (6 - d) + const_shift

    for rq in rqs:
        if len(rq) == 0:
            return True, None, 0, 0
    if base + sum(w for w, _ in pl) <= 0:
        return True, None, 0, 0

    rule_vars = {vc for _, cs in (pl + ml) for vc, _ in cs}
    # First filter out any embedding requiring a value forbidden by `init_dom_map`
    # (cannot ever fire!), and strip variables whose domain is forced or keep all in `var_set`.
    cand_rqs = []
    for rq in rqs:
        if not keep_all_rqs and not all(vc in rule_vars for vc, _ in rq):
            continue
        ok = True
        for vc, g in rq:
            dm = init_dom_map.get(vc, 31)
            if (dm & (1 << (g - 5))) == 0:
                ok = False
                break
        if ok:
            cand_rqs.append(rq)

    # Deduplicate minimal rqs
    cand_rqs.sort(key=len)
    min_rqs, min_sets = [], []
    for rq in cand_rqs:
        rs = set(rq)
        if any(s0 <= rs for s0 in min_sets):
            continue
        min_sets.append(rs)
        min_rqs.append(rq)

    # Only include variables that appear in rules OR in at least one minimal embedding
    # (if a non-rule variable appears in NO embedding covering its entire domain, note that
    # setting it to any value not appearing in embeddings escapes — our B&B domain partition handles this!)
    var_set = set(rule_vars)
    if keep_all_rqs:
        for rq in min_rqs:
            for vc, _ in rq:
                var_set.add(vc)
    vars_list = sorted(var_set)
    v2i = {v: i for i, v in enumerate(vars_list)}
    nv = len(vars_list)

    def rng_mask(lo: int, hi: int) -> int:
        m = 0
        for val in range(lo, hi + 1):
            m |= 1 << (val - 5)
        return m

    pl_c = [(w, [(v2i[vc], rng_mask(lo, hi)) for vc, (lo, hi) in cs]) for w, cs in pl]
    ml_c = [(w, [(v2i[vc], rng_mask(lo, hi)) for vc, (lo, hi) in cs]) for w, cs in ml]
    rq_c = [[(v2i[vc], 1 << (g - 5)) for vc, g in rq] for rq in min_rqs]

    var_imp = [0] * nv
    for w, cs in pl_c:
        for vi, _ in cs:
            var_imp[vi] += w * 4 + 2
    for w, cs in ml_c:
        for vi, _ in cs:
            var_imp[vi] += w * 4 + 2
    for rq in rq_c:
        for vi, _ in rq:
            var_imp[vi] += 1

    init_dom = [init_dom_map.get(vc, 31) for vc in vars_list]
    witness_holder: list[tuple[dict[int, int] | None, int]] = []
    nodes = [0]

    def dfs(dom: list[int], cur_base: int, act_p: list, act_m: list, act_r: list) -> bool:
        nodes[0] += 1
        dom = list(dom)
        while True:
            changed = False
            new_r = []
            for rq in act_r:
                sat_all = True
                falsified = False
                unforced = []
                for vi, bit in rq:
                    dmask = dom[vi]
                    if (dmask & bit) == 0:
                        falsified = True
                        break
                    if dmask != bit:
                        sat_all = False
                        unforced.append((vi, bit))
                if falsified:
                    continue
                if sat_all:
                    return True
                if len(unforced) == 1:
                    vi, bit = unforced[0]
                    dom[vi] &= ~bit
                    if dom[vi] == 0:
                        return True
                    changed = True
                    continue
                new_r.append(unforced)
            act_r = new_r
            if not changed:
                break

        nxt_p = []
        pos_rem = 0
        for w, cs in act_p:
            ok = True
            unforced = []
            for vi, mask in cs:
                dmask = dom[vi]
                if (dmask & mask) == 0:
                    ok = False
                    break
                if (dmask & ~mask) != 0:
                    unforced.append((vi, mask))
            if not ok:
                continue
            if not unforced:
                cur_base += w
            else:
                nxt_p.append((w, unforced))
                pos_rem += w

        if cur_base + pos_rem <= 0:
            return True

        nxt_m = []
        for w, cs in act_m:
            ok = True
            unforced = []
            for vi, mask in cs:
                dmask = dom[vi]
                if (dmask & mask) == 0:
                    ok = False
                    break
                if (dmask & ~mask) != 0:
                    unforced.append((vi, mask))
            if not ok:
                continue
            if not unforced:
                cur_base -= w
            else:
                nxt_m.append((w, unforced))

        if cur_base + pos_rem <= 0:
            return True

        if not nxt_p and not nxt_m:
            # Rule value `cur_base > 0` is now determined! Now we ONLY need to check whether
            # the remaining CSP `act_r` is SAT (has an assignment avoiding all embeddings!).
            if not act_r:
                sh = {vars_list[i]: dom[i].bit_length() + 4 for i in range(nv)}
                witness_holder.append((sh, cur_base))
                return False
            # Pick most constrained variable in shortest clause of `act_r` (MRV + shortest-clause)!
            min_len = min(len(rq) for rq in act_r)
            sc = Counter()
            for rq in act_r:
                wt = 10 if len(rq) == min_len else 1
                for vi, _ in rq:
                    sc[vi] += wt
            best_v = max(sc.items(), key=lambda kv: (kv[1], -bin(dom[kv[0]]).count("1")))[0]
        else:
            scores = Counter()
            for w, cs in nxt_p:
                for vi, _ in cs:
                    scores[vi] += w * 4 + 1
            for w, cs in nxt_m:
                for vi, _ in cs:
                    scores[vi] += w * 4 + 1
            for rq in act_r:
                for vi, _ in rq:
                    if vi in scores:
                        scores[vi] += 2
            best_v = max(scores.items(), key=lambda kv: (kv[1], var_imp[kv[0]]))[0]

        v_masks = []
        for _, cs in nxt_p:
            for vi, m in cs:
                if vi == best_v:
                    v_masks.append(m)
        for _, cs in nxt_m:
            for vi, m in cs:
                if vi == best_v:
                    v_masks.append(m)
        for rq in act_r:
            for vi, m in rq:
                if vi == best_v:
                    v_masks.append(m)

        dmask = dom[best_v]
        for blk in lp._partition_domain(dmask, v_masks):
            rep_bit = 1 << (blk.bit_length() - 1)
            dom2 = list(dom)
            dom2[best_v] = rep_bit
            if not dfs(dom2, cur_base, nxt_p, nxt_m, act_r):
                return False
        return True

    if dfs(init_dom, base, pl_c, ml_c, rq_c):
        return True, None, 0, nodes[0]
    return False, witness_holder[0][0], witness_holder[0][1], nodes[0]


def load_route3_p11_alive_d7() -> set[tuple[tuple[int, ...], tuple[int, ...]]]:
    """Load canonical dihedral `(w, s)` pairs for d=7 from Route 3's certified Phase 11 universe."""
    path = ROUTE3 / "post_phase11_alive.txt"
    alive = set()
    if not path.is_file():
        return alive
    for line in path.read_text(encoding="utf-8").splitlines():
        parts = line.split()
        if len(parts) >= 4 and parts[1] == "7":
            w = tuple(int(c) for c in parts[2])
            s = tuple(int(c) for c in parts[3])
            alive.add(canon_ws(list(w), list(s)))
    return alive


def canon_ws(w: list[int], s: list[int]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    d = len(w)
    best = None
    for sh in range(d):
        w1 = tuple(w[(sh + k) % d] for k in range(d))
        s1 = tuple(s[(sh + k) % d] for k in range(d))
        cand = (w1, s1)
        if best is None or cand < best:
            best = cand
        # Mirror reverses cycle: w'[k] = w[sh - k], hat between w'[k] and w'[k+1] is hat between w[sh-k-1] and w[sh-k] = s[sh - k - 1]!
        w2 = tuple(w[(sh - k) % d] for k in range(d))
        s2 = tuple(s[(sh - k - 1) % d] for k in range(d))
        cand2 = (w2, s2)
        if cand2 < best:
            best = cand2
    return best


def audit_ruleset_b3(label: str, rules: list, scale: int, d7_links: list[list[int]], bank_txt: Path, p11_alive: set) -> dict:
    t0 = time.time()
    by_nu = {5: [], 6: [], 7: [], 8: []}
    for rl in rules:
        by_nu[rl[0]].append(rl)

    # Query `b2_emb_matcher` ONCE with `nv = -1` (ALL minimal `0 + w + s + p` embeddings!)
    queries = [(idx, 7, lk, []) for idx, lk in enumerate(d7_links)]
    # Note: `query_matcher_stage` passes len(vt); let's invoke `b2_emb_matcher` directly with `nv = -1`!
    import subprocess
    inp_lines = [f"{idx} 7 " + " ".join(str(x) for x in lk) + " -1" for idx, lk in enumerate(d7_links)]
    proc = subprocess.run(
        [str(HERE / "b2_emb_matcher"), str(bank_txt), "4", "-1"],
        input="\n".join(inp_lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    embs_by_idx: dict[int, list[list[tuple[int, int]]]] = {}
    for line in proc.stdout.splitlines():
        toks = line.split()
        if not toks or toks[0] != "W":
            continue
        wid = int(toks[1])
        ne = int(toks[2])
        pos = 3
        rqs = []
        for _ in range(ne):
            pos += 1  # cid
            k = int(toks[pos])
            pos += 1
            rq = []
            for _ in range(k):
                vc = int(toks[pos])
                g = int(toks[pos + 1])
                pos += 2
                rq.append((vc, g))
            rqs.append(rq)
        embs_by_idx[wid] = rqs
    t_match = time.time() - t0
    tot_embs = sum(len(v) for v in embs_by_idx.values())
    print(f"[{label}] Matched ALL 0+w+s+p embeddings (`nv=-1`) for {len(d7_links)} d=7 words: {tot_embs:,} embs in {t_match:.1f}s")

    regA_open, regB_open, regC_567_open, regD_s567_open = [], [], [], []
    n_567_links = 0
    n_567_closed_in_C = 0
    n_567_closed_in_D = 0
    p11_witness_in_alive = 0
    p11_witness_total = 0

    for idx, link in enumerate(d7_links):
        fit = gfp._make_sym_fitter(7, link)
        pl, ml = [], []
        for i in range(7):
            for rl in by_nu[7]:
                rs = fit(True, i, rl)
                if rs is not None:
                    w, cs = rs
                    if w > 0:
                        ml.append((w, cs))
                    elif w < 0:
                        pl.append((-w, cs))
        for i in range(7):
            L = link[i]
            if L <= 8:
                for rl in by_nu[L]:
                    rs = fit(False, i, rl)
                    if rs is not None:
                        w, cs = rs
                        if w > 0:
                            pl.append((w, cs))
                        elif w < 0:
                            ml.append((-w, cs))

        rqs = embs_by_idx.get(idx, [])
        s_vars, p_vars = all_sp_vars(7, link)
        dom_all = {vc: 31 for vc in s_vars + p_vars}

        cA, shA, qA, _ = check_word_sp_exact(scale, 7, pl, ml, rqs, dom_all, keep_all_rqs=False)
        if not cA:
            regA_open.append({"link": link, "q": qA})

        cB, shB, qB, _ = check_word_sp_exact(scale, 7, pl, ml, rqs, dom_all, keep_all_rqs=True)
        if not cB:
            regB_open.append({"link": link, "q": qB, "witness": shB})

        if max(link) <= 7:
            n_567_links += 1
            dom_567 = {vc: 7 for vc in s_vars + p_vars}
            cC, shC, qC, ndC = check_word_sp_exact(scale, 7, pl, ml, rqs, dom_567, keep_all_rqs=True)
            if cC:
                n_567_closed_in_C += 1
            else:
                # Check if witness (w, s) is in Route 3's certified Phase 11 alive universe!
                s_vec = [shC.get(100 + i, 7) for i in range(7)]
                in_p11 = canon_ws(link, s_vec) in p11_alive
                p11_witness_total += 1
                if in_p11:
                    p11_witness_in_alive += 1
                regC_567_open.append({"link": link, "q": qC, "s_wit": s_vec, "in_p11_alive": in_p11, "nodes": ndC})

            dom_s567 = {**{vc: 7 for vc in s_vars}, **{vc: 31 for vc in p_vars}}
            cD, shD, qD, _ = check_word_sp_exact(scale, 7, pl, ml, rqs, dom_s567, keep_all_rqs=True)
            if cD:
                n_567_closed_in_D += 1
            else:
                regD_s567_open.append({"link": link, "q": qD})

    res = {
        "label": label,
        "bank_txt": bank_txt.name,
        "n_input_d7_links": len(d7_links),
        "total_0wsp_embs": tot_embs,
        "elapsed_s": round(time.time() - t0, 2),
        "regime_A_B2_rule_vars_open": len(regA_open),
        "regime_B_B3_all_sp_5to9_open": len(regB_open),
        "n_567_links": n_567_links,
        "regime_C_567_0wsp_wheel_closed": n_567_closed_in_C,
        "regime_C_567_0wsp_wheel_open": len(regC_567_open),
        "regime_D_s567_pAll_closed": n_567_closed_in_D,
        "regime_D_s567_pAll_open": len(regD_s567_open),
        "p11_alive_witness_match": f"{p11_witness_in_alive}/{p11_witness_total}",
        "regime_C_open_details": regC_567_open,
        "regime_B_open_lmax": dict(sorted(Counter(max(x["link"]) for x in regB_open).items())),
    }
    print(
        f"  [{label}] A(B2-rule)={res['regime_A_B2_rule_vars_open']} | B(0+w+s+p,5..9+)={res['regime_B_B3_all_sp_5to9_open']} "
        f"(lmax={res['regime_B_open_lmax']}) | C(567 0+w+s+p wheel): CLOSED {n_567_closed_in_C}/{n_567_links}, "
        f"OPEN {len(regC_567_open)}/{n_567_links} (p11_alive_witness={res['p11_alive_witness_match']}) "
        f"| D(s∈567,p∈5..9+): CLOSED {n_567_closed_in_D}/{n_567_links} ({res['elapsed_s']}s)"
    )
    return res


def main() -> None:
    p11_alive = load_route3_p11_alive_d7()
    print(f"Loaded Route 3 Phase 11 certified d=7 alive 2-balls: {len(p11_alive):,}")

    def to_sc(sc):
        return (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])

    reports = {}

    # 1. Baseline 56-schema (106-rule) 117 d=7 survivors on latest bank!
    bank_txt = HERE / "unified_pured_r14_bank_v7.txt"
    if not bank_txt.is_file():
        bank_txt = HERE / "unified_pured_r14_bank_v6.txt"
    if not bank_txt.is_file():
        bank_txt = HERE / "unified_pured_r14_bank_v5.txt"
    if not bank_txt.is_file():
        bank_txt = HERE / "unified_pured_r14_bank_v4p11.txt"
    r2 = json.load(open(HERE / "round2_smash_under_100_results.json", encoding="utf-8"))
    sc56 = [to_sc(s) for s in r2["final_schemas"]]
    rls106 = ev.expand_signed_schemas(sc56)
    p1 = json.load(open(HERE / "prong1_r3_1965_recheck.json", encoding="utf-8"))
    links117 = [w["link"] for w in p1["d7_v4_eval"]["open_words"]]
    reports["baseline_56sch_117"] = audit_ruleset_b3("BASELINE_56sch_117", rls106, 10, links117, bank_txt, p11_alive)

    # 2. Post-Prong-2A survivors (96 words)
    p2a_path = HERE / "prong2a_crush_deg89_results.json"
    if p2a_path.is_file():
        p2a = json.load(open(p2a_path, encoding="utf-8"))
        sc_p2a = [to_sc(s) for s in p2a["final_schemas"]]
        rls_p2a = ev.expand_signed_schemas(sc_p2a)
        links_p2a = [w["link"] for w in p2a["final_full_audit"]["open_words"] if w["d"] == 7]
        reports["post_prong2a"] = audit_ruleset_b3(
            f"POST_PRONG2A_{len(sc_p2a)}sch_{len(links_p2a)}", rls_p2a, 10, links_p2a, bank_txt, p11_alive
        )

    # 3. Post-Prong-2B survivors (53 words!)
    p2b_path = HERE / "prong2b_smash_all_results.json"
    if p2b_path.is_file():
        p2b = json.load(open(p2b_path, encoding="utf-8"))
        sc_p2b = [to_sc(s) for s in p2b["final_schemas"]]
        rls_p2b = ev.expand_signed_schemas(sc_p2b)
        links_p2b = [w["link"] for w in p2b["final_full_audit"]["open_words"] if w["d"] == 7]
        reports["post_prong2b"] = audit_ruleset_b3(
            f"POST_PRONG2B_{len(sc_p2b)}sch_{len(links_p2b)}", rls_p2b, 10, links_p2b, bank_txt, p11_alive
        )

    # 4. Post-Prong-2C survivors (38 words!)
    p2c_path = HERE / "prong2c_surgical_cdcl_results.json"
    if p2c_path.is_file():
        p2c = json.load(open(p2c_path, encoding="utf-8"))
        sc_p2c = [to_sc(s) for s in p2c["final_schemas"]]
        rls_p2c = ev.expand_signed_schemas(sc_p2c)
        links_p2c = [w["link"] for w in p2c["final_full_audit"]["open_words"] if w["d"] == 7]
        reports["post_prong2c"] = audit_ruleset_b3(
            f"POST_PRONG2C_{len(sc_p2c)}sch_{len(links_p2c)}", rls_p2c, 10, links_p2c, bank_txt, p11_alive
        )

    out_path = HERE / "prong1b_b3_wheel_audit_results.json"
    out_path.write_text(json.dumps(reports, indent=2), encoding="utf-8")
    print(f"SAVED {out_path.name}!")


if __name__ == "__main__":
    main()
