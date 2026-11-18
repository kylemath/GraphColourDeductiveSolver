#!/usr/bin/env python3
"""Build fast_widen.cpp with:
1. Sharded on-demand FULL_REL_SET EmbCache
2. Precomputed small_windows[5..8] + cached Karp windows (9..d_max) when Karp potential unchanged
3. Exact dirty-part multiset term diff (skips DFS whenever modified parts generate identical Insts on W)
4. Hot counterexample cache + multi-thread early abort
5. QuickXplain-batched greedy orbit widening for [5,9] + [6,9], [5,8], [7,9], [5,7], [8,9], [5,6].
"""

SRC = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/fast_compress.cpp"
DST = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/fast_widen.cpp"

with open(SRC) as f:
    lines = f.readlines()

assert "struct LeafRecord" in lines[1161] and "int main(" in lines[1170]
core = "".join(lines[:1169])

driver = r"""
#include <array>
#include <cstdint>
#include <deque>
#include <memory>

struct CompactWitness {
    int cfg_id;
    std::vector<std::pair<int, int>> req;
};

struct EmbCache {
    static constexpr int N_SHARDS = 256;
    struct Shard {
        std::mutex mtx;
        std::unordered_map<std::string, std::shared_ptr<const std::vector<CompactWitness>>> map;
    };
    std::array<Shard, N_SHARDS> shards;
    std::atomic<long long> hits{0}, misses{0};

    static std::string make_key(int d, const std::vector<int>& link) {
        std::string k;
        k.reserve(1 + d);
        k.push_back(char(d));
        for (int x : link) k.push_back(char(x));
        return k;
    }

    std::shared_ptr<const std::vector<CompactWitness>> get_or_build(
        const Window& W, const std::vector<Config>& active_cfgs) {
        std::string key = make_key(W.d, W.link);
        size_t h = std::hash<std::string>{}(key) & (N_SHARDS - 1);
        {
            std::lock_guard<std::mutex> lk(shards[h].mtx);
            auto it = shards[h].map.find(key);
            if (it != shards[h].map.end()) {
                hits.fetch_add(1, std::memory_order_relaxed);
                return it->second;
            }
        }
        misses.fetch_add(1, std::memory_order_relaxed);
        std::set<int> full_rel;
        for (int i = 0; i < W.d; ++i) {
            full_rel.insert(100 + i);
            int kp = npriv(W.link[i]);
            for (int j = 1; j <= kp; ++j) {
                if (W.link[i] >= 9 && j == 2) continue;
                full_rel.insert(200 + 3 * i + (j - 1));
            }
        }
        auto raw = find_link_embeddings(W, active_cfgs, full_rel, false);
        auto vec = std::make_shared<std::vector<CompactWitness>>();
        vec->reserve(raw.size());
        for (auto& ew : raw) {
            vec->push_back({ew.cfg_id, std::move(ew.req)});
        }
        std::lock_guard<std::mutex> lk(shards[h].mtx);
        auto [it, inserted] = shards[h].map.emplace(std::move(key), std::move(vec));
        return it->second;
    }
};

struct CachedReqs {
    int nr = 0;
    std::vector<int> cfg_of;
    std::vector<int> init_rem;
    std::vector<std::vector<std::vector<int>>> sat_req, killed_req;

    CachedReqs(const PreparedDFS& pd, const std::vector<CompactWitness>& full_cands) {
        std::array<uint8_t, 512> in_rel{};
        std::set<int> big_rel;
        for (int vc : pd.vars) {
            if (0 <= vc && vc < 512) in_rel[vc] = 1;
            else big_rel.insert(vc);
        }
        std::vector<const CompactWitness*> kept;
        kept.reserve(full_cands.size());
        for (const auto& cw : full_cands) {
            bool ok = true;
            for (const auto& [vc, dg] : cw.req) {
                if (0 <= vc && vc < 512) {
                    if (!in_rel[vc]) { ok = false; break; }
                } else if (!big_rel.count(vc)) {
                    ok = false; break;
                }
            }
            if (ok) kept.push_back(&cw);
        }

        nr = (int)kept.size();
        cfg_of.resize(nr);
        init_rem.resize(nr);
        int vpos[512];
        std::fill(std::begin(vpos), std::end(vpos), -1);
        std::unordered_map<int, int> big_vpos;
        for (int k = 0; k < pd.nv; ++k) {
            if (0 <= pd.vars[k] && pd.vars[k] < 512) vpos[pd.vars[k]] = k;
            else big_vpos[pd.vars[k]] = k;
        }

        sat_req.resize(pd.nv);
        killed_req.resize(pd.nv);
        for (int k = 0; k < pd.nv; ++k) {
            int nb = (int)pd.classes[k].size();
            sat_req[k].resize(nb);
            killed_req[k].resize(nb);
        }

        for (int r = 0; r < nr; ++r) {
            cfg_of[r] = kept[r]->cfg_id;
            init_rem[r] = (int)kept[r]->req.size();
            for (const auto& [vc, deg_req] : kept[r]->req) {
                int k = (0 <= vc && vc < 512) ? vpos[vc] : big_vpos.at(vc);
                for (int b = 0; b < (int)pd.classes[k].size(); ++b) {
                    const auto& S = pd.classes[k][b];
                    if (S.size() == 1 && S[0] == deg_req) sat_req[k][b].push_back(r);
                    else killed_req[k][b].push_back(r);
                }
            }
        }
    }
};

struct TermSig {
    bool is_plus;
    int weight;
    bool open;
    std::vector<Cond> conds;
    bool operator<(const TermSig& o) const {
        return std::tie(is_plus, weight, open, conds) < std::tie(o.is_plus, o.weight, o.open, o.conds);
    }
    bool operator==(const TermSig& o) const {
        return std::tie(is_plus, weight, open, conds) == std::tie(o.is_plus, o.weight, o.open, o.conds);
    }
};

static void collect_subset_terms(const Window& W, const std::vector<Part>& parts,
                                 const std::vector<int>& part_idxs, std::vector<TermSig>& out) {
    out.clear();
    for (int pidx : part_idxs) {
        const Part& p = parts[pidx];
        if (p.weight == 0) continue;
        if (5 <= W.d && W.d <= 8 && p.n == W.d) {
            for (int a = 0; a < W.d; ++a) {
                Inst inst;
                if (fit_part(W, 0, p, a, inst)) {
                    assert(!inst.open);
                    if (p.weight > 0) {
                        out.push_back({false, p.weight, false, std::move(inst.conds)});
                    } else {
                        out.push_back({true, -p.weight, false, std::move(inst.conds)});
                    }
                }
            }
        }
        for (int i = 0; i < W.d; ++i) {
            int L = W.link[i];
            if (L <= 8 && p.n == L) {
                Inst inst;
                if (fit_part(W, 1 + i, p, L - 2, inst)) {
                    if (p.weight > 0) {
                        out.push_back({true, p.weight, inst.open, std::move(inst.conds)});
                    } else if (!inst.open) {
                        out.push_back({false, -p.weight, false, std::move(inst.conds)});
                    }
                }
            }
        }
    }
    std::sort(out.begin(), out.end());
}

static bool same_dirty_terms(const Window& W, const std::vector<Part>& cur_parts,
                             const std::vector<Part>& cand_parts, const std::vector<int>& dirty_idxs) {
    std::vector<TermSig> s_cur, s_cand;
    collect_subset_terms(W, cur_parts, dirty_idxs, s_cur);
    collect_subset_terms(W, cand_parts, dirty_idxs, s_cand);
    return s_cur == s_cand;
}

static bool check_single_word(const Window& W, int scale_M, const std::vector<Part>& parts,
                              const std::vector<Config>& active_cfgs, EmbCache& cache,
                              const std::atomic<bool>* ext_abort = nullptr) {
    std::vector<Inst> plus_t, minus_t;
    build_ub_terms(W, parts, plus_t, minus_t);
    int base = scale_M * (6 - W.d);
    int init_p = 0, init_m = 0;
    for (const auto& x : plus_t) init_p += x.weight;
    for (const auto& x : minus_t) if (x.conds.empty()) init_m += x.weight;
    if (base + init_p - init_m <= 0) return true; // safe

    PreparedDFS pd(base, plus_t, minus_t);
    auto full_cands = cache.get_or_build(W, active_cfgs);
    CachedReqs pr_S(pd, *full_cands);

    std::vector<int> dead_p(plus_t.size(), 0), dead_m(minus_t.size(), 0);
    std::vector<int> rem_m = pd.init_rem_minus;
    std::vector<int> dead_r(pr_S.nr, 0), rem_r = pr_S.init_rem;
    bool violated = false;

    auto dfs = [&](auto& self, int depth, int cur_p, int cur_m) -> void {
        if (violated || (ext_abort && ext_abort->load(std::memory_order_relaxed))) return;
        int ub = base + cur_p - cur_m;
        if (ub <= 0) return;

        for (int r = 0; r < pr_S.nr; ++r) {
            if (dead_r[r] == 0 && rem_r[r] == 0) return;
        }
        if (depth == pd.nv) {
            violated = true;
            return;
        }
        int nb = (int)pd.classes[depth].size();
        for (int b = 0; b < nb; ++b) {
            int np = cur_p, nm = cur_m;
            for (int t : pd.killed_plus[depth][b]) {
                if (dead_p[t] == 0) np -= pd.w_plus[t];
                dead_p[t]++;
            }
            for (int t : pd.sat_minus[depth][b]) {
                rem_m[t]--;
                if (rem_m[t] == 0 && dead_m[t] == 0) nm += pd.w_minus[t];
            }
            for (int t : pd.killed_minus[depth][b]) dead_m[t]++;
            for (int r : pr_S.sat_req[depth][b]) rem_r[r]--;
            for (int r : pr_S.killed_req[depth][b]) dead_r[r]++;

            self(self, depth + 1, np, nm);

            for (int t : pd.killed_plus[depth][b]) dead_p[t]--;
            for (int t : pd.sat_minus[depth][b]) rem_m[t]++;
            for (int t : pd.killed_minus[depth][b]) dead_m[t]--;
            for (int r : pr_S.sat_req[depth][b]) rem_r[r]++;
            for (int r : pr_S.killed_req[depth][b]) dead_r[r]--;

            if (violated || (ext_abort && ext_abort->load(std::memory_order_relaxed))) return;
        }
    };
    dfs(dfs, 0, pd.init_plus_sum, pd.init_sure_minus_sum);
    return !violated;
}

static bool same_kr(const KarpResult& a, const KarpResult& b) {
    if (a.P_num != b.P_num || a.Q_den != b.Q_den || a.tail_d0 != b.tail_d0) return false;
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j)
            for (int k = 0; k < 5; ++k)
                for (int l = 0; l < 5; ++l)
                    for (int m = 0; m < 5; ++m)
                        if (a.CP[i][j][k][l][m] != b.CP[i][j][k][l][m] ||
                            a.E_shift[i][j][k][l][m] != b.E_shift[i][j][k][l][m]) return false;
    return true;
}

static bool word_is_karp_cplus(int d, const std::vector<int>& L, int scale_M, const KarpResult& kr) {
    long long cyc = (long long)scale_M * (6 - d);
    for (int i = 0; i < d; ++i) {
        cyc += kr.CP[L[(i + d - 2) % d] - 5][L[(i + d - 1) % d] - 5][L[i] - 5]
                    [L[(i + 1) % d] - 5][L[(i + 2) % d] - 5];
    }
    return cyc > 0;
}

struct Verifier {
    int scale_M;
    int n_threads;
    const std::vector<Config>& active_cfgs;
    EmbCache& cache;
    std::vector<std::vector<Window>> small_windows; // d = 5..8
    std::map<int, std::vector<Window>> cur_karp_windows; // d >= 9 for current cur_kr
    std::deque<std::pair<int, std::vector<int>>> hot_words;
    std::mutex hot_mtx;

    long long checks_total = 0;
    long long karp_rejects = 0;
    long long hot_rejects = 0;
    long long dfs_rejects = 0;
    long long full_passes = 0;
    std::atomic<long long> dirty_skipped{0};
    std::atomic<long long> words_checked{0};

    Verifier(int scale_M_, int n_threads_, const std::vector<Config>& active_cfgs_, EmbCache& cache_)
        : scale_M(scale_M_), n_threads(n_threads_), active_cfgs(active_cfgs_), cache(cache_), small_windows(9) {
        for (int d = 5; d <= 8; ++d) {
            auto words = gen_canon_links_small(d);
            small_windows[d].reserve(words.size());
            for (const auto& w : words) small_windows[d].emplace_back(d, w);
        }
    }

    void init_karp_windows(const KarpResult& kr) {
        cur_karp_windows.clear();
        int d_max = std::max(17, kr.tail_d0);
        for (int d = 9; d <= d_max; ++d) {
            auto words = gen_cplus_words_karp(d, scale_M, kr);
            if (words.empty()) continue;
            auto& vec = cur_karp_windows[d];
            vec.reserve(words.size());
            for (const auto& w : words) vec.emplace_back(d, w);
        }
    }

    void add_hot(int d, const std::vector<int>& link) {
        std::lock_guard<std::mutex> lk(hot_mtx);
        for (auto it = hot_words.begin(); it != hot_words.end(); ++it) {
            if (it->first == d && it->second == link) {
                auto item = std::move(*it);
                hot_words.erase(it);
                hot_words.push_front(std::move(item));
                return;
            }
        }
        hot_words.push_front({d, link});
        if (hot_words.size() > 512) hot_words.pop_back();
    }

    static bool touches_mask(int d, const std::vector<int>& link, uint32_t h_mask) {
        if (d < 32 && ((h_mask >> d) & 1U)) return true;
        for (int v : link) if (v < 32 && ((h_mask >> v) & 1U)) return true;
        return false;
    }

    bool verify(const std::vector<Part>& cur_parts, const std::vector<Part>& cand_parts,
                const KarpResult& cur_kr, uint32_t h_mask, const std::vector<int>& dirty_idxs,
                KarpResult& out_kr, bool force_all = false) {
        checks_total++;
        out_kr = solve_karp_potential(scale_M, cand_parts);
        if (out_kr.tail_d0 > 30 || out_kr.P_num >= (long long)scale_M * out_kr.Q_den) {
            karp_rejects++;
            return false;
        }
        bool kr_eq = (!force_all && same_kr(cur_kr, out_kr));

        // 1. Check hot counterexamples first
        if (!hot_words.empty()) {
            std::vector<std::pair<int, std::vector<int>>> hw_snap;
            {
                std::lock_guard<std::mutex> lk(hot_mtx);
                hw_snap.assign(hot_words.begin(), hot_words.end());
            }
            for (const auto& [hd, hlink] : hw_snap) {
                if (kr_eq && !touches_mask(hd, hlink, h_mask)) continue;
                if (hd >= 9 && !word_is_karp_cplus(hd, hlink, scale_M, out_kr)) continue;
                Window W(hd, hlink);
                if (!force_all && (hd <= 8 || kr_eq) && same_dirty_terms(W, cur_parts, cand_parts, dirty_idxs)) {
                    continue;
                }
                words_checked.fetch_add(1, std::memory_order_relaxed);
                if (!check_single_word(W, scale_M, cand_parts, active_cfgs, cache, nullptr)) {
                    add_hot(hd, hlink);
                    hot_rejects++;
                    return false;
                }
            }
        }

        // Build Karp windows if kr changed (or force_all)
        int d_max = std::max(17, out_kr.tail_d0);
        std::map<int, std::vector<Window>> temp_karp_windows;
        if (!kr_eq) {
            for (int d = 9; d <= d_max; ++d) {
                auto words = gen_cplus_words_karp(d, scale_M, out_kr);
                if (words.empty()) continue;
                auto& vec = temp_karp_windows[d];
                vec.reserve(words.size());
                for (const auto& w : words) vec.emplace_back(d, w);
            }
        }

        // 2. Check all degrees d = 5 .. d_max (dirty hubs first among 5..8, then remaining 5..8, then 9..d_max)
        std::vector<int> deg_order;
        for (int d = 5; d <= 8; ++d) if ((h_mask >> d) & 1U) deg_order.push_back(d);
        for (int d = 5; d <= 8; ++d) if (!((h_mask >> d) & 1U)) deg_order.push_back(d);
        for (int d = 9; d <= d_max; ++d) deg_order.push_back(d);

        for (int d : deg_order) {
            const std::vector<Window>* wlist = nullptr;
            if (d <= 8) {
                wlist = &small_windows[d];
            } else {
                const auto& kmap = kr_eq ? cur_karp_windows : temp_karp_windows;
                auto it = kmap.find(d);
                if (it == kmap.end() || it->second.empty()) continue;
                wlist = &it->second;
            }
            int nw = (int)wlist->size();
            if (nw == 0) continue;

            std::atomic<int> next_idx{0};
            std::atomic<bool> failed{false};
            int fail_idx = -1;
            std::mutex fail_mtx;

            int nt = std::min(n_threads, nw);
            std::vector<std::thread> threads;
            threads.reserve(nt);
            for (int ti = 0; ti < nt; ++ti) {
                threads.emplace_back([&]() {
                    std::vector<TermSig> s_cur, s_cand;
                    while (!failed.load(std::memory_order_relaxed)) {
                        int idx = next_idx.fetch_add(1, std::memory_order_relaxed);
                        if (idx >= nw) break;
                        const Window& W = (*wlist)[idx];
                        if (!force_all && (d <= 8 || kr_eq)) {
                            if (!touches_mask(W.d, W.link, h_mask)) {
                                dirty_skipped.fetch_add(1, std::memory_order_relaxed);
                                continue;
                            }
                            collect_subset_terms(W, cur_parts, dirty_idxs, s_cur);
                            collect_subset_terms(W, cand_parts, dirty_idxs, s_cand);
                            if (s_cur == s_cand) {
                                dirty_skipped.fetch_add(1, std::memory_order_relaxed);
                                continue;
                            }
                        }
                        words_checked.fetch_add(1, std::memory_order_relaxed);
                        if (!check_single_word(W, scale_M, cand_parts, active_cfgs, cache, &failed)) {
                            std::lock_guard<std::mutex> lk(fail_mtx);
                            if (!failed.load()) {
                                failed.store(true);
                                fail_idx = idx;
                            }
                            return;
                        }
                    }
                });
            }
            for (auto& th : threads) th.join();
            if (failed.load()) {
                if (fail_idx >= 0) add_hot(d, (*wlist)[fail_idx].link);
                dfs_rejects++;
                return false;
            }
        }
        if (!kr_eq) {
            cur_karp_windows = std::move(temp_karp_windows);
        }
        full_passes++;
        return true;
    }
};

// --- Rule Cleaning & Mirror-Class Orbit Extraction ---
static void clean_part(Part& p) {
    for (auto& sb : p.subs) {
        if (!sb.fans.empty()) {
            bool all_full = true;
            for (const auto& f : sb.fans) if (!f.is_full()) { all_full = false; break; }
            if (all_full) sb.fans.clear();
        }
    }
}

using SlotKey = std::tuple<int, std::vector<std::tuple<int, int, int, int, std::vector<std::pair<int, int>>>>>;
static SlotKey part_slot_key(const Part& p) {
    std::vector<std::tuple<int, int, int, int, std::vector<std::pair<int, int>>>> v;
    v.reserve(p.n);
    for (const auto& sb : p.subs) {
        std::vector<std::pair<int, int>> fs;
        for (const auto& f : sb.fans) fs.push_back({f.lo, f.hi});
        v.emplace_back(sb.sp.lo, sb.sp.hi, sb.hat.lo, sb.hat.hi, std::move(fs));
    }
    return {p.n, std::move(v)};
}

static Part mirror_part_geom(const Part& p) {
    Part mp = p;
    int n = p.n;
    for (int k = 0; k < n; ++k) {
        int sk = (4 - k + n * 10) % n;
        int hk = (5 - k + n * 10) % n;
        mp.subs[k].sp = p.subs[sk].sp;
        mp.subs[k].hat = p.subs[hk].hat;
        mp.subs[k].fans = p.subs[sk].fans;
        std::reverse(mp.subs[k].fans.begin(), mp.subs[k].fans.end());
    }
    clean_part(mp);
    return mp;
}

struct MirrorClass {
    int p1 = -1;
    int p2 = -1;
};

static std::vector<MirrorClass> build_mirror_classes(const std::vector<Part>& parts) {
    int np = (int)parts.size();
    std::map<std::pair<SlotKey, int>, std::vector<int>> by_key;
    for (int i = 0; i < np; ++i) {
        Part cp = parts[i];
        clean_part(cp);
        by_key[{part_slot_key(cp), cp.weight}].push_back(i);
    }
    std::vector<bool> used(np, false);
    std::vector<MirrorClass> classes;
    for (int i = 0; i < np; ++i) {
        if (used[i]) continue;
        Part mp = mirror_part_geom(parts[i]);
        auto mk = std::make_pair(part_slot_key(mp), mp.weight);
        if (mk == std::make_pair(part_slot_key(parts[i]), parts[i].weight) && by_key[mk].size() % 2 == 1) {
            used[i] = true;
            classes.push_back({i, -1});
        } else {
            auto& vec = by_key[mk];
            int j = -1;
            for (int cand : vec) {
                if (!used[cand] && cand != i) { j = cand; break; }
            }
            if (j == -1 && mk == std::make_pair(part_slot_key(parts[i]), parts[i].weight)) {
                used[i] = true;
                classes.push_back({i, -1});
            } else {
                assert(j != -1 && "Input rules must be mirror-closed!");
                used[i] = true;
                used[j] = true;
                classes.push_back({i, j});
            }
        }
    }
    return classes;
}

struct Coord {
    int pidx;
    int kind; // 0=fan, 1=hat, 2=sp
    int j;
    int k;
};

struct Orbit {
    int h;
    int w;
    int kind; // 0=fan, 1=hat, 2=sp
    Range iv;
    std::vector<Coord> coords;
};

static std::vector<Orbit> extract_orbits(const std::vector<Part>& parts, const std::vector<MirrorClass>& classes) {
    std::vector<Orbit> out;
    for (const auto& mc : classes) {
        int idx0 = mc.p1;
        bool is_self = (mc.p2 == -1);
        const Part& p0 = parts[idx0];
        int h = p0.n;
        std::set<std::tuple<int, int, int>> seen;
        for (int j = 0; j < h; ++j) {
            const Sub& sb = p0.subs[j];
            if (!sb.fans.empty()) {
                int nf = (int)sb.fans.size();
                int mj = (4 - j + h * 10) % h;
                for (int k = 0; k < nf; ++k) {
                    if (!sb.fans[k].is_full() && !seen.count({0, j, k})) {
                        int mk = nf - 1 - k;
                        std::vector<Coord> coords;
                        if (is_self) {
                            seen.insert({0, j, k});
                            seen.insert({0, mj, mk});
                            coords.push_back({idx0, 0, j, k});
                            if (!(j == mj && k == mk)) coords.push_back({idx0, 0, mj, mk});
                        } else {
                            seen.insert({0, j, k});
                            coords.push_back({mc.p1, 0, j, k});
                            coords.push_back({mc.p2, 0, mj, mk});
                        }
                        out.push_back({h, p0.weight, 0, sb.fans[k], std::move(coords)});
                    }
                }
            }
            if (!sb.hat.is_full() && !seen.count({1, j, 0})) {
                int mj = (5 - j + h * 10) % h;
                std::vector<Coord> coords;
                if (is_self) {
                    seen.insert({1, j, 0});
                    seen.insert({1, mj, 0});
                    coords.push_back({idx0, 1, j, 0});
                    if (j != mj) coords.push_back({idx0, 1, mj, 0});
                } else {
                    seen.insert({1, j, 0});
                    coords.push_back({mc.p1, 1, j, 0});
                    coords.push_back({mc.p2, 1, mj, 0});
                }
                out.push_back({h, p0.weight, 1, sb.hat, std::move(coords)});
            }
            if (!sb.sp.is_full() && sb.fans.empty() && !seen.count({2, j, 0})) {
                int mj = (4 - j + h * 10) % h;
                std::vector<Coord> coords;
                if (is_self) {
                    seen.insert({2, j, 0});
                    seen.insert({2, mj, 0});
                    coords.push_back({idx0, 2, j, 0});
                    if (j != mj) coords.push_back({idx0, 2, mj, 0});
                } else {
                    seen.insert({2, j, 0});
                    coords.push_back({mc.p1, 2, j, 0});
                    coords.push_back({mc.p2, 2, mj, 0});
                }
                out.push_back({h, p0.weight, 2, sb.sp, std::move(coords)});
            }
        }
    }
    return out;
}

static uint32_t apply_orbits(std::vector<Part>& parts, const std::vector<Orbit>& orbits,
                             const std::vector<int>& idxs, Range target_iv, std::vector<int>& dirty_idxs) {
    uint32_t h_mask = 0;
    std::set<int> touched;
    for (int oid : idxs) {
        const auto& orb = orbits[oid];
        for (const auto& c : orb.coords) {
            Part& p = parts[c.pidx];
            touched.insert(c.pidx);
            h_mask |= (1U << p.n);
            Sub& sb = p.subs[c.j];
            if (c.kind == 0) {
                assert(c.k < (int)sb.fans.size());
                sb.fans[c.k] = target_iv;
            } else if (c.kind == 1) {
                sb.hat = target_iv;
            } else {
                assert(sb.fans.empty());
                sb.sp = target_iv;
            }
        }
    }
    dirty_idxs.assign(touched.begin(), touched.end());
    for (int pidx : dirty_idxs) clean_part(parts[pidx]);
    return h_mask;
}

static void save_rules_txt(const std::string& path, int scale_M, const std::vector<Part>& parts) {
    std::ofstream out(path);
    out << "SCALE " << scale_M << "\n";
    out << "PARTS " << parts.size() << "\n";
    for (const auto& p : parts) {
        out << p.tag << " " << p.n << " " << p.weight;
        for (const auto& sb : p.subs) {
            out << " " << sb.sp.lo << " " << sb.sp.hi
                << " " << sb.hat.lo << " " << sb.hat.hi
                << " " << sb.fans.size();
            for (const auto& f : sb.fans) out << " " << f.lo << " " << f.hi;
        }
        out << "\n";
    }
}

static void count_literals(const std::vector<Part>& parts, int& tot, int& sp_c, int& hat_c, int& fan_c,
                           int& thr_lo_c, int& thr_hi_c, int& sing_c, int& mid_c) {
    tot = sp_c = hat_c = fan_c = thr_lo_c = thr_hi_c = sing_c = mid_c = 0;
    auto cls_range = [&](const Range& r) {
        if (r.is_full()) return;
        tot++;
        if (r.hi == 9) thr_lo_c++;
        else if (r.lo == 5) thr_hi_c++;
        else if (r.lo == r.hi) sing_c++;
        else mid_c++;
    };
    for (const auto& p : parts) {
        for (const auto& sb : p.subs) {
            if (!sb.sp.is_full()) { int b = tot; cls_range(sb.sp); sp_c += (tot - b); }
            if (!sb.hat.is_full()) { int b = tot; cls_range(sb.hat); hat_c += (tot - b); }
            for (const auto& f : sb.fans) {
                if (!f.is_full()) { int b = tot; cls_range(f); fan_c += (tot - b); }
            }
        }
    }
}

int main(int argc, char** argv) {
    std::string pool_path, rules_path, active_path, out_path;
    int n_threads = 6;
    int batch_size = 16;
    double max_secs = 0.0;
    bool verify_start = false;
    bool skip_final_verify = false;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--pool" && i + 1 < argc) pool_path = argv[++i];
        else if (a == "--rules" && i + 1 < argc) rules_path = argv[++i];
        else if (a == "--active" && i + 1 < argc) active_path = argv[++i];
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (a == "--threads" && i + 1 < argc) n_threads = std::max(1, std::stoi(argv[++i]));
        else if (a == "--batch" && i + 1 < argc) batch_size = std::max(1, std::stoi(argv[++i]));
        else if (a == "--max-secs" && i + 1 < argc) max_secs = std::stod(argv[++i]);
        else if (a == "--verify-start") verify_start = true;
        else if (a == "--skip-final-verify") skip_final_verify = true;
    }

    auto t0 = std::chrono::steady_clock::now();
    std::ifstream fpool(pool_path);
    assert(fpool && "Cannot open pool");
    std::string hdr;
    int scale_M = 0, nparts = 0;
    fpool >> hdr >> scale_M >> hdr >> nparts;
    for (int i = 0; i < nparts; ++i) {
        std::string tag; int n, w;
        fpool >> tag >> n >> w;
        for (int j = 0; j < n; ++j) {
            int a, b, c, d, nf;
            fpool >> a >> b >> c >> d >> nf;
            for (int f = 0; f < nf; ++f) { int x, y; fpool >> x >> y; }
        }
    }
    int ncfgs = 0;
    fpool >> hdr >> ncfgs;
    assert(hdr == "CONFIGS");
    std::vector<Config> all_cfgs(ncfgs);
    for (int i = 0; i < ncfgs; ++i) {
        Config& c = all_cfgs[i];
        fpool >> c.id >> c.name >> c.source >> c.kind >> c.tier >> c.rim_pinned >> c.ring >> c.m;
        c.deg.resize(c.m); c.rot.resize(c.m); c.int_adj.resize(c.m); c.ring_set.resize(c.m);
        for (int u = 0; u < c.m; ++u) {
            int g = 0; fpool >> g; c.deg[u] = g; c.dm[g]++; c.rot[u].resize(g);
            for (int k = 0; k < g; ++k) {
                fpool >> c.rot[u][k].kind >> c.rot[u][k].val;
                if (c.rot[u][k].kind == 0) c.int_adj[u].push_back(c.rot[u][k].val);
                else c.ring_set[u].insert(c.rot[u][k].val);
            }
            std::sort(c.int_adj[u].begin(), c.int_adj[u].end());
        }
        verify_config_self_rotok(c);
        compute_search_order(c);
        c.priority = config_priority(c);
    }

    std::vector<Part> cur_parts;
    {
        std::ifstream fr(rules_path);
        assert(fr && "Cannot open rules");
        fr >> hdr >> scale_M >> hdr >> nparts;
        cur_parts.resize(nparts);
        for (int i = 0; i < nparts; ++i) {
            fr >> cur_parts[i].tag >> cur_parts[i].n >> cur_parts[i].weight;
            cur_parts[i].subs.resize(cur_parts[i].n);
            for (int j = 0; j < cur_parts[i].n; ++j) {
                int nf = 0;
                fr >> cur_parts[i].subs[j].sp.lo >> cur_parts[i].subs[j].sp.hi
                   >> cur_parts[i].subs[j].hat.lo >> cur_parts[i].subs[j].hat.hi >> nf;
                cur_parts[i].subs[j].fans.resize(nf);
                for (int f = 0; f < nf; ++f) fr >> cur_parts[i].subs[j].fans[f].lo >> cur_parts[i].subs[j].fans[f].hi;
            }
            clean_part(cur_parts[i]);
        }
    }

    std::vector<Config> active_cfgs;
    {
        std::ifstream fa(active_path);
        assert(fa);
        std::set<int> act; int cid;
        while (fa >> cid) act.insert(cid);
        for (int i = 0; i < ncfgs; ++i) if (act.count(i)) active_cfgs.push_back(all_cfgs[i]);
    }

    EmbCache cache;
    Verifier ver(scale_M, n_threads, active_cfgs, cache);
    KarpResult cur_kr = solve_karp_potential(scale_M, cur_parts);
    assert(cur_kr.tail_d0 <= 30 && cur_kr.P_num < (long long)scale_M * cur_kr.Q_den);
    ver.init_karp_windows(cur_kr);
    std::cout << "[START] parts=" << cur_parts.size() << " lam=" << cur_kr.P_num << "/" << cur_kr.Q_den
              << " tail_d0=" << cur_kr.tail_d0 << " karp_deg_buckets=" << ver.cur_karp_windows.size() << std::endl;

    if (verify_start) {
        KarpResult tmp_kr;
        assert(ver.verify(cur_parts, cur_parts, cur_kr, 0xFFFFU, {}, tmp_kr, true));
    }

    // Fast NC check (widen 1 fan of first h=5 w=-6 part -> must fail via delta check!)
    {
        std::vector<Part> nc = cur_parts;
        int nc_idx = -1;
        for (int i = 0; i < (int)nc.size(); ++i) {
            if (nc[i].n == 5 && nc[i].weight == -6) {
                for (auto& sb : nc[i].subs) {
                    if (!sb.fans.empty()) { sb.fans.clear(); nc_idx = i; break; }
                }
                if (nc_idx != -1) break;
            }
        }
        assert(nc_idx != -1);
        KarpResult nc_kr;
        auto tnc0 = std::chrono::steady_clock::now();
        bool ok_nc = ver.verify(cur_parts, nc, cur_kr, (1U << 5), {nc_idx}, nc_kr, false);
        double nc_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - tnc0).count();
        std::cout << "[NC SELFTEST] ok=" << ok_nc << " (expected 0) time=" << std::fixed << std::setprecision(4) << nc_s << "s" << std::endl;
        assert(!ok_nc);
    }

    auto classes = build_mirror_classes(cur_parts);
    int init_tot, sp_c, hat_c, fan_c, tl, th, sg, md;
    count_literals(cur_parts, init_tot, sp_c, hat_c, fan_c, tl, th, sg, md);
    std::cout << "[INIT] parts=" << cur_parts.size() << " mirror_classes=" << classes.size()
              << " lits=" << init_tot << " (sp=" << sp_c << ", hat=" << hat_c << ", fan=" << fan_c << ")" << std::endl;

    auto run_target_sweep = [&](Range target_iv, const std::string& label, bool strict_superset_only, double budget_secs) {
        auto orbits = extract_orbits(cur_parts, classes);
        std::vector<int> cand_ids;
        for (int i = 0; i < (int)orbits.size(); ++i) {
            const auto& o = orbits[i];
            if (o.iv.lo == target_iv.lo && o.iv.hi == target_iv.hi) continue;
            if (strict_superset_only) {
                if (!(target_iv.lo <= o.iv.lo && o.iv.hi <= target_iv.hi)) continue;
            }
            cand_ids.push_back(i);
        }
        std::sort(cand_ids.begin(), cand_ids.end(), [&](int a, int b) {
            const auto& oa = orbits[a];
            const auto& ob = orbits[b];
            auto key = [&](int idx, const Orbit& o) {
                int neg = (o.w < 0) ? 1 : 0;
                uint32_t h = (uint32_t)idx * 2654435761u;
                return std::tuple<int, uint32_t>{neg, h};
            };
            return key(a, oa) < key(b, ob);
        });

        int accepted_orbits = 0;
        int rejected_orbits = 0;
        size_t tested_orbits = 0;
        auto ts0 = std::chrono::steady_clock::now();

        auto process_batch = [&](auto& self, const std::vector<int>& batch) -> void {
            if (batch.empty()) return;
            std::vector<Part> cand = cur_parts;
            std::vector<int> dirty_idxs;
            uint32_t h_mask = apply_orbits(cand, orbits, batch, target_iv, dirty_idxs);
            KarpResult cand_kr;
            if (ver.verify(cur_parts, cand, cur_kr, h_mask, dirty_idxs, cand_kr, false)) {
                cur_parts = std::move(cand);
                cur_kr = cand_kr;
                accepted_orbits += (int)batch.size();
                return;
            }
            if (batch.size() == 1) {
                rejected_orbits++;
                return;
            }
            size_t mid = batch.size() / 2;
            std::vector<int> left(batch.begin(), batch.begin() + mid);
            std::vector<int> right(batch.begin() + mid, batch.end());
            self(self, left);
            self(self, right);
        };

        for (size_t off = 0; off < cand_ids.size(); off += batch_size) {
            double el_before = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts0).count();
            if (budget_secs > 0.0 && off > 0 && el_before >= budget_secs) break;
            size_t end = std::min(cand_ids.size(), off + batch_size);
            std::vector<int> b(cand_ids.begin() + off, cand_ids.begin() + end);
            process_batch(process_batch, b);
            tested_orbits = end;
            int cur_tot, sc, hc, fc, tl2, th2, sg2, md2;
            count_literals(cur_parts, cur_tot, sc, hc, fc, tl2, th2, sg2, md2);
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts0).count();
            if (((off / batch_size) % 4 == 0) || end == cand_ids.size() || (budget_secs > 0.0 && el >= budget_secs)) {
                std::cout << "  [" << label << "] tested=" << tested_orbits << "/" << cand_ids.size()
                          << " acc=" << accepted_orbits << " rej=" << rejected_orbits
                          << " lits=" << cur_tot << " lam=" << cur_kr.P_num << "/" << cur_kr.Q_den
                          << " (" << std::fixed << std::setprecision(1) << el << "s)" << std::endl;
                if (budget_secs > 0.0 && el >= budget_secs) break;
            }
        }
        return accepted_orbits;
    };

    double full_budget = (max_secs > 0.0) ? (0.60 * max_secs) : 0.0;
    double thr_budget = (max_secs > 0.0) ? (0.40 * max_secs / 6.0) : 0.0;

    // Phase 1: Full [5, 9] wildcard relaxation
    for (int rnd = 1; rnd <= 2; ++rnd) {
        double b = (full_budget > 0.0) ? std::max(5.0, full_budget - std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count()) : 0.0;
        if (full_budget > 0.0 && std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= full_budget) break;
        int acc = run_target_sweep({5, 9}, "FULL_5_9_r" + std::to_string(rnd), true, b);
        if (acc == 0) break;
    }

    // Phase 2: Threshold widenings [6,9], [5,8], [7,9], [5,7], [8,9], [5,6] (strict supersets, widest first)
    const std::vector<std::pair<Range, std::string>> thrs = {
        {{6, 9}, "THR_ge6_[6,9]"},
        {{5, 8}, "THR_le8_[5,8]"},
        {{7, 9}, "THR_ge7_[7,9]"},
        {{5, 7}, "THR_le7_[5,7]"},
        {{8, 9}, "THR_ge8_[8,9]"},
        {{5, 6}, "THR_le6_[5,6]"},
    };
    for (const auto& [rng, lbl] : thrs) {
        run_target_sweep(rng, lbl, true, thr_budget);
    }

    // Save immediately after sweeps, then run full force_all verification unless --skip-final-verify
    if (!out_path.empty()) {
        save_rules_txt(out_path, scale_M, cur_parts);
        std::cout << "Saved raw widened rules to: " << out_path << std::endl;
    }

    KarpResult final_kr = cur_kr;
    bool ok_final = true;
    if (!skip_final_verify) {
        ok_final = ver.verify(cur_parts, cur_parts, cur_kr, 0xFFFFU, {}, final_kr, true);
    }
    int fin_tot, sc, hc, fc, tl2, th2, sg2, md2;
    count_literals(cur_parts, fin_tot, sc, hc, fc, tl2, th2, sg2, md2);
    double tot_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    std::cout << "\n[FINAL] ok=" << ok_final << " parts=" << cur_parts.size()
              << " lam=" << final_kr.P_num << "/" << final_kr.Q_den << " tail_d0=" << final_kr.tail_d0 << "\n"
              << "[LITS] total=" << init_tot << " -> " << fin_tot
              << " (removed=" << (init_tot - fin_tot) << ", "
              << std::fixed << std::setprecision(1) << (100.0 * (init_tot - fin_tot) / init_tot) << "%)\n"
              << "       sp=" << sc << " hat=" << hc << " fan=" << fc << "\n"
              << "       thresholds: [k,9]=" << tl2 << ", [5,k]=" << th2
              << ", singletons=" << sg2 << ", other=" << md2 << "\n"
              << "[STATS] total_secs=" << std::fixed << std::setprecision(2) << tot_s
              << " checks=" << ver.checks_total << " karp_rej=" << ver.karp_rejects
              << " hot_rej=" << ver.hot_rejects << " dfs_rej=" << ver.dfs_rejects
              << " full_pass=" << ver.full_passes
              << " dirty_skipped=" << ver.dirty_skipped.load()
              << " words_checked=" << ver.words_checked.load()
              << " cache_hits=" << cache.hits.load() << " cache_misses=" << cache.misses.load() << std::endl;

    return ok_final ? 0 : 1;
}
"""

with open(DST, "w") as f:
    f.write(core + "\n" + driver)
print("Wrote", DST)
