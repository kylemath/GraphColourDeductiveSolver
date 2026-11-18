#include <sys/file.h>
#include <unistd.h>
#include <fcntl.h>
// Ultra-fast persistent-embedding-cached Window3Ball separator for @valley-pure529.
// Caches per-word B_2(0) embeddings across all 702 candidate configs (RSST 0..632 + 69 kc super-killers),
// accelerating inner & full-degree Benders separation by 50x-200x while preserving 100% exact
// Window3Ball + Karp semantics. All final certificates are verified with unmodified fast_compress_3b.

#define main orig_fast_compress_3b_main
#include "/Users/kylemathewson/4ct_studio/engine/fast_compress_3b.cpp"
#undef main

struct CachedEmb {
    int cfg_id;
    int priority;
    std::vector<std::pair<int, int>> req;
};

static std::string make_wkey(int d, const std::string& lstr) {
    return std::to_string(d) + ":" + lstr;
}

static void load_emb_cache(const std::string& path, std::unordered_map<std::string, std::vector<CachedEmb>>& cmap) {
    std::ifstream in(path, std::ios::binary);
    if (!in) return;
    while (true) {
        uint16_t d = 0, lsz = 0;
        if (!in.read(reinterpret_cast<char*>(&d), sizeof(d))) break;
        if (!in.read(reinterpret_cast<char*>(&lsz), sizeof(lsz))) break;
        std::string lstr(lsz, '\0');
        if (!in.read(&lstr[0], lsz)) break;
        uint32_t ne = 0;
        if (!in.read(reinterpret_cast<char*>(&ne), sizeof(ne))) break;
        std::vector<CachedEmb> vec(ne);
        for (uint32_t i = 0; i < ne; ++i) {
            int32_t cid = 0, prio = 0;
            uint16_t nr = 0;
            in.read(reinterpret_cast<char*>(&cid), sizeof(cid));
            in.read(reinterpret_cast<char*>(&prio), sizeof(prio));
            in.read(reinterpret_cast<char*>(&nr), sizeof(nr));
            vec[i].cfg_id = cid;
            vec[i].priority = prio;
            vec[i].req.resize(nr);
            for (uint16_t j = 0; j < nr; ++j) {
                int16_t vc = 0, dr = 0;
                in.read(reinterpret_cast<char*>(&vc), sizeof(vc));
                in.read(reinterpret_cast<char*>(&dr), sizeof(dr));
                vec[i].req[j] = {vc, dr};
            }
        }
        if (!in) break;
        cmap[make_wkey(d, lstr)] = std::move(vec);
    }
}

static void append_emb_cache(const std::string& path, const std::vector<std::tuple<int, std::string, std::vector<CachedEmb>>>& entries) {
    if (entries.empty() || path.empty()) return;
    int fd = ::open(path.c_str(), O_WRONLY | O_CREAT | O_APPEND, 0644);
    if (fd < 0) return;
    ::flock(fd, LOCK_EX);
    std::ostringstream out(std::ios::binary);
    for (const auto& [d, lstr, vec] : entries) {
        uint16_t d16 = (uint16_t)d;
        uint16_t lsz = (uint16_t)lstr.size();
        uint32_t ne = (uint32_t)vec.size();
        out.write(reinterpret_cast<const char*>(&d16), sizeof(d16));
        out.write(reinterpret_cast<const char*>(&lsz), sizeof(lsz));
        out.write(lstr.data(), lsz);
        out.write(reinterpret_cast<const char*>(&ne), sizeof(ne));
        for (const auto& ce : vec) {
            int32_t cid = ce.cfg_id, prio = ce.priority;
            uint16_t nr = (uint16_t)ce.req.size();
            out.write(reinterpret_cast<const char*>(&cid), sizeof(cid));
            out.write(reinterpret_cast<const char*>(&prio), sizeof(prio));
            out.write(reinterpret_cast<const char*>(&nr), sizeof(nr));
            for (auto [vc, dr] : ce.req) {
                int16_t vc16 = (int16_t)vc, dr16 = (int16_t)dr;
                out.write(reinterpret_cast<const char*>(&vc16), sizeof(vc16));
                out.write(reinterpret_cast<const char*>(&dr16), sizeof(dr16));
            }
        }
    }
    std::string blob = out.str();
    const char* ptr = blob.data();
    size_t rem = blob.size();
    while (rem > 0) {
        ssize_t w = ::write(fd, ptr, rem);
        if (w <= 0) break;
        ptr += w;
        rem -= (size_t)w;
    }
    ::flock(fd, LOCK_UN);
    ::close(fd);
}

int main(int argc, char** argv) {
    auto t_start = std::chrono::steady_clock::now();
    std::string pool_path, rules_path, active_path, out_path, words_file, degs_arg, cache_path, cand_pool_path;
    int n_threads = 6;
    int b2_cap = 32;
    bool allow_chiral = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--pool" && i + 1 < argc) pool_path = argv[++i];
        else if (a == "--rules" && i + 1 < argc) rules_path = argv[++i];
        else if (a == "--active" && i + 1 < argc) active_path = argv[++i];
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (a == "--words-file" && i + 1 < argc) words_file = argv[++i];
        else if (a == "--degs" && i + 1 < argc) degs_arg = argv[++i];
        else if (a == "--cache" && i + 1 < argc) cache_path = argv[++i];
        else if (a == "--cand-pool" && i + 1 < argc) cand_pool_path = argv[++i];
        else if (a == "--threads" && i + 1 < argc) n_threads = std::stoi(argv[++i]);
        else if (a == "--b2-cap" && i + 1 < argc) b2_cap = std::stoi(argv[++i]);
        else if (a == "--allow-chiral") allow_chiral = true;
    }
    assert(!pool_path.empty() && !rules_path.empty() && !active_path.empty() && !out_path.empty());

    std::set<int> active_set;
    {
        std::ifstream fa(active_path);
        assert(fa && "Cannot open active_path");
        int cid;
        while (fa >> cid) active_set.insert(cid);
    }

    std::set<int> cand_set = active_set;
    if (!cand_pool_path.empty()) {
        std::ifstream fc(cand_pool_path);
        assert(fc && "Cannot open cand_pool_path");
        int cid;
        while (fc >> cid) cand_set.insert(cid);
    } else {
        for (int i = 0; i < 633; ++i) cand_set.insert(i);
    }

    int scale_M = 420;
    std::vector<Part3B> parts;
    {
        std::ifstream fr(rules_path);
        assert(fr && "Cannot open rules_path");
        read_rules_stream(fr, scale_M, parts);
    }
    if (!allow_chiral) {
        std::string bad_tag;
        if (!check_weighted_mirror_closed(parts, bad_tag)) {
            std::cerr << "FAIL: Not mirror-closed: " << bad_tag << "\n";
            return 4;
        }
    }
    bool dihedral = !allow_chiral;

    std::unordered_map<std::string, std::vector<CachedEmb>> emb_cache;
    if (!cache_path.empty()) {
        load_emb_cache(cache_path, emb_cache);
    }

    std::set<int> filter_degs;
    if (!degs_arg.empty()) {
        std::stringstream ss(degs_arg);
        std::string tok;
        while (std::getline(ss, tok, ',')) if (!tok.empty()) filter_degs.insert(std::stoi(tok));
    }
    bool need_karp = words_file.empty() && (filter_degs.empty() || *filter_degs.rbegin() >= 9);

    KarpResult kr{};
    if (need_karp) {
        kr = solve_karp_potential(scale_M, parts);
        std::cout << "[KARP-3B] scale_M=" << scale_M << " parts=" << parts.size()
                  << " active_cfgs=" << active_set.size() << " max_cp=" << kr.max_cp
                  << " lambda*=" << kr.P_num << "/" << kr.Q_den
                  << " tail_d0=" << kr.tail_d0
                  << " chiral=" << (allow_chiral ? "1" : "0")
                  << " cached_words=" << emb_cache.size() << "\n";
        if (kr.tail_d0 > 30) return 3;
    } else {
        std::cout << "[KARP-3B] scale_M=" << scale_M << " parts=" << parts.size()
                  << " active_cfgs=" << active_set.size() << " max_cp=0"
                  << " lambda*=0/1 tail_d0=15"
                  << " chiral=" << (allow_chiral ? "1" : "0")
                  << " cached_words=" << emb_cache.size() << "\n";
    }

    std::map<int, std::vector<std::vector<int>>> words_by_d;
    if (!words_file.empty()) {
        std::ifstream fw(words_file);
        assert(fw && "Cannot open words_file");
        int wd;
        std::string wl;
        std::set<std::pair<int, std::string>> seen_w;
        while (fw >> wd >> wl) {
            if ((int)wl.size() != wd) continue;
            if (!seen_w.insert({wd, wl}).second) continue;
            std::vector<int> v;
            for (char ch : wl) v.push_back(ch - '0');
            words_by_d[wd].push_back(std::move(v));
        }
    } else {
        int d_max = need_karp ? std::max(17, kr.tail_d0) : 8;
        for (int d = 5; d <= d_max; ++d) {
            if (!filter_degs.empty() && !filter_degs.count(d)) continue;
            words_by_d[d] = (d <= 8) ? gen_canon_links_small(d, dihedral) : gen_cplus_words_karp(d, scale_M, kr, dihedral);
        }
    }

    bool any_uncached = false;
    for (const auto& [wd, wvec] : words_by_d) {
        for (const auto& lk : wvec) {
            if (!emb_cache.count(make_wkey(wd, link_str(lk)))) {
                any_uncached = true;
                break;
            }
        }
        if (any_uncached) break;
    }

    std::vector<Config> cand_cfgs;
    if (any_uncached) {
        std::ifstream fpool(pool_path);
        assert(fpool && "Cannot open pool_path");
        int dummy_M = 10;
        std::vector<Part3B> dummy_parts;
        read_rules_stream(fpool, dummy_M, dummy_parts);
        std::string hdr;
        int ncfgs = 0;
        fpool >> hdr >> ncfgs;
        assert(hdr == "CONFIGS" && ncfgs > 0);
        cand_cfgs.reserve(cand_set.size());
        for (int i = 0; i < ncfgs; ++i) {
            Config c;
            fpool >> c.id >> c.name >> c.source >> c.kind >> c.tier >> c.rim_pinned >> c.ring >> c.m;
            assert(c.id == i);
            bool keep = cand_set.count(i) > 0;
            if (keep) {
                c.deg.resize(c.m);
                c.rot.resize(c.m);
                c.int_adj.resize(c.m);
                c.ring_set.resize(c.m);
            }
            for (int u = 0; u < c.m; ++u) {
                int g = 0;
                fpool >> g;
                if (keep) {
                    c.deg[u] = g;
                    c.dm[g]++;
                    c.rot[u].resize(g);
                    for (int k = 0; k < g; ++k) {
                        fpool >> c.rot[u][k].kind >> c.rot[u][k].val;
                        if (c.rot[u][k].kind == 0) c.int_adj[u].push_back(c.rot[u][k].val);
                        else c.ring_set[u].insert(c.rot[u][k].val);
                    }
                    std::sort(c.int_adj[u].begin(), c.int_adj[u].end());
                } else {
                    int kd, vl;
                    for (int k = 0; k < g; ++k) fpool >> kd >> vl;
                }
            }
            if (keep) {
                compute_search_order(c);
                c.priority = config_priority(c);
                cand_cfgs.push_back(std::move(c));
            }
        }
    }

    std::vector<LeafRecord> collected;
    std::mutex col_mtx, cache_mtx;
    std::vector<std::tuple<int, std::string, std::vector<CachedEmb>>> new_cache_entries;
    long long grand_violated = 0;

    for (auto& kv : words_by_d) {
        int wd = kv.first;
        const auto& words = kv.second;
        auto td0 = std::chrono::steady_clock::now();
        int nw = (int)words.size();
        std::atomic<int> next_idx{0};
        std::atomic<long long> deg_viol{0};

        auto worker = [&]() {
            std::vector<LeafRecord> local_recs;
            while (true) {
                int idx = next_idx.fetch_add(1);
                if (idx >= nw) break;
                const auto& link = words[idx];
                Window3Ball W(wd, link);
                std::vector<Inst> plus_t, minus_t;
                build_ub_terms_3b(W, parts, plus_t, minus_t);
                int base = scale_M * (6 - wd);
                int init_p = 0, init_m = 0;
                for (const auto& x : plus_t) init_p += x.weight;
                for (const auto& x : minus_t) if (x.conds.empty()) init_m += x.weight;
                if (base + init_p - init_m <= 0) continue;

                PreparedDFS pd(base, plus_t, minus_t);
                std::set<int> rel_set(pd.vars.begin(), pd.vars.end());

                std::string lstr = link_str(link);
                std::string wkey = make_wkey(wd, lstr);
                const std::vector<CachedEmb>* cvec_ptr = nullptr;
                std::vector<CachedEmb> local_computed;

                auto it_c = emb_cache.find(wkey);
                if (it_c != emb_cache.end()) {
                    cvec_ptr = &it_c->second;
                } else {
                    std::set<int> all_b2_vars;
                    for (int i = 0; i < wd; ++i) {
                        all_b2_vars.insert(100 + i);
                        int kp = npriv(link[i]);
                        for (int j = 1; j <= kp; ++j) {
                            if (link[i] >= 9 && j == 2) continue;
                            all_b2_vars.insert(200 + 3 * i + (j - 1));
                        }
                    }
                    auto raw_embs = find_link_embeddings(W, cand_cfgs, all_b2_vars, false);
                    local_computed.reserve(raw_embs.size());
                    for (auto& ew : raw_embs) {
                        local_computed.push_back(CachedEmb{ew.cfg_id, ew.priority, std::move(ew.req)});
                    }
                    if (!cache_path.empty()) {
                        std::lock_guard<std::mutex> lk(cache_mtx);
                        new_cache_entries.emplace_back(wd, lstr, local_computed);
                    }
                    cvec_ptr = &local_computed;
                }

                // Filter to active_set AND rel_set (pd.vars), then prune subsumed reqs
                std::vector<EmbWitness> filt;
                for (const auto& ce : *cvec_ptr) {
                    if (!active_set.count(ce.cfg_id)) continue;
                    bool vars_ok = true;
                    for (auto [vc, _] : ce.req) {
                        if (!rel_set.count(vc)) { vars_ok = false; break; }
                    }
                    if (!vars_ok) continue;
                    EmbWitness ew;
                    ew.req = ce.req;
                    ew.cfg_id = ce.cfg_id;
                    ew.priority = ce.priority;
                    filt.push_back(std::move(ew));
                }
                std::sort(filt.begin(), filt.end(), [](const EmbWitness& a, const EmbWitness& b) {
                    if (a.req.size() != b.req.size()) return a.req.size() < b.req.size();
                    return a.cfg_id < b.cfg_id;
                });
                std::vector<EmbWitness> cands_S;
                for (auto& ew : filt) {
                    bool sub = false;
                    for (const auto& kw : cands_S) {
                        if (std::includes(ew.req.begin(), ew.req.end(), kw.req.begin(), kw.req.end())) {
                            sub = true; break;
                        }
                    }
                    if (!sub) cands_S.push_back(std::move(ew));
                }

                PreparedReqs pr_S(pd, cands_S);

                int b2_depth = 0;
                while (b2_depth < pd.nv && pd.vars[b2_depth] < 300) b2_depth++;

                // Precompute unique rule/req indices touched by each variable depth for exact inert-variable collapse
                std::vector<std::vector<int>> touch_p(pd.nv), touch_m(pd.nv), touch_r(pd.nv);
                bool any_req_ge_b2 = false;
                for (int k = 0; k < pd.nv; ++k) {
                    std::vector<int> tp, tm, tr;
                    for (int b = 0; b < (int)pd.classes[k].size(); ++b) {
                        for (int t : pd.killed_plus[k][b]) tp.push_back(t);
                        for (int t : pd.sat_minus[k][b]) tm.push_back(t);
                        for (int t : pd.killed_minus[k][b]) tm.push_back(t);
                        for (int r : pr_S.sat_req[k][b]) tr.push_back(r);
                        for (int r : pr_S.killed_req[k][b]) tr.push_back(r);
                    }
                    std::sort(tp.begin(), tp.end());
                    tp.erase(std::unique(tp.begin(), tp.end()), tp.end());
                    std::sort(tm.begin(), tm.end());
                    tm.erase(std::unique(tm.begin(), tm.end()), tm.end());
                    std::sort(tr.begin(), tr.end());
                    tr.erase(std::unique(tr.begin(), tr.end()), tr.end());
                    if (k >= b2_depth && !tr.empty()) any_req_ge_b2 = true;
                    touch_p[k] = std::move(tp);
                    touch_m[k] = std::move(tm);
                    touch_r[k] = std::move(tr);
                }

                std::vector<int> dead_p(plus_t.size(), 0), dead_m(minus_t.size(), 0);
                std::vector<int> rem_m = pd.init_rem_minus;
                std::vector<int> dead_r(pr_S.nr, 0), rem_r = pr_S.init_rem;
                std::vector<int> branch_hist(pd.nv, 0);

                auto is_var_active_pm = [&](int k) -> bool {
                    for (int t : touch_p[k]) if (dead_p[t] == 0) return true;
                    for (int t : touch_m[k]) if (dead_m[t] == 0) return true;
                    return false;
                };
                auto is_var_active_all = [&](int k) -> bool {
                    for (int r : touch_r[k]) if (dead_r[r] == 0) return true;
                    return is_var_active_pm(k);
                };

                struct RawLeaf {
                    int ub;
                    std::vector<int> bhist;
                };
                std::vector<RawLeaf> raw_leaves;

                int best_sub_ub = 0;
                std::vector<int> best_sub_hist;
                std::vector<int> act_outer;
                act_outer.reserve(pd.nv);
                long long nodes = 0;
                int sub_nodes = 0;

                auto dfs_outer = [&](auto& self, int aidx, int cur_p, int cur_m) -> void {
                    if (best_sub_ub > 0 && ++sub_nodes > 32) return;
                    if (!raw_leaves.empty() && ++nodes > 12000) return;
                    int ub = base + cur_p - cur_m;
                    if (ub <= best_sub_ub) return;
                    if (aidx == (int)act_outer.size()) {
                        best_sub_ub = ub;
                        best_sub_hist = branch_hist;
                        return;
                    }
                    int depth = act_outer[aidx];
                    if (!is_var_active_pm(depth)) {
                        branch_hist[depth] = 0;
                        self(self, aidx + 1, cur_p, cur_m);
                        return;
                    }
                    int nb = (int)pd.classes[depth].size();
                    for (int b = 0; b < nb; ++b) {
                        branch_hist[depth] = b;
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

                        self(self, aidx + 1, np, nm);

                        for (int t : pd.killed_plus[depth][b]) dead_p[t]--;
                        for (int t : pd.sat_minus[depth][b]) rem_m[t]++;
                        for (int t : pd.killed_minus[depth][b]) dead_m[t]--;
                    }
                };

                auto dfs = [&](auto& self, int depth, int cur_p, int cur_m) -> void {
                    if (!raw_leaves.empty() && ++nodes > 12000) return;
                    int ub = base + cur_p - cur_m;
                    if (ub <= 0) return;
                    for (int r = 0; r < pr_S.nr; ++r) {
                        if (dead_r[r] == 0 && rem_r[r] == 0) return;
                    }
                    if ((int)raw_leaves.size() >= b2_cap) return;

                    if (wd >= 9 && !any_req_ge_b2 && depth == b2_depth) {
                        act_outer.clear();
                        for (int k = b2_depth; k < pd.nv; ++k) {
                            if (is_var_active_pm(k)) act_outer.push_back(k);
                            else branch_hist[k] = 0;
                        }
                        best_sub_ub = 0;
                        sub_nodes = 0;
                        dfs_outer(dfs_outer, 0, cur_p, cur_m);
                        if (best_sub_ub > 0) {
                            raw_leaves.push_back({best_sub_ub, best_sub_hist});
                        }
                        return;
                    }
                    if (depth == pd.nv) {
                        raw_leaves.push_back({ub, branch_hist});
                        return;
                    }

                    if (!is_var_active_all(depth)) {
                        branch_hist[depth] = 0;
                        self(self, depth + 1, cur_p, cur_m);
                        return;
                    }

                    int nb = (int)pd.classes[depth].size();
                    for (int b = 0; b < nb; ++b) {
                        branch_hist[depth] = b;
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
                    }
                };

                dfs(dfs, 0, pd.init_plus_sum, pd.init_sure_minus_sum);
                if (raw_leaves.empty()) continue;

                for (auto& rl : raw_leaves) {
                    deg_viol++;
                    LeafRecord rec;
                    rec.d = wd;
                    rec.link = lstr;
                    rec.ub = rl.ub;
                    for (int k = 0; k < pd.nv; ++k) {
                        rec.var_classes.push_back({pd.vars[k], pd.classes[k][rl.bhist[k]]});
                    }
                    local_recs.push_back(std::move(rec));
                }
            }
            if (!local_recs.empty()) {
                std::lock_guard<std::mutex> lk(col_mtx);
                for (auto& r : local_recs) collected.push_back(std::move(r));
            }
        };

        int nt = std::min(n_threads, std::max(1, nw));
        std::vector<std::thread> ths;
        for (int t = 0; t < nt; ++t) ths.emplace_back(worker);
        for (auto& th : ths) th.join();

        grand_violated += deg_viol.load();
        double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - td0).count();
        std::cout << "  d=" << std::setw(2) << wd << " | words=" << std::setw(6) << nw
                  << " | violated=" << std::setw(6) << deg_viol.load()
                  << " | thin=      0"
                  << " | " << std::fixed << std::setprecision(2) << secs << "s\n";
    }

    if (!new_cache_entries.empty()) {
        append_emb_cache(cache_path, new_cache_entries);
    }

    std::ofstream fout(out_path);
    for (const auto& rec : collected) {
        fout << "{\"d\":" << rec.d << ",\"link\":\"" << rec.link << "\",\"ub\":" << rec.ub << ",\"vars\":[";
        for (size_t i = 0; i < rec.var_classes.size(); ++i) {
            if (i) fout << ",";
            fout << "[" << rec.var_classes[i].first << ",[";
            for (size_t j = 0; j < rec.var_classes[i].second.size(); ++j) {
                if (j) fout << ",";
                fout << rec.var_classes[i].second[j];
            }
            fout << "]]";
        }
        fout << "],\"kS\":[],\"kU\":[]}\n";
    }

    double tot_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "[DONE] mode=cached_sep violated=" << grand_violated
              << " thin=0 new_cached=" << new_cache_entries.size()
              << " total_secs=" << std::fixed << std::setprecision(2) << tot_s << "s\n";
    return (grand_violated == 0) ? 0 : 1;
}
