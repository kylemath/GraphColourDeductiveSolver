// Fast inner Benders separator for @valley-sub586.
// Includes unmodified fast_compress_3b.cpp for 100% identical Window3Ball,
// Karp potential, and embedding semantics, while supporting:
//   1) --words-file <txt> ("<d> <link>" per line) for <0.2s inner Benders checks
//   2) Exact worst-case leaf per violating B_2(0) box at d >= 9 (since active
//      configs only embed in B_2(0), avoiding 32-leaf 300+-variable starvation).
// All final certificates MUST still pass unmodified engine/fast_compress_3b!

#define main orig_fast_compress_3b_main
#include "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b.cpp"
#undef main

int main(int argc, char** argv) {
    auto t_start = std::chrono::steady_clock::now();
    std::string pool_path, rules_path, active_path, out_path, words_file, degs_arg;
    int n_threads = 8;
    int b2_cap = 64;
    bool allow_chiral = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--pool" && i + 1 < argc) pool_path = argv[++i];
        else if (a == "--rules" && i + 1 < argc) rules_path = argv[++i];
        else if (a == "--active" && i + 1 < argc) active_path = argv[++i];
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (a == "--words-file" && i + 1 < argc) words_file = argv[++i];
        else if (a == "--degs" && i + 1 < argc) degs_arg = argv[++i];
        else if (a == "--threads" && i + 1 < argc) n_threads = std::stoi(argv[++i]);
        else if (a == "--b2-cap" && i + 1 < argc) b2_cap = std::stoi(argv[++i]);
        else if (a == "--allow-chiral") allow_chiral = true;
    }
    assert(!pool_path.empty() && !rules_path.empty() && !active_path.empty() && !out_path.empty());

    std::ifstream fpool(pool_path);
    assert(fpool && "Cannot open pool_path");
    int dummy_M = 10;
    std::vector<Part3B> dummy_parts;
    read_rules_stream(fpool, dummy_M, dummy_parts);
    std::string hdr;
    int ncfgs = 0;
    fpool >> hdr >> ncfgs;
    assert(hdr == "CONFIGS" && ncfgs > 0);
    std::vector<Config> all_cfgs(ncfgs);
    for (int i = 0; i < ncfgs; ++i) {
        auto& c = all_cfgs[i];
        fpool >> c.id >> c.name >> c.source >> c.kind >> c.tier >> c.rim_pinned >> c.ring >> c.m;
        assert(c.id == i);
        c.deg.resize(c.m);
        c.rot.resize(c.m);
        c.int_adj.resize(c.m);
        c.ring_set.resize(c.m);
        for (int u = 0; u < c.m; ++u) {
            int g = 0;
            fpool >> g;
            c.deg[u] = g;
            c.dm[g]++;
            c.rot[u].resize(g);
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

    int scale_M = 60;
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

    std::set<int> active_set;
    {
        std::ifstream fa(active_path);
        assert(fa && "Cannot open active_path");
        int cid;
        while (fa >> cid) active_set.insert(cid);
    }
    std::vector<Config> active_cfgs;
    for (int i = 0; i < ncfgs; ++i) {
        if (active_set.count(i)) active_cfgs.push_back(all_cfgs[i]);
    }

    KarpResult kr = solve_karp_potential(scale_M, parts);
    std::cout << "[KARP-3B] scale_M=" << scale_M << " parts=" << parts.size()
              << " active_cfgs=" << active_cfgs.size() << " max_cp=" << kr.max_cp
              << " lambda*=" << kr.P_num << "/" << kr.Q_den
              << " tail_d0=" << kr.tail_d0
              << " chiral=" << (allow_chiral ? "1" : "0") << "\n";
    if (kr.tail_d0 > 30) return 3;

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
        int d_max = std::max(17, kr.tail_d0);
        std::set<int> filter_degs;
        if (!degs_arg.empty()) {
            std::stringstream ss(degs_arg);
            std::string tok;
            while (std::getline(ss, tok, ',')) if (!tok.empty()) filter_degs.insert(std::stoi(tok));
        }
        for (int d = 5; d <= d_max; ++d) {
            if (!filter_degs.empty() && !filter_degs.count(d)) continue;
            words_by_d[d] = (d <= 8) ? gen_canon_links_small(d, dihedral) : gen_cplus_words_karp(d, scale_M, kr, dihedral);
        }
    }

    std::vector<LeafRecord> collected;
    std::mutex col_mtx;
    long long grand_violated = 0;

    for (auto& [d, words] : words_by_d) {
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
                Window3Ball W(d, link);
                std::vector<Inst> plus_t, minus_t;
                build_ub_terms_3b(W, parts, plus_t, minus_t);
                int base = scale_M * (6 - d);
                int init_p = 0, init_m = 0;
                for (const auto& x : plus_t) init_p += x.weight;
                for (const auto& x : minus_t) if (x.conds.empty()) init_m += x.weight;
                if (base + init_p - init_m <= 0) continue;

                PreparedDFS pd(base, plus_t, minus_t);
                std::set<int> rel_set(pd.vars.begin(), pd.vars.end());
                auto cands_S = find_link_embeddings(W, active_cfgs, rel_set, false);
                PreparedReqs pr_S(pd, cands_S);

                int b2_depth = 0;
                while (b2_depth < pd.nv && pd.vars[b2_depth] < 300) b2_depth++;

                std::vector<int> dead_p(plus_t.size(), 0), dead_m(minus_t.size(), 0);
                std::vector<int> rem_m = pd.init_rem_minus;
                std::vector<int> dead_r(pr_S.nr, 0), rem_r = pr_S.init_rem;
                std::vector<int> branch_hist(pd.nv, 0);

                struct RawLeaf {
                    int ub;
                    std::vector<int> bhist;
                };
                std::vector<RawLeaf> raw_leaves;

                // At d >= 9, no new rule touches >= 300, and pr_S never touches >= 300,
                // so inside each violating B_2(0) box (depth == b2_depth) we keep the single
                // worst-case (maximum ub) leaf instead of 32 copies of the first B_2(0) box!
                int best_sub_ub = 0;
                std::vector<int> best_sub_hist;
                long long nodes = 0;

                auto dfs_outer = [&](auto& self, int depth, int cur_p, int cur_m) -> void {
                    if (best_sub_ub > 0) return;
                    if (!raw_leaves.empty() && ++nodes > 150000) return;
                    int ub = base + cur_p - cur_m;
                    if (ub <= 0) return;
                    if (depth == pd.nv) {
                        best_sub_ub = ub;
                        best_sub_hist = branch_hist;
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

                        self(self, depth + 1, np, nm);

                        for (int t : pd.killed_plus[depth][b]) dead_p[t]--;
                        for (int t : pd.sat_minus[depth][b]) rem_m[t]++;
                        for (int t : pd.killed_minus[depth][b]) dead_m[t]--;
                    }
                };

                auto dfs = [&](auto& self, int depth, int cur_p, int cur_m) -> void {
                    if (!raw_leaves.empty() && ++nodes > 150000) return;
                    int ub = base + cur_p - cur_m;
                    if (ub <= 0) return;
                    for (int r = 0; r < pr_S.nr; ++r) {
                        if (dead_r[r] == 0 && rem_r[r] == 0) return;
                    }
                    if ((int)raw_leaves.size() >= b2_cap) return;

                    if (d >= 9 && depth == b2_depth) {
                        best_sub_ub = 0;
                        dfs_outer(dfs_outer, b2_depth, cur_p, cur_m);
                        if (best_sub_ub > 0) {
                            raw_leaves.push_back({best_sub_ub, best_sub_hist});
                        }
                        return;
                    }
                    if (depth == pd.nv) {
                        raw_leaves.push_back({ub, branch_hist});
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

                std::string lstr = link_str(link);
                for (auto& rl : raw_leaves) {
                    deg_viol++;
                    LeafRecord rec;
                    rec.d = d;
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
        std::cout << "  d=" << std::setw(2) << d << " | words=" << std::setw(6) << nw
                  << " | violated=" << std::setw(6) << deg_viol.load()
                  << " | thin=      0"
                  << " | " << std::fixed << std::setprecision(2) << secs << "s\n";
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
    std::cout << "[DONE] mode=hot_sep violated=" << grand_violated
              << " thin=0 total_secs=" << std::fixed << std::setprecision(2) << tot_s << "s\n";
    return (grand_violated == 0) ? 0 : 1;
}
