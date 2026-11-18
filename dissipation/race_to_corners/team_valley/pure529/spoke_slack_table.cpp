// Fast C++ Config-Aware Spoke Slack & Zero-Collateral Anti-Rule Analyzer
// Computes exact config-killed worst-case charge `true_ub(L, lw)` over all B_3(0)
// completions avoiding `active_cfgs`, for every link `lw` of length L in {5,6,7,8}
// containing at least one `9` (`lw[0] == 9`).

#define main orig_fast_compress_3b_main
#include "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b.cpp"
#undef main

int main(int argc, char** argv) {
    auto t0 = std::chrono::steady_clock::now();
    std::string pool_path, rules_path, active_path, out_path;
    int n_threads = 6;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--pool" && i + 1 < argc) pool_path = argv[++i];
        else if (a == "--rules" && i + 1 < argc) rules_path = argv[++i];
        else if (a == "--active" && i + 1 < argc) active_path = argv[++i];
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (a == "--threads" && i + 1 < argc) n_threads = std::stoi(argv[++i]);
    }
    assert(!pool_path.empty() && !rules_path.empty() && !active_path.empty() && !out_path.empty());

    std::ifstream fpool(pool_path);
    int dummy_M = 10;
    std::vector<Part3B> dummy_parts;
    read_rules_stream(fpool, dummy_M, dummy_parts);
    std::string hdr;
    int ncfgs = 0;
    fpool >> hdr >> ncfgs;
    std::vector<Config> all_cfgs(ncfgs);
    for (int i = 0; i < ncfgs; ++i) {
        auto& c = all_cfgs[i];
        fpool >> c.id >> c.name >> c.source >> c.kind >> c.tier >> c.rim_pinned >> c.ring >> c.m;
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

    int scale_M = 420;
    std::vector<Part3B> parts;
    {
        std::ifstream fr(rules_path);
        read_rules_stream(fr, scale_M, parts);
    }

    std::set<int> active_set;
    {
        std::ifstream fa(active_path);
        int cid;
        while (fa >> cid) active_set.insert(cid);
    }
    std::vector<Config> active_cfgs;
    for (int i = 0; i < ncfgs; ++i) {
        if (active_set.count(i)) active_cfgs.push_back(all_cfgs[i]);
    }

    // Enumerate all links of length L in {5, 6, 7, 8} with link[0] == 9
    std::vector<std::vector<int>> all_links;
    for (int L = 5; L <= 8; ++L) {
        std::vector<int> cur(L, 9);
        auto gen = [&](auto& self, int pos) -> void {
            if (pos == L) {
                all_links.push_back(cur);
                return;
            }
            for (int v = 5; v <= 9; ++v) {
                cur[pos] = v;
                self(self, pos + 1);
            }
        };
        gen(gen, 1);
    }

    int N = (int)all_links.size();
    std::vector<int> max_ub_alive(N, -999999);
    std::vector<int> raw_max_ub(N, -999999);
    std::atomic<int> next_idx{0};

    auto worker = [&]() {
        while (true) {
            int idx = next_idx.fetch_add(1);
            if (idx >= N) break;
            const auto& link = all_links[idx];
            int d = (int)link.size();
            Window3Ball W(d, link);
            std::vector<Inst> plus_t, minus_t;
            build_ub_terms_3b(W, parts, plus_t, minus_t);
            int base = scale_M * (6 - d);

            PreparedDFS pd(base, plus_t, minus_t);
            // Notice: to get ALL active config kills in B_2(0), pass ALL B_2(0) vars in rel_set!
            std::set<int> full_b2_vars(pd.vars.begin(), pd.vars.end());
            for (int i = 0; i < d; ++i) {
                full_b2_vars.insert(100 + i);
                int kp = npriv(link[i]);
                for (int j = 1; j <= kp; ++j) {
                    if (link[i] >= 9 && j == 2) continue;
                    full_b2_vars.insert(200 + 3 * i + (j - 1));
                }
            }
            // Add dummy zero-weight terms if needed so PreparedDFS branches on any config-required var?
            // Wait: if a config requires vc NOT in pd.vars, then setting vc != req avoids the config WITHOUT changing ub!
            // Wait: let's verify that!!
            // Suppose vc is NOT in pd.vars (no rule mentions vc). Can a config ONLY kill a subset of vc's values?
            // If a config requires vc == 5 (1 value out of {5,6,7,8,9}), then choosing vc = 9 avoids that config AND keeps the exact same ub!
            // UNLESS a family of configs covers ALL {5,6,7,8,9} of vc? No config can require vc == 9 because host_degs[vc] = {5,6,7,8}!
            // Wait: setting vc = 9 ALWAYS avoids EVERY config that touches vc!!
            // MIND BLOWN!! Let's double check that!
            // In find_link_embeddings: host_degs[sv] = {5,6,7,8} and host_degs[pv] = {5,6,7,8}!
            // NO active configuration can EVER require vc == 9 for any 2-ring variable vc (100+i or 200+..)!
            // Therefore, if no rule touches vc, the adversary can ALWAYS set vc = 9 to evade all configs touching vc without changing any rule weight!
            // So `rel_set = pd.vars` is 100% EXACT!
            std::set<int> rel_set(pd.vars.begin(), pd.vars.end());
            auto cands = find_link_embeddings(W, active_cfgs, rel_set, true);
            PreparedReqs pr(pd, cands);

            std::vector<int> dead_p(plus_t.size(), 0), dead_m(minus_t.size(), 0);
            std::vector<int> rem_m = pd.init_rem_minus;
            std::vector<int> dead_r(pr.nr, 0), rem_r = pr.init_rem;

            int best_alive = -999999;
            int best_raw = -999999;

            auto dfs_raw = [&](auto& self, int depth, int cur_p, int cur_m) -> void {
                int ub = base + cur_p - cur_m;
                if (ub <= best_raw) return;
                if (depth == pd.nv) {
                    if (ub > best_raw) best_raw = ub;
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
                    self(self, depth + 1, np, nm);
                    for (int t : pd.killed_plus[depth][b]) dead_p[t]--;
                    for (int t : pd.sat_minus[depth][b]) rem_m[t]++;
                    for (int t : pd.killed_minus[depth][b]) dead_m[t]--;
                }
            };
            dfs_raw(dfs_raw, 0, pd.init_plus_sum, pd.init_sure_minus_sum);

            auto dfs_alive = [&](auto& self, int depth, int cur_p, int cur_m) -> void {
                int ub = base + cur_p - cur_m;
                if (ub <= best_alive) return;
                for (int r = 0; r < pr.nr; ++r) {
                    if (dead_r[r] == 0 && rem_r[r] == 0) return;
                }
                if (depth == pd.nv) {
                    if (ub > best_alive) best_alive = ub;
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
                    for (int r : pr.sat_req[depth][b]) rem_r[r]--;
                    for (int r : pr.killed_req[depth][b]) dead_r[r]++;

                    self(self, depth + 1, np, nm);

                    for (int t : pd.killed_plus[depth][b]) dead_p[t]--;
                    for (int t : pd.sat_minus[depth][b]) rem_m[t]++;
                    for (int t : pd.killed_minus[depth][b]) dead_m[t]++;
                    for (int r : pr.sat_req[depth][b]) rem_r[r]++;
                    for (int r : pr.killed_req[depth][b]) dead_r[r]--;
                }
            };
            dfs_alive(dfs_alive, 0, pd.init_plus_sum, pd.init_sure_minus_sum);

            raw_max_ub[idx] = best_raw;
            max_ub_alive[idx] = best_alive;
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();

    std::ofstream fout(out_path);
    long long n_killed = 0, n_neg = 0, n_zero = 0, n_pos = 0;
    for (int idx = 0; idx < N; ++idx) {
        int a = max_ub_alive[idx];
        if (a <= -900000) n_killed++;
        else if (a < 0) n_neg++;
        else if (a == 0) n_zero++;
        else n_pos++;
        fout << link_str(all_links[idx]) << " " << a << " " << raw_max_ub[idx] << "\n";
    }
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[SPOKE-SLACK] total=" << N << " 100%_config_killed=" << n_killed
              << " neg_slack=" << n_neg << " tight_zero=" << n_zero
              << " pos_viol=" << n_pos << " in " << std::fixed << std::setprecision(2) << dt << "s\n";
    return 0;
}
