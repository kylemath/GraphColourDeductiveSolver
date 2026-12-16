// Standalone C++17 Exact Bank-Reducibility Shell Filter for `solve_r14_compact_jt_lp.py`
// (`NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack/filter_cegar_shells.cpp`)
//
// Reuses `fast_hb_bnb.cpp`'s exact `B2Host` + `match_word_clauses` directly (zero code duplication,
// zero edits to `experiments/fast_hb_bnb.cpp`) to purge baseline shells in `fresh_hbw0_state.pkl`
// that have become D-reducible under an expanded bank (e.g., `unified_pured_r14_bank_cegar.txt`).
//
// Input file format (1 shell per line):
//   sid d L_0 ... L_{d-1} nv vc_0 g_0 ... vc_{nv-1} g_{nv-1}
// Output (stdout):
//   KEPT <n_kept> KILLED <n_killed>
//   <sid_kept_0> <sid_kept_1> ...

#define main fast_hb_bnb_orig_main
#include "../experiments/fast_hb_bnb.cpp"
#undef main
#include <thread>

struct ShellRec {
    int sid;
    int d;
    std::array<int, 16> link;
    std::vector<std::pair<int, int>> sh;
};

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    if (argc < 4) {
        std::cerr << "Usage: filter_cegar_shells <bank.txt> <shells.txt> <threads>\n";
        return 1;
    }
    load_bank(argv[1]);
    build_anchor_index();

    std::ifstream in(argv[2]);
    if (!in) {
        std::cerr << "Failed to open shells: " << argv[2] << "\n";
        return 1;
    }
    std::vector<ShellRec> shells;
    int sid, d;
    while (in >> sid >> d) {
        ShellRec rec;
        rec.sid = sid;
        rec.d = d;
        rec.link.fill(0);
        for (int i = 0; i < d; ++i) in >> rec.link[i];
        int nv = 0;
        in >> nv;
        rec.sh.resize(nv);
        for (int j = 0; j < nv; ++j) in >> rec.sh[j].first >> rec.sh[j].second;
        shells.push_back(std::move(rec));
    }

    // Group shells by unique (d, link) so match_word_clauses runs once per collar word!
    std::map<std::pair<int, std::array<int, 16>>, std::vector<int>> groups;
    for (int idx = 0; idx < (int)shells.size(); ++idx) {
        groups[{shells[idx].d, shells[idx].link}].push_back(idx);
    }
    std::vector<std::pair<std::pair<int, std::array<int, 16>>, std::vector<int>>> grp_vec(
        groups.begin(), groups.end());

    std::vector<uint8_t> keep_flag(shells.size(), 1);
    std::atomic<int> next_g{0};
    int nt = std::max(1, std::min(16, std::atoi(argv[3])));

    auto worker = [&]() {
        uint8_t var_ok[400];
        std::fill(var_ok, var_ok + 400, 1);
        std::vector<MatchedClause> clauses;
        std::vector<int> uncond_cids;
        uint8_t sh_deg[400];

        while (true) {
            int gi = next_g.fetch_add(1);
            if (gi >= (int)grp_vec.size()) break;
            const auto& [key, idxs] = grp_vec[gi];
            bool found_uncond = false;
            match_word_clauses(key.first, key.second, var_ok, false, false,
                               clauses, found_uncond, uncond_cids);
            if (found_uncond) {
                for (int si : idxs) keep_flag[si] = 0;
                continue;
            }
            if (clauses.empty()) continue;
            for (int si : idxs) {
                std::fill(sh_deg, sh_deg + 400, 9);
                for (const auto& [vc, g] : shells[si].sh) {
                    if (vc >= 0 && vc < 400) sh_deg[vc] = (uint8_t)g;
                }
                bool killed = false;
                for (const auto& cl : clauses) {
                    bool sat = true;
                    for (const auto& [vc, g] : cl.reqs) {
                        if (sh_deg[vc] != (uint8_t)g) { sat = false; break; }
                    }
                    if (sat) { killed = true; break; }
                }
                if (killed) keep_flag[si] = 0;
            }
        }
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < nt; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    int n_kept = 0, n_killed = 0;
    for (size_t i = 0; i < shells.size(); ++i) {
        if (keep_flag[i]) ++n_kept;
        else ++n_killed;
    }
    std::cout << "KEPT " << n_kept << " KILLED " << n_killed << "\n";
    for (size_t i = 0; i < shells.size(); ++i) {
        if (keep_flag[i]) std::cout << shells[i].sid << "\n";
    }
    return 0;
}
