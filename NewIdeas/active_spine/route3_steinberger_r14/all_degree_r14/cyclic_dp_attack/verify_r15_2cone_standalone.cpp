// Standalone Independent Two-Cone (`w_3 = 0`) Verifier for `r <= 15` Configurations
// (`NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack/verify_r15_2cone_standalone.cpp`)
//
// Reads independent edge lists reconstructed from Python's `rot_full_ok`-verified `pt.Conf`:
//   r m n_edges u_0 v_0 ... u_{E-1} v_{E-1}
// Outputs:
//   OK s0=<cnt> rounds=<rds>   or   FAIL rem=<rem>
// Memory footprint: < 25 MB total (replaces 64+ GB Python big-int bitmask tables at r = 15!).

#include "dred_core64_r15_2cone.hpp"

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    init_catalan_tries();

    int r, m, ne;
    while (std::cin >> r >> m >> ne) {
        std::vector<std::pair<int, int>> edges(ne);
        for (int i = 0; i < ne; ++i) std::cin >> edges[i].first >> edges[i].second;
        if (r < 4 || r > 15 || m < 1) {
            std::cout << "FAIL rem=-1\n" << std::flush;
            continue;
        }
        auto res = check_d_reducible_2cone(r, m, edges);
        if (res.is_d && res.rem == 0) {
            std::cout << "OK s0=" << res.s0_cnt << " rounds=" << res.rounds << "\n" << std::flush;
        } else {
            std::cout << "FAIL rem=" << res.rem << "\n" << std::flush;
        }
    }
    return 0;
}
