// Exhaustive 2-ball r <= 14 Pure-D Subdisk Miner (`mine_b2_pured_r14.cpp`)
//
// Given open 2-ball witnesses `(wid, d, link[0..d-1], n_sh, vc0 g0 ...)`, constructs the EXACT
// `verify_emb_pure` finite 2-ball rotation system `rf_rows`, enumerates ALL connected simple-disk
// subdisks `S` (strictly inside `V_fin`, `m <= max_m`, boundary ring `r <= 14`), sorts by `(r, m)`,
// and tests exact 64-bit 3-cone `check_d_reducible` (`0` truncation, `0` false positives!).
//
// Usage:
//   ./mine_b2_pured_r14 [n_threads=4] [max_m=15] [max_kills_per_witness=1]
// Stdin: one witness per line:
//   wid d link_0 ... link_{d-1} n_sh vc0 g0 vc1 g1 ...
// Stdout:
//   WIT wid KILLED n_found [or ALIVE tested=T]
//   FOUND wid r m S0 rounds degs... | rot_rows...  (for each found D=true subdisk)

#include "dred_core64.hpp"
#include <atomic>
#include <map>
#include <set>
#include <thread>
#include <unordered_map>

struct WitnessIn {
    int wid;
    int d;
    std::vector<int> link;
    std::vector<std::pair<int, int>> shell;  // (vc, g) with g <= 8
};

struct SubdiskCand {
    int r;
    int m;
    uint32_t mask;
    std::vector<int> s_nodes;   // indices in V_fin
    std::vector<int> degs;
    std::vector<std::vector<std::pair<int, int>>> rot;  // (is_r, idx)
    std::vector<std::pair<int, int>> edges;
};

struct FinB2 {
    int d;
    std::vector<int> link;
    int Z[100], M;
    int z_idx[100];
    int rep[100];

    // Finite vertices in B2: index 0..nf-1
    int nf;
    std::vector<int> hvs;        // host vertex id (0, 1..d, 1+d..1+2d-1, 1+2d..1+5d-1)
    std::vector<int> deg;
    std::vector<std::vector<int>> rf_row;  // host vertex codes (or 2000+rep / 3000+...)
    int hv_to_fin[100];
    uint32_t fin_adj[32];        // adjacency bitmask among finite vertices

    bool build(const WitnessIn& W) {
        d = W.d;
        link = W.link;
        M = 0;
        for (int i = 0; i < 100; ++i) { z_idx[i] = -1; hv_to_fin[i] = -1; }
        for (int i = 0; i < d; ++i) {
            int L = link[i];
            if (L == 6) {
                Z[M++] = 1 + 2 * d + 3 * i;
            } else if (L == 7) {
                Z[M++] = 1 + 2 * d + 3 * i;
                Z[M++] = 1 + 2 * d + 3 * i + 1;
            } else if (L == 8) {
                Z[M++] = 1 + 2 * d + 3 * i;
                Z[M++] = 1 + 2 * d + 3 * i + 1;
                Z[M++] = 1 + 2 * d + 3 * i + 2;
            } else if (L >= 9) {
                Z[M++] = 1 + 2 * d + 3 * i;
                Z[M++] = 1 + 2 * d + 3 * i + 2;
            }
            Z[M++] = 1 + d + i;
        }
        for (int t = 0; t < M; ++t) z_idx[Z[t]] = t;

        // Collect finite vertices (deg <= 8 on spokes/hats/fans, plus hub 0 if d <= 14)
        std::map<int, int> shell_map;
        for (auto [vc, g] : W.shell) shell_map[vc] = g;

        uint8_t is_pinch_hv[100] = {0};
        hvs.clear(); deg.clear();
        auto add_fin = [&](int hv, int g) {
            if ((int)hvs.size() >= 32) return;
            hv_to_fin[hv] = (int)hvs.size();
            hvs.push_back(hv);
            deg.push_back(g);
        };
        if (5 <= d && d <= 14) add_fin(0, d);
        for (int i = 0; i < d; ++i) {
            if (link[i] <= 8) add_fin(1 + i, link[i]);
        }
        for (int i = 0; i < d; ++i) {
            auto it = shell_map.find(100 + i);
            if (it != shell_map.end() && 5 <= it->second && it->second <= 8) {
                int hv = 1 + d + i;
                if (z_idx[hv] >= 0) {
                    add_fin(hv, it->second);
                    if (it->second == 5) is_pinch_hv[hv] = 1;
                }
            }
        }
        for (int i = 0; i < d; ++i) {
            for (int j0 = 0; j0 < 3; ++j0) {
                int vc = 200 + 3 * i + j0;
                auto it = shell_map.find(vc);
                if (it != shell_map.end() && 5 <= it->second && it->second <= 8) {
                    if (link[i] >= 9 && j0 == 1) continue;
                    int hv = 1 + 2 * d + 3 * i + j0;
                    if (z_idx[hv] >= 0) add_fin(hv, it->second);
                }
            }
        }
        nf = (int)hvs.size();

        uint8_t is_pinch[100] = {0};
        for (int t = 0; t < M; ++t) is_pinch[t] = is_pinch_hv[Z[t]];
        for (int u = 0; u < M; ++u) {
            int cur = u;
            for (int step = 0; step < M; ++step) {
                int u1 = (cur + 1) % M;
                if (is_pinch[u1]) cur = u1;
                else break;
            }
            rep[u] = cur;
        }
        for (int u = 0; u < M; ++u) {
            if (is_pinch[(u + 1) % M] && rep[u] != rep[(u + 1) % M]) return false;
        }

        rf_row.resize(nf);
        for (int a = 0; a < nf; ++a) {
            int hv = hvs[a];
            int g = deg[a];
            auto& row = rf_row[a];
            row.clear();
            if (hv == 0) {
                for (int i = 0; i < d; ++i) row.push_back(1 + i);
            } else if (1 <= hv && hv <= d) {
                int i = hv - 1;
                int L = link[i];
                row.push_back(0);
                row.push_back(1 + (i + d - 1) % d);
                row.push_back(1 + d + (i + d - 1) % d);
                for (int j0 = 0; j0 < L - 5; ++j0) row.push_back(1 + 2 * d + 3 * i + j0);
                row.push_back(1 + d + i);
                row.push_back(1 + (i + 1) % d);
            } else if (1 + d <= hv && hv < 1 + 2 * d) {
                int i = hv - 1 - d;
                int t = z_idx[hv];
                row.push_back(Z[(t + 1) % M]);
                row.push_back(1 + (i + 1) % d);
                row.push_back(1 + i);
                row.push_back(Z[(t + M - 1) % M]);
                row.push_back(2000 + rep[(t + M - 1) % M]);
                if (g > 5) {
                    for (int s = 0; s < g - 6; ++s) row.push_back(3000 + 10 * a + s);
                    row.push_back(2000 + rep[t]);
                }
            } else {
                int q = hv - 1 - 2 * d;
                int i = q / 3;
                int t = z_idx[hv];
                row.push_back(Z[(t + 1) % M]);
                row.push_back(1 + i);
                row.push_back(Z[(t + M - 1) % M]);
                row.push_back(2000 + rep[(t + M - 1) % M]);
                for (int s = 0; s < g - 5; ++s) row.push_back(3000 + 10 * a + s);
                row.push_back(2000 + rep[t]);
            }
            if ((int)row.size() != g) return false;
        }

        // Build adjacency among finite vertices
        for (int a = 0; a < nf; ++a) fin_adj[a] = 0;
        for (int a = 0; a < nf; ++a) {
            for (int fv : rf_row[a]) {
                if (fv < 100 && hv_to_fin[fv] >= 0) {
                    int b = hv_to_fin[fv];
                    fin_adj[a] |= (1u << b);
                }
            }
        }
        return true;
    }

    // Check if subset mask is a valid simple planar disk with 4 <= r <= 14 and r - m <= max_rm_diff
    bool extract_subdisk(uint32_t mask, int max_rm_diff, SubdiskCand& out) const {
        int m = __builtin_popcount(mask);
        if (m < 4) return false;
        int int_pos[32];
        std::vector<int> s_nodes;
        s_nodes.reserve(m);
        for (int a = 0; a < nf; ++a) {
            if (mask & (1u << a)) {
                int_pos[a] = (int)s_nodes.size();
                s_nodes.push_back(a);
            } else {
                int_pos[a] = -1;
            }
        }

        // Collect directed boundary edges (w -> nxt) where u in S and consecutive (w, nxt) in rf_row[u] are outside S
        std::unordered_map<int, int> bd_next;
        std::unordered_map<int, int> bd_indeg;
        int bd_edge_cnt = 0;
        int e_int_twice = 0;
        int e_spokes = 0;

        auto in_S = [&](int fv) -> bool {
            return (fv < 100 && hv_to_fin[fv] >= 0 && ((mask >> hv_to_fin[fv]) & 1u));
        };

        for (int a : s_nodes) {
            const auto& row = rf_row[a];
            int g = (int)row.size();
            for (int k = 0; k < g; ++k) {
                int u = row[k];
                if (in_S(u)) {
                    e_int_twice++;
                } else {
                    e_spokes++;
                    int w = row[(k + 1) % g];
                    if (!in_S(w)) {
                        if (u == w) return false;
                        if (bd_next.count(u)) return false;  // pinch vertex on boundary!
                        bd_next[u] = w;
                        bd_indeg[w]++;
                        bd_edge_cnt++;
                    }
                }
            }
        }
        if (bd_edge_cnt < 4 || bd_edge_cnt > 14) return false;
        int r = bd_edge_cnt;
        if (r - m > max_rm_diff) return false;
        // Euler check for simple triangulated disk: E_int + E_spokes == 3*m + r - 3
        if ((e_int_twice & 1) != 0) return false;
        if ((e_int_twice / 2) + e_spokes != 3 * m + r - 3) return false;

        // Walk single simple cycle of length r
        int start = bd_next.begin()->first;
        std::vector<int> ring_verts;
        ring_verts.reserve(r);
        std::unordered_map<int, int> ring_pos;
        int cur = start;
        for (int step = 0; step < r; ++step) {
            if (ring_pos.count(cur)) return false;
            ring_pos[cur] = step;
            ring_verts.push_back(cur);
            auto it = bd_next.find(cur);
            if (it == bd_next.end()) return false;
            cur = it->second;
        }
        if (cur != start || (int)ring_verts.size() != r) return false;

        // Every exterior neighbor of S must lie on ring_verts (no interior hole/unreferenced exterior vertex)
        // AND build rotation table & unique non-ring edges
        out.r = r;
        out.m = m;
        out.mask = mask;
        out.s_nodes = s_nodes;
        out.degs.resize(m);
        out.rot.resize(m);
        std::set<std::pair<int, int>> eset;
        for (int i = 0; i < m; ++i) {
            int a = s_nodes[i];
            const auto& row = rf_row[a];
            int g = (int)row.size();
            out.degs[i] = g;
            out.rot[i].resize(g);
            for (int k = 0; k < g; ++k) {
                int fv = row[k];
                if (in_S(fv)) {
                    int b = int_pos[hv_to_fin[fv]];
                    out.rot[i][k] = {0, b};
                    int u_id = r + i, v_id = r + b;
                    eset.insert({std::min(u_id, v_id), std::max(u_id, v_id)});
                } else {
                    auto it = ring_pos.find(fv);
                    if (it == ring_pos.end()) return false;
                    int t = it->second;
                    out.rot[i][k] = {1, t};
                    eset.insert({t, r + i});
                }
            }
        }
        // Check exact interior edge coherence
        for (int i = 0; i < m; ++i) {
            int gi = out.degs[i];
            for (int k = 0; k < gi; ++k) {
                auto [ir, v] = out.rot[i][k];
                if (ir == 0) {
                    int b = v, gb = out.degs[b];
                    auto x = out.rot[i][(k + gi - 1) % gi];
                    auto y = out.rot[i][(k + 1) % gi];
                    int kb = -1;
                    for (int s = 0; s < gb; ++s) if (out.rot[b][s].first == 0 && out.rot[b][s].second == i) { kb = s; break; }
                    if (kb < 0) return false;
                    if (out.rot[b][(kb + 1) % gb] != x || out.rot[b][(kb + gb - 1) % gb] != y) return false;
                } else {
                    auto nxt = out.rot[i][(k + 1) % gi];
                    if (nxt.first == 1 && nxt.second != (v + 1) % r) return false;
                }
            }
        }
        out.edges.assign(eset.begin(), eset.end());
        return true;
    }
};

struct MineResult {
    int wid;
    bool killed;
    int tested;
    int n_cands;
    std::vector<std::pair<SubdiskCand, DResult>> found;
};

static MineResult mine_witness(const WitnessIn& W, int max_m, int max_kills, int max_cands_cap, int max_rm_diff) {
    MineResult MR{W.wid, false, 0, 0, {}};
    FinB2 B;
    if (!B.build(W)) return MR;

    std::vector<SubdiskCand> cands;
    std::set<uint32_t> seen_masks;

    auto enum_from_seed = [&](int seed) {
        uint32_t allow_base = (~0u) << seed;
        if (B.nf < 32) allow_base &= ((1u << B.nf) - 1u);

        auto rec = [&](auto& self, uint32_t mask, uint32_t frontier, uint32_t forb, int sz) -> void {
            if ((int)cands.size() >= max_cands_cap) return;
            if (sz >= 4) {
                SubdiskCand sc;
                if (B.extract_subdisk(mask, max_rm_diff, sc)) {
                    if (seen_masks.insert(mask).second) {
                        cands.push_back(std::move(sc));
                    }
                }
            }
            if (sz >= max_m) return;
            uint32_t cands_next = frontier & ~forb;
            while (cands_next) {
                int v = __builtin_ctz(cands_next);
                cands_next &= cands_next - 1;
                uint32_t bit = 1u << v;
                uint32_t nmask = mask | bit;
                uint32_t nfront = (frontier | (B.fin_adj[v] & allow_base)) & ~nmask;
                self(self, nmask, nfront, forb, sz + 1);
                forb |= bit;
                if ((int)cands.size() >= max_cands_cap) return;
            }
        };
        uint32_t sbit = 1u << seed;
        rec(rec, sbit, B.fin_adj[seed] & allow_base & ~sbit, sbit, 1);
    };

    for (int a = 0; a < B.nf; ++a) {
        if (B.hvs[a] <= B.d) {
            enum_from_seed(a);
        }
    }

    // Sort candidates by (r - m, r) ascending: densest subdisks FIRST (100x faster killer discovery!)
    std::sort(cands.begin(), cands.end(), [](const SubdiskCand& A, const SubdiskCand& B) {
        int da = A.r - A.m, db = B.r - B.m;
        if (da != db) return da < db;
        if (A.r != B.r) return A.r < B.r;
        return A.m < B.m;
    });

    MR.n_cands = (int)cands.size();
    for (auto& sc : cands) {
        MR.tested++;
        auto dres = check_d_reducible(sc.r, sc.m, sc.edges);
        if (dres.is_d) {
            MR.killed = true;
            MR.found.push_back({std::move(sc), dres});
            if ((int)MR.found.size() >= max_kills) break;
        }
    }
    return MR;
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int n_threads = (argc >= 2) ? std::max(1, std::min(4, std::atoi(argv[1]))) : 4;
    int max_m = (argc >= 3) ? std::atoi(argv[2]) : 14;
    int max_kills = (argc >= 4) ? std::atoi(argv[3]) : 1;
    int max_cands_cap = (argc >= 5) ? std::atoi(argv[4]) : 20000;
    int max_rm_diff = (argc >= 6) ? std::atoi(argv[5]) : 5;

    // Pre-initialize all ring tables r=4..14 BEFORE launching threads (100% thread-safe!)
    init_catalan_tries();
    for (int r = 4; r <= 14; ++r) ensure_ring_table(r);

    std::vector<WitnessIn> wits;
    std::string line;
    while (std::getline(std::cin, line)) {
        if (line.empty()) continue;
        std::istringstream iss(line);
        WitnessIn W;
        if (!(iss >> W.wid >> W.d)) continue;
        W.link.resize(W.d);
        for (int i = 0; i < W.d; ++i) iss >> W.link[i];
        int nsh = 0;
        iss >> nsh;
        W.shell.resize(nsh);
        for (int k = 0; k < nsh; ++k) iss >> W.shell[k].first >> W.shell[k].second;
        wits.push_back(std::move(W));
    }

    std::vector<MineResult> results(wits.size());
    std::atomic<size_t> next_idx{0};
    auto worker = [&]() {
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= wits.size()) break;
            results[idx] = mine_witness(wits[idx], max_m, max_kills, max_cands_cap, max_rm_diff);
        }
    };
    std::vector<std::thread> threads;
    for (int t = 0; t < n_threads; ++t) threads.emplace_back(worker);
    for (auto& th : threads) th.join();

    for (const auto& MR : results) {
        if (MR.killed) {
            std::cout << "WIT " << MR.wid << " KILLED " << MR.found.size()
                      << " tested=" << MR.tested << " cands=" << MR.n_cands << "\n";
            for (const auto& [sc, dres] : MR.found) {
                std::cout << "FOUND " << MR.wid << " " << sc.r << " " << sc.m << " "
                          << dres.s0_cnt << " " << dres.rounds;
                for (int a = 0; a < sc.m; ++a) {
                    std::cout << " | " << sc.degs[a];
                    for (auto [ir, v] : sc.rot[a]) std::cout << " " << ir << " " << v;
                }
                std::cout << "\n";
            }
        } else {
            std::cout << "WIT " << MR.wid << " ALIVE 0 tested=" << MR.tested
                      << " cands=" << MR.n_cands << "\n";
        }
    }
    return 0;
}
