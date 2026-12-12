// vulcan_spk_wallach_k7_k8.cpp
// =================================================================================================
// Bit-Parallel C++17 Symplectic Brauer Multigraph Orbit Synthesizer (k = 2..8)
// Designed for PAICE / Alliance Canada `vulcan.alliancecan.ca` (`-O3 -march=x86-64-v3 -fopenmp`)
// and fast single-thread local control verification on macOS (`clang++ -O3 -std=c++17`).
//
// Given leg count k (2 <= k <= 8), enumerates all (2k-1)!! perfect matchings of 2k boundary ports,
// filters out matchings with intra-leg self-arcs {2s, 2s+1}, groups the remaining matchings into
// canonical 2-regular multigraph orbits B_k (d_k = 1, 1, 6, 22, 130, 822, 6202 for k = 2..8)
// with exact antisymmetrization signs under Pi_k = prod_{s=0}^{k-1} (Id - tau_s), and synthesizes
// the exact polynomial Gram matrix (-1)^k * 2^k * H_k^sp(u) in Z[u] (or a specified orbit subset /
// SLURM shard [row_start, row_end)).
// =================================================================================================

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using EdgeList = std::vector<std::pair<int, int>>;

struct MatchingRec {
    std::array<uint8_t, 16> mate{};
    int8_t sign = 1;
};

static void enum_matchings_rec(
    int two_k,
    uint32_t used_mask,
    std::array<uint8_t, 16>& cur,
    std::vector<std::array<uint8_t, 16>>& out_valid
) {
    if (used_mask == ((1u << two_k) - 1u)) {
        out_valid.push_back(cur);
        return;
    }
    int i = __builtin_ctz(~used_mask);
    uint32_t rem = (~used_mask) & ((1u << two_k) - 1u) & ~(1u << i);
    while (rem) {
        int j = __builtin_ctz(rem);
        rem &= (rem - 1u);
        // Prune intra-leg self-arc {2s, 2s+1} immediately!
        if ((i ^ 1) == j) {
            continue;
        }
        cur[i] = static_cast<uint8_t>(j);
        cur[j] = static_cast<uint8_t>(i);
        enum_matchings_rec(two_k, used_mask | (1u << i) | (1u << j), cur, out_valid);
    }
}

static EdgeList induced_multigraph(int two_k, const std::array<uint8_t, 16>& mate) {
    EdgeList edges;
    edges.reserve(two_k / 2);
    for (int p = 0; p < two_k; ++p) {
        int q = mate[p];
        if (p < q) {
            int u = p >> 1;
            int v = q >> 1;
            if (u > v) std::swap(u, v);
            edges.emplace_back(u, v);
        }
    }
    std::sort(edges.begin(), edges.end());
    return edges;
}

static inline int count_loops(int two_k, const std::array<uint8_t, 16>& m1, const std::array<uint8_t, 16>& m2) {
    uint32_t vis = 0;
    int loops = 0;
    for (int p = 0; p < two_k; ++p) {
        if (!((vis >> p) & 1u)) {
            ++loops;
            int cur = p;
            while (!((vis >> cur) & 1u)) {
                vis |= (1u << cur);
                int nxt = m1[cur];
                vis |= (1u << nxt);
                cur = m2[nxt];
            }
        }
    }
    return loops;
}

int main(int argc, char** argv) {
    int k = 6;
    int shard = 0;
    int num_shards = 1;
    int max_orbits = -1; // -1 = all orbits
    std::string cycle_filter = "all"; // e.g., "2222" for k=8 4-digon sector (105 orbits)
    std::string out_path = "";

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--k" && i + 1 < argc) k = std::stoi(argv[++i]);
        else if (arg == "--shard" && i + 1 < argc) shard = std::stoi(argv[++i]);
        else if (arg == "--num-shards" && i + 1 < argc) num_shards = std::stoi(argv[++i]);
        else if (arg == "--max-orbits" && i + 1 < argc) max_orbits = std::stoi(argv[++i]);
        else if (arg == "--cycle-filter" && i + 1 < argc) cycle_filter = argv[++i];
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
    }

    if (k < 2 || k > 8) {
        std::cerr << "Supported k is 2..8\n";
        return 1;
    }

    auto t0 = std::chrono::steady_clock::now();
    int two_k = 2 * k;
    std::vector<std::array<uint8_t, 16>> valid_matchings;
    std::array<uint8_t, 16> cur_m{};
    enum_matchings_rec(two_k, 0u, cur_m, valid_matchings);

    // Group into 2-regular multigraph orbits and assign exact antisymmetric relative signs via BFS on tau_s swaps
    std::map<EdgeList, std::vector<std::array<uint8_t, 16>>> raw_groups;
    for (const auto& m : valid_matchings) {
        raw_groups[induced_multigraph(two_k, m)].push_back(m);
    }

    struct Orbit {
        EdgeList multigraph;
        std::vector<MatchingRec> members;
        int num_double_edges = 0;
    };

    std::vector<Orbit> orbits;
    orbits.reserve(raw_groups.size());

    for (auto& kv : raw_groups) {
        const EdgeList& mg = kv.first;
        // Count double edges (2-cycles) if filtering
        int dbl = 0;
        for (size_t idx = 0; idx + 1 < mg.size(); ++idx) {
            if (mg[idx] == mg[idx + 1]) {
                ++dbl;
                ++idx;
            }
        }
        if (cycle_filter == "digons_only" && dbl * 2 != k) {
            continue;
        }
        if (cycle_filter == "bipartite_half") {
            int half = k / 2;
            bool ok_bip = true;
            for (const auto& e : mg) {
                if ((e.first < half) == (e.second < half)) {
                    ok_bip = false;
                    break;
                }
            }
            if (!ok_bip) continue;
        }
        if (cycle_filter == "three_plus_cycles") {
            // Keep digon-heavy & 3-cycle orbits first for fast ghost detection
            if (dbl < (k / 2) - 1) continue;
        }

        auto& vec = kv.second;
        std::sort(vec.begin(), vec.end());
        std::map<std::array<uint8_t, 16>, int8_t> sign_map;
        std::vector<std::array<uint8_t, 16>> q;
        sign_map[vec[0]] = 1;
        q.push_back(vec[0]);
        size_t head = 0;
        while (head < q.size()) {
            auto cur = q[head++];
            int8_t cs = sign_map[cur];
            for (int s = 0; s < k; ++s) {
                int p0 = 2 * s, p1 = 2 * s + 1;
                auto nxt = cur;
                int a = cur[p0], b = cur[p1];
                nxt[p0] = static_cast<uint8_t>(b);
                nxt[p1] = static_cast<uint8_t>(a);
                nxt[b] = static_cast<uint8_t>(p0);
                nxt[a] = static_cast<uint8_t>(p1);
                auto it = sign_map.find(nxt);
                if (it == sign_map.end()) {
                    sign_map[nxt] = static_cast<int8_t>(-cs);
                    q.push_back(nxt);
                } else if (it->second != -cs) {
                    std::cerr << "FATAL: non-orientable orbit sign conflict!\n";
                    return 2;
                }
            }
        }
        if (sign_map.size() != vec.size()) {
            std::cerr << "FATAL: disconnected tau_s orbit (" << sign_map.size() << " vs " << vec.size() << ")!\n";
            return 2;
        }
        Orbit orb;
        orb.multigraph = mg;
        orb.num_double_edges = dbl;
        orb.members.reserve(vec.size());
        for (const auto& m : vec) {
            orb.members.push_back(MatchingRec{m, sign_map[m]});
        }
        orbits.push_back(std::move(orb));
        if (max_orbits > 0 && static_cast<int>(orbits.size()) >= max_orbits) {
            break;
        }
    }

    int D = static_cast<int>(orbits.size());
    int row_start = (D * shard) / num_shards;
    int row_end = (D * (shard + 1)) / num_shards;

    // Notice: For orbit pair (i, j):
    //   <Pi_k m_{i,0}, Pi_k m_{j,0}>_{G_k(N)}
    //   Since Pi_k^2 = 2^k Pi_k and tau_s is an isometry of G_k(N):
    //   Sum_{a in orb_i, b in orb_j} s_a s_b N^{loops(a,b)}
    //   = |orb_i| * Sum_{b in orb_j} s_{i,0} * s_b * N^{loops(m_{i,0}, b)}!
    // And in our normalized basis v_orb (matching prove_spk_schur_hilbert.py where H_k^sp(u) = (-1)^k G_k^true(-2-u)
    // and 2^k * H_k^sp(u) has entry (i,j) = (-1)^k * (2^k / |orb_i|? Wait: let's output exact loop-count polynomial
    // sum_{a in orb_i, b in orb_j} s_a s_b N^{loops(a,b)} divided by 2^k, which equals (|orb_i| / 2^k) * sum_{b in orb_j} ...
    // Wait: let's check exact scaling: in SymplecticHilbertPositivity.lean `synthOrbitGram`,
    //   entry(i, j) of 2^k * H_k^sp(u) = (-1)^k * (|orb_i| * sum_{b in orb_j} s_{i,0} s_b (-2-u)^{loops(m_{i,0}, b)}) / 2^k!
    // Since |orb_i| = 2^{k - c_i}, |orb_i| / 2^k = 2^{-c_i}, so multiplying by 2^k gives 2^{k - c_i} * sum_{b in orb_j} ...!
    // Let's verify: at k=2, c_0=1, |orb_0|=2: |orb_0| * sum_{b in orb_0} (N^2 - N) = 2 * (N^2 - N);
    // in Lean `synthOrbitGram`, `scale2k = (2^k) / |orb_1|`? No! Wait: in Lean `synthOrbitGram`:
    //   each basis vector is normalized or unnormalized? Different rows can be scaled by positive orbit size |orb_i|
    //   by congruence without changing inertia, OR to match H_k^sp(u) exactly:
    //   In prove_spk_schur_hilbert.py: basis vector e_i = (1 / |orb_i|) sum_{a in orb_i} s_a e_a,
    //   so e_i^T G_k(N) e_j = (1 / (|orb_i| |orb_j|)) * |orb_i| * sum_{b in orb_j} s_{i,0} s_b N^{loops(m_{i,0}, b)}
    //                       = (1 / |orb_j|) * sum_{b in orb_j} s_{i,0} s_b N^{loops(m_{i,0}, b)}!
    //   Since |orb_j| divides 2^k (|orb_j| = 2^{k - c_j} <= 2^{k-1}), multiplying by 2^k makes EVERY entry an EXACT INTEGER:
    //   (2^k * e_i^T H_k^sp(u) e_j) = (-1)^k * (2^k / |orb_j|) * sum_{b in orb_j} s_{i,0} s_b (-2-u)^{loops(m_{i,0}, b)}!
    // WAIT: is e_i^T G_k e_j symmetric in (i, j) when |orb_i| != |orb_j|?!
    // Let's check! Sum_{a in orb_i, b in orb_j} s_a s_b N^{loops(a,b)} IS manifestly symmetric in (i, j)!
    // Dividing by |orb_i| * |orb_j| IS ALSO MANIFESTLY SYMMETRIC in (i, j)!!
    //Wait: (1 / (|orb_i| |orb_j|)) * |orb_i| * sum_{b in orb_j} = (1 / |orb_j|) * sum_{b in orb_j}, which MUST equal
    // (1 / |orb_i|) * sum_{a in orb_i} by symmetry! And multiplying by 2^k (since max c_j = floor(k/2), min |orb_j| = 2^{ceil(k/2)},
    // so 2^k / |orb_j| = 2^{c_j} is ALWAYS an integer!!) gives an EXACT SYMMETRIC INTEGER POLYNOMIAL MATRIX!

    // Precompute binomial table (-2 - u)^L = (-1)^L (u + 2)^L = sum_{d=0}^L (-1)^L C(L, d) 2^{L-d} u^d for L = 0..k
    std::vector<std::array<int64_t, 9>> neg2_minus_u_pow(k + 1);
    for (int L = 0; L <= k; ++L) {
        neg2_minus_u_pow[L].fill(0);
        int64_t sgn = (L % 2 == 0) ? 1 : -1;
        int64_t comb = 1;
        for (int d = 0; d <= L; ++d) {
            if (d > 0) comb = comb * (L - d + 1) / d;
            int64_t p2 = 1LL << (L - d);
            neg2_minus_u_pow[L][d] = sgn * comb * p2;
        }
    }

    int64_t parity_k = (k % 2 == 0) ? 1 : -1;
    int num_rows = row_end - row_start;
    if (cycle_filter == "s4x4_invariant" && k == 8) {
        // Compute the exact S_4 x S_4 ({0,1,2,3} x {4,5,6,7})-invariant Gram matrix across ALL 6,202 orbits!
        // Group the D = 6,202 orbits into S_4 x S_4 signed orbits (checking which survive symmetrization!).
        std::map<EdgeList, int> orb_lookup;
        for (int idx = 0; idx < D; ++idx) {
            orb_lookup[orbits[idx].multigraph] = idx;
        }
        // Generate all 24 * 24 = 576 elements of S_4 x S_4
        std::vector<std::array<int, 8>> perms;
        std::array<int, 4> pL = {0, 1, 2, 3};
        do {
            std::array<int, 4> pR = {4, 5, 6, 7};
            do {
                std::array<int, 8> p{};
                for (int t = 0; t < 4; ++t) { p[t] = pL[t]; p[4 + t] = pR[t]; }
                perms.push_back(p);
            } while (std::next_permutation(pR.begin(), pR.end()));
        } while (std::next_permutation(pL.begin(), pL.end()));

        auto apply_perm_to_orbit = [&](int idx, const std::array<int, 8>& p) -> std::pair<int, int> {
            const auto& m = orbits[idx].members[0].mate;
            int8_t s0 = orbits[idx].members[0].sign;
            std::array<uint8_t, 16> m_img{};
            for (int pt = 0; pt < 16; ++pt) {
                int leg = pt >> 1, b = pt & 1;
                int dst_pt = 2 * p[leg] + b;
                int mate_pt = m[pt];
                int m_leg = mate_pt >> 1, m_b = mate_pt & 1;
                m_img[dst_pt] = static_cast<uint8_t>(2 * p[m_leg] + m_b);
            }
            EdgeList edges = induced_multigraph(16, m_img);
            int j = orb_lookup[edges];
            // Find m_img inside orbits[j].members (binary search since members are sorted!)
            int lo = 0, hi = static_cast<int>(orbits[j].members.size()) - 1;
            int8_t sj = 0;
            while (lo <= hi) {
                int mid = (lo + hi) / 2;
                if (orbits[j].members[mid].mate == m_img) {
                    sj = orbits[j].members[mid].sign;
                    break;
                } else if (orbits[j].members[mid].mate < m_img) lo = mid + 1;
                else hi = mid - 1;
            }
            return {j, static_cast<int>(s0 * sj)};
        };

        std::vector<bool> visited(D, false);
        // Each surviving S_4 x S_4 invariant basis vector is stored as sparse [(orb_idx, coeff), ...]
        std::vector<std::vector<std::pair<int, int64_t>>> inv_vecs;
        std::vector<int> rep_orbits;
        for (int i = 0; i < D; ++i) {
            if (visited[i]) continue;
            std::map<int, int64_t> acc;
            for (const auto& p : perms) {
                auto [j, sgn] = apply_perm_to_orbit(i, p);
                visited[j] = true;
                acc[j] += sgn;
            }
            std::vector<std::pair<int, int64_t>> nz;
            int64_t g = 0;
            for (auto& kv : acc) {
                if (kv.second != 0) {
                    nz.push_back(kv);
                    g = std::gcd(g, std::abs(kv.second));
                }
            }
            if (!nz.empty()) {
                for (auto& kv : nz) kv.second /= g;
                inv_vecs.push_back(std::move(nz));
                rep_orbits.push_back(inv_vecs.back()[0].first);
            }
        }

        int M_inv = static_cast<int>(inv_vecs.size());
        // Notice: by S_4 x S_4 equivariance of H_8^sp(u), for v_a = sum_{i} c_{a,i} e_i (where all i in supp(v_a)
        // lie in a single S_4 x S_4 orbit of size |supp(v_a)| with |c_{a,i}| == 1!):
        //   v_a^T H v_b = |supp(v_a)| * c_{a, i0} * sum_{(j, c_{b,j}) in v_b} c_{b,j} * H_{i0, j}!
        // So we ONLY need to compute M_inv rows of H (the rows i0 = rep_orbits[a]) instead of 6,202 rows!!
        std::vector<int64_t> inv_mat(static_cast<size_t>(M_inv) * M_inv * (k + 1), 0);
        for (int a = 0; a < M_inv; ++a) {
            int i0 = inv_vecs[a][0].first;
            int64_t ca0 = inv_vecs[a][0].second;
            int64_t supp_a = static_cast<int64_t>(inv_vecs[a].size());
            const auto& m_i0 = orbits[i0].members[0].mate;
            int8_t s_i0 = orbits[i0].members[0].sign;

            for (int b = 0; b < M_inv; ++b) {
                std::array<int64_t, 9> poly_cell{};
                poly_cell.fill(0);
                for (const auto& [j, cbj] : inv_vecs[b]) {
                    std::array<int64_t, 9> loop_hist{};
                    loop_hist.fill(0);
                    const auto& mem_j = orbits[j].members;
                    for (const auto& mb : mem_j) {
                        int L = count_loops(two_k, m_i0, mb.mate);
                        loop_hist[L] += static_cast<int64_t>(s_i0 * mb.sign);
                    }
                    int64_t scale = parity_k * ((1LL << k) / static_cast<int64_t>(mem_j.size()));
                    for (int L = 1; L <= k; ++L) {
                        int64_t cnt = loop_hist[L];
                        if (cnt == 0) continue;
                        for (int d = 0; d <= L; ++d) {
                            poly_cell[d] += supp_a * ca0 * cbj * scale * cnt * neg2_minus_u_pow[L][d];
                        }
                    }
                }
                size_t cell_off = (static_cast<size_t>(a) * M_inv + b) * (k + 1);
                for (int d = 0; d <= k; ++d) inv_mat[cell_off + d] = poly_cell[d];
            }
        }

        auto t1 = std::chrono::steady_clock::now();
        double elapsed = std::chrono::duration<double>(t1 - t0).count();
        std::cout << "[vulcan_spk_wallach] k=8 S4xS4-invariant across ALL D=" << D
                  << " orbits -> M_inv=" << M_inv << "x" << M_inv
                  << " elapsed=" << elapsed << "s\n";
        if (!out_path.empty()) {
            std::ofstream ofs(out_path, std::ios::binary);
            int32_t hdr[5] = {k, M_inv, 0, 1, M_inv};
            ofs.write(reinterpret_cast<const char*>(hdr), sizeof(hdr));
            for (int a = 0; a < M_inv; ++a) {
                int r_idx = rep_orbits[a];
                for (int e = 0; e < k; ++e) {
                    uint8_t uv[2] = {
                        static_cast<uint8_t>(orbits[r_idx].multigraph[e].first),
                        static_cast<uint8_t>(orbits[r_idx].multigraph[e].second)
                    };
                    ofs.write(reinterpret_cast<const char*>(uv), 2);
                }
            }
            ofs.write(reinterpret_cast<const char*>(inv_mat.data()), inv_mat.size() * sizeof(int64_t));
            ofs.close();
        }
        return 0;
    }

    // Store flattened polynomial coefficients: row r in [0, num_rows), col j in [0, D), deg d in [0, k]
    std::vector<int64_t> poly_mat(static_cast<size_t>(num_rows) * D * (k + 1), 0);

    #pragma omp parallel for schedule(dynamic)
    for (int i = row_start; i < row_end; ++i) {
        const auto& m_i0 = orbits[i].members[0].mate;
        int8_t s_i0 = orbits[i].members[0].sign;
        size_t r_off = static_cast<size_t>(i - row_start) * D * (k + 1);

        for (int j = 0; j < D; ++j) {
            std::array<int64_t, 9> loop_hist{};
            loop_hist.fill(0);
            const auto& mem_j = orbits[j].members;
            for (const auto& mb : mem_j) {
                int L = count_loops(two_k, m_i0, mb.mate);
                loop_hist[L] += static_cast<int64_t>(s_i0 * mb.sign);
            }
            int64_t scale = parity_k * ((1LL << k) / static_cast<int64_t>(mem_j.size()));
            size_t cell_off = r_off + static_cast<size_t>(j) * (k + 1);
            for (int L = 1; L <= k; ++L) {
                int64_t cnt = loop_hist[L];
                if (cnt == 0) continue;
                for (int d = 0; d <= L; ++d) {
                    poly_mat[cell_off + d] += scale * cnt * neg2_minus_u_pow[L][d];
                }
            }
        }
    }

    // Quick symmetry sanity check when full matrix is computed (num_shards == 1)
    if (num_shards == 1) {
        for (int i = 0; i < D; ++i) {
            for (int j = i + 1; j < D; ++j) {
                size_t off_ij = (static_cast<size_t>(i) * D + j) * (k + 1);
                size_t off_ji = (static_cast<size_t>(j) * D + i) * (k + 1);
                for (int d = 0; d <= k; ++d) {
                    if (poly_mat[off_ij + d] != poly_mat[off_ji + d]) {
                        std::cerr << "FATAL asymmetry at (" << i << "," << j << ") deg " << d << "\n";
                        return 3;
                    }
                }
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "[vulcan_spk_wallach] k=" << k
              << " valid_matchings=" << valid_matchings.size()
              << " orbits_D=" << D
              << " shard=" << shard << "/" << num_shards
              << " rows=[" << row_start << "," << row_end << ")"
              << " elapsed=" << elapsed << "s\n";

    if (!out_path.empty()) {
        std::ofstream ofs(out_path, std::ios::binary);
        int32_t hdr[5] = {k, D, shard, num_shards, num_rows};
        ofs.write(reinterpret_cast<const char*>(hdr), sizeof(hdr));
        // Write multigraph edge lists (each orbit has k edges of (u, v) uint8_t pairs)
        for (int idx = 0; idx < D; ++idx) {
            for (int e = 0; e < k; ++e) {
                uint8_t uv[2] = {
                    static_cast<uint8_t>(orbits[idx].multigraph[e].first),
                    static_cast<uint8_t>(orbits[idx].multigraph[e].second)
                };
                ofs.write(reinterpret_cast<const char*>(uv), 2);
            }
        }
        ofs.write(reinterpret_cast<const char*>(poly_mat.data()), poly_mat.size() * sizeof(int64_t));
        ofs.close();
    }

    return 0;
}
