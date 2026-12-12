// vulcan_k8_z2_4_exact_inertia.cpp
// =================================================================================================
// Full Uncompressed k = 8 (6,202 x 6,202, 1,190,672 Brauer Matchings) Exact Rational Bareiss
// Inertia Certifier via Exact Z_2^4 = <(0,1),(2,3),(4,5),(6,7)> Orthogonal Block-Diagonalization.
//
// Designed for PAICE / Alliance Canada `vulcan.alliancecan.ca`:
//   g++ -O3 -march=x86-64-v3 -std=c++17 -fopenmp vulcan_k8_z2_4_exact_inertia.cpp \
//       -lgmp -lgmpxx -o results/vulcan_k8_z2_4_exact_inertia
//
// Zero floating-point arithmetic anywhere in the computation. Every Sylvester Bareiss division
// is checked for exact zero remainder (`mpz_divisible_p`) inside GMP arbitrary-precision `mpz_class`.
// =================================================================================================

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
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
        if ((i ^ 1) == j) continue; // prune intra-leg self-arc {2s, 2s+1}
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

struct Inertia {
    int pos = 0;
    int neg = 0;
    int zero = 0;
};

// Exact arbitrary-precision GMP Sylvester Bareiss LDL^T with 1x1 min-limb diagonal pivoting
// and 2x2 hyperbolic zero-diagonal pivoting. Asserts exact zero remainder at every division.
static Inertia exact_gmp_bareiss_inertia(int n, std::vector<std::vector<mpz_class>>& A) {
    mpz_class prev(1);
    int pos = 0;
    int neg = 0;
    int k = 0;

    while (k < n) {
        // 1. Choose nonzero diagonal pivot with minimum GMP limb size to control coefficient growth
        int piv_idx = -1;
        size_t best_limbs = SIZE_MAX;
        for (int i = k; i < n; ++i) {
            if (mpz_sgn(A[i][i].get_mpz_t()) != 0) {
                size_t limbs = mpz_size(A[i][i].get_mpz_t());
                if (limbs < best_limbs) {
                    best_limbs = limbs;
                    piv_idx = i;
                    if (limbs == 1) break;
                }
            }
        }

        if (piv_idx != -1) {
            if (piv_idx != k) {
                std::swap(A[k], A[piv_idx]);
                for (int r = k; r < n; ++r) {
                    std::swap(A[r][k], A[r][piv_idx]);
                }
            }
            const mpz_class p = A[k][k];
            if ((mpz_sgn(p.get_mpz_t()) > 0) == (mpz_sgn(prev.get_mpz_t()) > 0)) {
                ++pos;
            } else {
                ++neg;
            }

            // Copy row k (j >= k+1) for clean OpenMP read access
            const int rem = n - (k + 1);
            std::vector<mpz_class> row_k(rem);
            for (int t = 0; t < rem; ++t) row_k[t] = A[k][k + 1 + t];

            bool div_ok = true;
            #pragma omp parallel for schedule(dynamic, 4) reduction(&&:div_ok)
            for (int i = k + 1; i < n; ++i) {
                const mpz_class& aik = row_k[i - (k + 1)];
                mpz_class num, q;
                for (int j = i; j < n; ++j) {
                    num = p * A[i][j] - aik * row_k[j - (k + 1)];
                    if (!mpz_divisible_p(num.get_mpz_t(), prev.get_mpz_t())) {
                        div_ok = false;
                    }
                    mpz_divexact(q.get_mpz_t(), num.get_mpz_t(), prev.get_mpz_t());
                    A[i][j] = q;
                }
            }
            if (!div_ok) {
                std::cerr << "FATAL: exact Bareiss 1x1 division failed at step k=" << k << "\n";
                std::exit(10);
            }
            for (int i = k + 1; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    A[j][i] = A[i][j];
                }
            }
            prev = p;
            ++k;
            continue;
        }

        // 2. All remaining diagonal entries are 0: locate smallest-limb nonzero off-diagonal A[p][q]
        int pi = -1, qi = -1;
        best_limbs = SIZE_MAX;
        for (int i = k; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (mpz_sgn(A[i][j].get_mpz_t()) != 0) {
                    size_t limbs = mpz_size(A[i][j].get_mpz_t());
                    if (limbs < best_limbs) {
                        best_limbs = limbs;
                        pi = i;
                        qi = j;
                    }
                }
            }
        }
        if (pi == -1) {
            break; // Remaining submatrix is identically zero
        }

        if (pi != k) {
            std::swap(A[k], A[pi]);
            for (int r = k; r < n; ++r) std::swap(A[r][k], A[r][pi]);
            if (qi == k) qi = pi;
        }
        if (qi != k + 1) {
            std::swap(A[k + 1], A[qi]);
            for (int r = k; r < n; ++r) std::swap(A[r][k + 1], A[r][qi]);
        }

        const mpz_class b = A[k][k + 1];
        ++pos;
        ++neg;
        mpz_class neg_b2 = -(b * b);
        if (!mpz_divisible_p(neg_b2.get_mpz_t(), prev.get_mpz_t())) {
            std::cerr << "FATAL: exact Bareiss 2x2 det division failed at k=" << k << "\n";
            std::exit(11);
        }
        mpz_class det2;
        mpz_divexact(det2.get_mpz_t(), neg_b2.get_mpz_t(), prev.get_mpz_t());
        mpz_class prev2 = prev * prev;

        const int rem2 = n - (k + 2);
        std::vector<mpz_class> r0(rem2), r1(rem2);
        for (int t = 0; t < rem2; ++t) {
            r0[t] = A[k][k + 2 + t];
            r1[t] = A[k + 1][k + 2 + t];
        }

        bool div_ok = true;
        #pragma omp parallel for schedule(dynamic, 4) reduction(&&:div_ok)
        for (int i = k + 2; i < n; ++i) {
            const mpz_class& ai0 = r0[i - (k + 2)];
            const mpz_class& ai1 = r1[i - (k + 2)];
            mpz_class num, q;
            for (int j = i; j < n; ++j) {
                num = neg_b2 * A[i][j] + b * (ai0 * r1[j - (k + 2)] + ai1 * r0[j - (k + 2)]);
                if (!mpz_divisible_p(num.get_mpz_t(), prev2.get_mpz_t())) {
                    div_ok = false;
                }
                mpz_divexact(q.get_mpz_t(), num.get_mpz_t(), prev2.get_mpz_t());
                A[i][j] = q;
            }
        }
        if (!div_ok) {
            std::cerr << "FATAL: exact Bareiss 2x2 Schur division failed at k=" << k << "\n";
            std::exit(12);
        }
        for (int i = k + 2; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                A[j][i] = A[i][j];
            }
        }
        prev = det2;
        k += 2;
    }

    return Inertia{pos, neg, n - pos - neg};
}

int main(int argc, char** argv) {
    int chi_mask = 0;
    std::string out_json = "";
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--chi" && i + 1 < argc) chi_mask = std::stoi(argv[++i]);
        else if (arg == "--out" && i + 1 < argc) out_json = argv[++i];
    }
    if (chi_mask < 0 || chi_mask >= 16) {
        std::cerr << "--chi must be in 0..15\n";
        return 1;
    }

    auto t0 = std::chrono::steady_clock::now();
    constexpr int k = 8;
    constexpr int two_k = 16;

    // 1. Enumerate all 1,190,672 valid 16-port Brauer matchings and 6,202 multigraph orbits
    std::vector<std::array<uint8_t, 16>> valid_matchings;
    valid_matchings.reserve(1200000);
    std::array<uint8_t, 16> cur_m{};
    enum_matchings_rec(two_k, 0u, cur_m, valid_matchings);

    std::map<EdgeList, std::vector<std::array<uint8_t, 16>>> raw_groups;
    for (const auto& m : valid_matchings) {
        raw_groups[induced_multigraph(two_k, m)].push_back(m);
    }

    struct Orbit {
        EdgeList multigraph;
        std::vector<MatchingRec> members;
    };
    std::vector<Orbit> orbits;
    orbits.reserve(raw_groups.size());
    std::map<EdgeList, int> orb_lookup;

    for (auto& kv : raw_groups) {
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
        Orbit orb;
        orb.multigraph = kv.first;
        orb.members.reserve(vec.size());
        for (const auto& m : vec) orb.members.push_back(MatchingRec{m, sign_map[m]});
        int idx = static_cast<int>(orbits.size());
        orb_lookup[orb.multigraph] = idx;
        orbits.push_back(std::move(orb));
    }

    const int D = static_cast<int>(orbits.size());
    if (D != 6202 || valid_matchings.size() != 1190672) {
        std::cerr << "FATAL: unexpected k=8 counts D=" << D << " matchings=" << valid_matchings.size() << "\n";
        return 3;
    }

    // 2. Build exact signed action of H = Z_2^4 = <(0,1),(2,3),(4,5),(6,7)> on all 6,202 orbits
    std::array<std::array<int, 8>, 16> h_perms{};
    for (int g = 0; g < 16; ++g) {
        for (int b = 0; b < 4; ++b) {
            if ((g >> b) & 1) {
                h_perms[g][2 * b] = 2 * b + 1;
                h_perms[g][2 * b + 1] = 2 * b;
            } else {
                h_perms[g][2 * b] = 2 * b;
                h_perms[g][2 * b + 1] = 2 * b + 1;
            }
        }
    }

    // Precompute g . e_i = (j, sgn) for all g in 0..15, i in 0..6201
    std::vector<std::array<std::pair<int, int8_t>, 16>> h_action(D);
    #pragma omp parallel for schedule(static)
    for (int i = 0; i < D; ++i) {
        const auto& m = orbits[i].members[0].mate;
        int8_t s0 = orbits[i].members[0].sign;
        for (int g = 0; g < 16; ++g) {
            const auto& p = h_perms[g];
            std::array<uint8_t, 16> m_img{};
            for (int pt = 0; pt < 16; ++pt) {
                int leg = pt >> 1, b = pt & 1;
                int dst_pt = 2 * p[leg] + b;
                int mate_pt = m[pt];
                int m_leg = mate_pt >> 1, m_b = mate_pt & 1;
                m_img[dst_pt] = static_cast<uint8_t>(2 * p[m_leg] + m_b);
            }
            EdgeList edges = induced_multigraph(16, m_img);
            int j = orb_lookup.at(edges);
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
            h_action[i][g] = {j, static_cast<int8_t>(s0 * sj)};
        }
    }

    // Verify sum_{chi=0..15} dim(B_8^chi) == 6,202 and extract basis vectors for `chi_mask`
    int total_sum_dims = 0;
    std::vector<std::vector<std::pair<int, int64_t>>> chi_vecs;
    for (int cm = 0; cm < 16; ++cm) {
        std::vector<bool> vis(D, false);
        int dim_cm = 0;
        for (int i = 0; i < D; ++i) {
            if (vis[i]) continue;
            std::map<int, int64_t> acc;
            for (int g = 0; g < 16; ++g) {
                auto [j, sgn] = h_action[i][g];
                vis[j] = true;
                int chi_val = (__builtin_popcount(g & cm) & 1) ? -1 : 1;
                acc[j] += static_cast<int64_t>(chi_val * sgn);
            }
            std::vector<std::pair<int, int64_t>> nz;
            int64_t g_gcd = 0;
            for (auto& kv : acc) {
                if (kv.second != 0) {
                    nz.push_back(kv);
                    g_gcd = std::gcd(g_gcd, std::abs(kv.second));
                }
            }
            if (!nz.empty()) {
                ++dim_cm;
                if (cm == chi_mask) {
                    for (auto& kv : nz) kv.second /= g_gcd;
                    chi_vecs.push_back(std::move(nz));
                }
            }
        }
        total_sum_dims += dim_cm;
    }
    if (total_sum_dims != D) {
        std::cerr << "FATAL: Z_2^4 direct-sum dimension mismatch: " << total_sum_dims << " != " << D << "\n";
        return 4;
    }

    const int M = static_cast<int>(chi_vecs.size());

    // Precompute binomial table (-2 - u)^L = sum_{d=0}^L (-1)^L C(L, d) 2^{L-d} u^d
    std::array<std::array<int64_t, 9>, 9> neg2_minus_u_pow{};
    for (int L = 0; L <= k; ++L) {
        neg2_minus_u_pow[L].fill(0);
        int64_t sgn = (L % 2 == 0) ? 1 : -1;
        int64_t comb = 1;
        for (int d = 0; d <= L; ++d) {
            if (d > 0) comb = comb * (L - d + 1) / d;
            neg2_minus_u_pow[L][d] = sgn * comb * (1LL << (L - d));
        }
    }

    // 3. Synthesize exact symmetric M x M polynomial block matrix B_chi(u) in Z[u]
    // Using H-equivariance: v_a^T (2^8 H_8^sp) v_b = |supp(v_a)| * c_{a,i0} * sum_{(j,cbj) in v_b} cbj * (2^8 H_8^sp)_{i0, j}
    std::vector<int64_t> poly_block(static_cast<size_t>(M) * M * (k + 1), 0);

    #pragma omp parallel for schedule(dynamic, 2)
    for (int a = 0; a < M; ++a) {
        int i0 = chi_vecs[a][0].first;
        int64_t ca0 = chi_vecs[a][0].second;
        int64_t supp_a = static_cast<int64_t>(chi_vecs[a].size());
        const auto& m_i0 = orbits[i0].members[0].mate;
        int8_t s_i0 = orbits[i0].members[0].sign;

        for (int b = 0; b < M; ++b) {
            std::array<int64_t, 9> cell{};
            cell.fill(0);
            for (const auto& [j, cbj] : chi_vecs[b]) {
                std::array<int64_t, 9> loop_hist{};
                loop_hist.fill(0);
                const auto& mem_j = orbits[j].members;
                for (const auto& mb : mem_j) {
                    int L = count_loops(two_k, m_i0, mb.mate);
                    loop_hist[L] += static_cast<int64_t>(s_i0 * mb.sign);
                }
                int64_t scale = (1LL << k) / static_cast<int64_t>(mem_j.size()); // parity_k = +1 for k=8
                for (int L = 1; L <= k; ++L) {
                    int64_t cnt = loop_hist[L];
                    if (cnt == 0) continue;
                    for (int d = 0; d <= L; ++d) {
                        cell[d] += supp_a * ca0 * cbj * scale * cnt * neg2_minus_u_pow[L][d];
                    }
                }
            }
            size_t off = (static_cast<size_t>(a) * M + b) * (k + 1);
            for (int d = 0; d <= k; ++d) poly_block[off + d] = cell[d];
        }
    }

    // Verify exact symmetry of B_chi(u)
    for (int a = 0; a < M; ++a) {
        for (int b = a + 1; b < M; ++b) {
            size_t off_ab = (static_cast<size_t>(a) * M + b) * (k + 1);
            size_t off_ba = (static_cast<size_t>(b) * M + a) * (k + 1);
            for (int d = 0; d <= k; ++d) {
                if (poly_block[off_ab + d] != poly_block[off_ba + d]) {
                    std::cerr << "FATAL: block asymmetry at chi=" << chi_mask
                              << " (" << a << "," << b << ") deg=" << d << "\n";
                    return 5;
                }
            }
        }
    }

    auto t_synth = std::chrono::steady_clock::now();
    double synth_s = std::chrono::duration<double>(t_synth - t0).count();
    std::cout << "[k8_z2_4] chi=" << chi_mask << " (wt=" << __builtin_popcount(chi_mask)
              << ") M=" << M << "x" << M << " synthesized & symmetry-checked in " << synth_s << "s\n"
              << std::flush;

    // 4. Evaluate exact GMP Bareiss inertia across all 11 critical rational points u = p/q
    struct EvalPt {
        std::string label;
        int p;
        int q;
    };
    const std::vector<EvalPt> pts = {
        {"0", 0, 1}, {"1/2", 1, 2}, {"1", 1, 1}, {"3/2", 3, 2}, {"2", 2, 1},
        {"5/2", 5, 2}, {"3", 3, 1}, {"7/2", 7, 2}, {"4", 4, 1}, {"9/2", 9, 2}, {"5", 5, 1}
    };

    std::vector<std::pair<std::string, Inertia>> results;
    for (const auto& pt : pts) {
        auto tp0 = std::chrono::steady_clock::now();
        // Precompute p^d * q^{8-d}
        std::array<mpz_class, 9> pq_pow;
        for (int d = 0; d <= k; ++d) {
            mpz_class vp(1), vq(1);
            for (int t = 0; t < d; ++t) vp *= pt.p;
            for (int t = 0; t < k - d; ++t) vq *= pt.q;
            pq_pow[d] = vp * vq;
        }
        std::vector<std::vector<mpz_class>> A(M, std::vector<mpz_class>(M));
        #pragma omp parallel for schedule(static)
        for (int a = 0; a < M; ++a) {
            for (int b = 0; b < M; ++b) {
                size_t off = (static_cast<size_t>(a) * M + b) * (k + 1);
                mpz_class val(0);
                for (int d = 0; d <= k; ++d) {
                    int64_t c = poly_block[off + d];
                    if (c != 0) val += mpz_class(static_cast<long>(c)) * pq_pow[d];
                }
                A[a][b] = val;
            }
        }
        Inertia in = exact_gmp_bareiss_inertia(M, A);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - tp0).count();
        std::cout << "  u=" << pt.label << " -> (+" << in.pos << ", -" << in.neg
                  << ", " << in.zero << ") [" << dt << "s]\n" << std::flush;
        results.push_back({pt.label, in});
    }

    double total_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (!out_json.empty()) {
        std::ofstream ofs(out_json);
        ofs << "{\n";
        ofs << "  \"k\": 8,\n";
        ofs << "  \"chi_mask\": " << chi_mask << ",\n";
        ofs << "  \"hamming_weight\": " << __builtin_popcount(chi_mask) << ",\n";
        ofs << "  \"block_dim\": " << M << ",\n";
        ofs << "  \"total_orbits_verified\": " << D << ",\n";
        ofs << "  \"valid_matchings_verified\": " << valid_matchings.size() << ",\n";
        ofs << "  \"exact_symmetry_verified\": true,\n";
        ofs << "  \"exact_gmp_bareiss_zero_remainder\": true,\n";
        ofs << "  \"elapsed_seconds\": " << total_s << ",\n";
        ofs << "  \"inertias\": {\n";
        for (size_t idx = 0; idx < results.size(); ++idx) {
            const auto& [lbl, in] = results[idx];
            ofs << "    \"" << lbl << "\": {\"pos\": " << in.pos
                << ", \"neg\": " << in.neg << ", \"zero\": " << in.zero << "}";
            ofs << (idx + 1 < results.size() ? ",\n" : "\n");
        }
        ofs << "  }\n";
        ofs << "}\n";
        ofs.close();
    }

    std::cout << "[k8_z2_4] PASS chi=" << chi_mask << " total_elapsed=" << total_s << "s\n";
    return 0;
}
