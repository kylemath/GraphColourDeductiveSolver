// Exact GMP Multi-Locked-Vertex Pluhar Greedy Coloring Lower-Bound Prover for Property B (Erdos #901)
// Unconditionally proves m(n) >= M using 100% exact GMP rational (mpq_class) arithmetic (ZERO floating-point decisions!).
// Combines:
//   (1) Schoenheim pair-covering lower bound + Goldberg-Russell random-coloring lower bound
//   (2) Adaptive triple-free L_ij=1 branch-and-prove over global min degree d_1 (arbitrary s <= max_s)
//   (3) Generalized E_out/(w-t) low-degree pigeonhole allowing L_ij >= 1 and L_ijk >= 0 (s = 2, 3, 4)
//   (4) Exact Two-Way Degree Split (Case A / Case B) closing boundary v values (e.g. v=35 for n=6, m=64)
//   (5) Exact fast double pre-check ONLY to choose the best locked-vertex permutation, followed by
//       100% EXACT mpq_class verification of EVERY SINGLE LEAF (< 1)!

#include <iostream>
#include <vector>
#include <array>
#include <map>
#include <algorithm>
#include <numeric>
#include <cstdint>
#include <cmath>
#include <chrono>
#include <fstream>
#include <sstream>
#include <iomanip>
#include <atomic>
#include <gmpxx.h>
#ifdef _OPENMP
#include <omp.h>
#endif

// Precomputed binomial coefficient table in exact mpz_class AND double
struct BinomTable {
    int maxN;
    std::vector<std::vector<mpz_class>> C;
    std::vector<std::vector<double>> Cd;

    BinomTable(int N = 600) : maxN(N), C(N + 1), Cd(N + 1) {
        for (int n = 0; n <= N; ++n) {
            C[n].resize(n + 1);
            Cd[n].resize(n + 1);
            C[n][0] = 1; C[n][n] = 1;
            Cd[n][0] = 1.0; Cd[n][n] = 1.0;
            for (int k = 1; k < n; ++k) {
                C[n][k] = C[n - 1][k - 1] + C[n - 1][k];
                Cd[n][k] = C[n][k].get_d();
            }
        }
    }
    inline const mpz_class& get(int n, int k) const {
        static const mpz_class ZERO(0);
        if (k < 0 || k > n || n < 0) return ZERO;
        return C[n][k];
    }
    inline double getd(int n, int k) const {
        if (k < 0 || k > n || n < 0) return 0.0;
        return Cd[n][k];
    }
};

static BinomTable* g_B = nullptr;

inline int schoenheim_lb(int n, int v) {
    int d = (v - 1 + n - 2) / (n - 1);
    return (v * d + n - 1) / n;
}

inline int random_coloring_lb(int n, int v) {
    int a = v / 2;
    int b = v - a;
    mpz_class den = g_B->get(a, n) + g_B->get(b, n);
    if (den == 0) return 1000000000;
    mpz_class num = g_B->get(v, n);
    mpz_class q = (num + den - 1) / den;
    if (q > 1000000000) return 1000000000;
    return (int)q.get_si();
}

struct ActiveType {
    int mask;
    int cnt;
    int rem_u; // n - popcount(mask)
};

// Fast double evaluation (used ONLY for heuristic permutation ranking & fast pruning when clearly > 1.005)
double eval_s_bound_double(int n, int v, const std::vector<int>& pos,
                           const std::vector<std::pair<int, int>>& l_entries) {
    int s = (int)pos.size();
    int U = v - s;
    std::vector<ActiveType> active;
    active.reserve(l_entries.size());
    for (auto& kv : l_entries) {
        if (kv.second > 0) active.push_back({kv.first, kv.second, n - __builtin_popcount(kv.first)});
    }
    std::vector<int> pos_to_i(v + 1, -1);
    for (int i = 0; i < s; ++i) pos_to_i[pos[i]] = i;

    double total = 0.0;
    std::vector<ActiveType> lt(active.size()), rt(active.size());

    for (int k = 1; k <= v; ++k) {
        int lmask = 0, rmask = 0, nl = 0, nr = 0;
        for (int i = 0; i < s; ++i) {
            if (pos[i] < k) { lmask |= (1 << i); nl++; }
            else if (pos[i] > k) { rmask |= (1 << i); nr++; }
        }
        int li = pos_to_i[k];
        if (li >= 0) {
            int bit_i = 1 << li;
            int L = (k - 1) - nl;
            int R = (v - k) - nr;
            double p1 = 0.0, p2 = 0.0;
            int nlt = 0, nrt = 0;
            for (const auto& t : active) {
                if (!(t.mask & bit_i) || t.rem_u < 0) continue;
                int remA = t.mask ^ bit_i;
                if ((remA & ~lmask) == 0) {
                    lt[nlt++] = t;
                    if (L >= t.rem_u) p1 += (double)t.cnt * g_B->getd(L, t.rem_u) / g_B->getd(U, t.rem_u);
                }
                if ((remA & ~rmask) == 0) {
                    rt[nrt++] = t;
                    if (R >= t.rem_u) p2 += (double)t.cnt * g_B->getd(R, t.rem_u) / g_B->getd(U, t.rem_u);
                }
            }
            double p3 = 0.0;
            for (int a = 0; a < nlt; ++a) {
                int r1 = lt[a].rem_u;
                if (L < r1) continue;
                double f1 = g_B->getd(L, r1) / g_B->getd(U, r1);
                for (int b = 0; b < nrt; ++b) {
                    int r2 = rt[b].rem_u;
                    if (R < r2 || U - r1 < r2) continue;
                    double pairs = (lt[a].mask == rt[b].mask)
                        ? (double)lt[a].cnt * (lt[a].cnt - 1)
                        : (double)lt[a].cnt * rt[b].cnt;
                    if (pairs > 0.0) p3 += pairs * f1 * g_B->getd(R, r2) / g_B->getd(U - r1, r2);
                }
            }
            total += std::min(p1, std::min(p2, p3));
        } else {
            int L = (k - 1) - nl;
            int R = (v - k) - nr;
            double p1 = 0.0, p2 = 0.0;
            int nlt = 0, nrt = 0;
            for (const auto& t : active) {
                if (t.rem_u <= 0) continue;
                if ((t.mask & ~lmask) == 0) {
                    lt[nlt++] = t;
                    if (L >= t.rem_u - 1)
                        p1 += (double)t.cnt * t.rem_u * g_B->getd(L, t.rem_u - 1) / ((double)U * g_B->getd(U - 1, t.rem_u - 1));
                }
                if ((t.mask & ~rmask) == 0) {
                    rt[nrt++] = t;
                    if (R >= t.rem_u - 1)
                        p2 += (double)t.cnt * t.rem_u * g_B->getd(R, t.rem_u - 1) / ((double)U * g_B->getd(U - 1, t.rem_u - 1));
                }
            }
            double p3 = 0.0;
            for (int a = 0; a < nlt; ++a) {
                int r1 = lt[a].rem_u;
                if (L < r1 - 1) continue;
                double f1 = g_B->getd(L, r1 - 1) / ((double)U * g_B->getd(U - 1, r1 - 1));
                for (int b = 0; b < nrt; ++b) {
                    int r2 = rt[b].rem_u;
                    if (R < r2 - 1 || U - r1 < r2 - 1) continue;
                    double pairs = (lt[a].mask == rt[b].mask)
                        ? (double)lt[a].cnt * (lt[a].cnt - 1)
                        : (double)lt[a].cnt * rt[b].cnt;
                    if (pairs > 0.0) p3 += pairs * f1 * g_B->getd(R, r2 - 1) / g_B->getd(U - r1, r2 - 1);
                }
            }
            total += std::min(p1, std::min(p2, p3));
        }
    }
    return total;
}

// 100% EXACT GMP mpq_class evaluation — ZERO FLOATING POINT!
// Returns true iff exact bound < 1, and stores exact rational in out_val.
bool eval_s_bound_exact_lt1(int n, int v, const std::vector<int>& pos,
                            const std::vector<std::pair<int, int>>& l_entries,
                            mpq_class& out_val) {
    int s = (int)pos.size();
    int U = v - s;
    std::vector<ActiveType> active;
    active.reserve(l_entries.size());
    for (auto& kv : l_entries) {
        if (kv.second > 0) active.push_back({kv.first, kv.second, n - __builtin_popcount(kv.first)});
    }
    std::vector<int> pos_to_i(v + 1, -1);
    for (int i = 0; i < s; ++i) pos_to_i[pos[i]] = i;

    mpq_class total(0);
    std::vector<ActiveType> lt(active.size()), rt(active.size());

    for (int k = 1; k <= v; ++k) {
        int lmask = 0, rmask = 0, nl = 0, nr = 0;
        for (int i = 0; i < s; ++i) {
            if (pos[i] < k) { lmask |= (1 << i); nl++; }
            else if (pos[i] > k) { rmask |= (1 << i); nr++; }
        }
        int li = pos_to_i[k];
        if (li >= 0) {
            int bit_i = 1 << li;
            int L = (k - 1) - nl;
            int R = (v - k) - nr;
            mpq_class p1(0), p2(0), p3(0);
            int nlt = 0, nrt = 0;
            for (const auto& t : active) {
                if (!(t.mask & bit_i) || t.rem_u < 0) continue;
                int remA = t.mask ^ bit_i;
                if ((remA & ~lmask) == 0) {
                    lt[nlt++] = t;
                    if (L >= t.rem_u) {
                        mpq_class term(mpz_class(t.cnt) * g_B->get(L, t.rem_u), g_B->get(U, t.rem_u));
                        term.canonicalize();
                        p1 += term;
                    }
                }
                if ((remA & ~rmask) == 0) {
                    rt[nrt++] = t;
                    if (R >= t.rem_u) {
                        mpq_class term(mpz_class(t.cnt) * g_B->get(R, t.rem_u), g_B->get(U, t.rem_u));
                        term.canonicalize();
                        p2 += term;
                    }
                }
            }
            for (int a = 0; a < nlt; ++a) {
                int r1 = lt[a].rem_u;
                if (L < r1) continue;
                for (int b = 0; b < nrt; ++b) {
                    int r2 = rt[b].rem_u;
                    if (R < r2 || U - r1 < r2) continue;
                    long pairs = (lt[a].mask == rt[b].mask)
                        ? (long)lt[a].cnt * (lt[a].cnt - 1)
                        : (long)lt[a].cnt * rt[b].cnt;
                    if (pairs > 0) {
                        mpq_class term(mpz_class(pairs) * g_B->get(L, r1) * g_B->get(R, r2),
                                       g_B->get(U, r1) * g_B->get(U - r1, r2));
                        term.canonicalize();
                        p3 += term;
                    }
                }
            }
            mpq_class mn = p1 < p2 ? p1 : p2;
            if (p3 < mn) mn = p3;
            total += mn;
        } else {
            int L = (k - 1) - nl;
            int R = (v - k) - nr;
            mpq_class p1(0), p2(0), p3(0);
            int nlt = 0, nrt = 0;
            for (const auto& t : active) {
                if (t.rem_u <= 0) continue;
                if ((t.mask & ~lmask) == 0) {
                    lt[nlt++] = t;
                    if (L >= t.rem_u - 1) {
                        mpq_class term(mpz_class((long)t.cnt * t.rem_u) * g_B->get(L, t.rem_u - 1),
                                       mpz_class(U) * g_B->get(U - 1, t.rem_u - 1));
                        term.canonicalize();
                        p1 += term;
                    }
                }
                if ((t.mask & ~rmask) == 0) {
                    rt[nrt++] = t;
                    if (R >= t.rem_u - 1) {
                        mpq_class term(mpz_class((long)t.cnt * t.rem_u) * g_B->get(R, t.rem_u - 1),
                                       mpz_class(U) * g_B->get(U - 1, t.rem_u - 1));
                        term.canonicalize();
                        p2 += term;
                    }
                }
            }
            for (int a = 0; a < nlt; ++a) {
                int r1 = lt[a].rem_u;
                if (L < r1 - 1) continue;
                for (int b = 0; b < nrt; ++b) {
                    int r2 = rt[b].rem_u;
                    if (R < r2 - 1 || U - r1 < r2 - 1) continue;
                    long pairs = (lt[a].mask == rt[b].mask)
                        ? (long)lt[a].cnt * (lt[a].cnt - 1)
                        : (long)lt[a].cnt * rt[b].cnt;
                    if (pairs > 0) {
                        mpq_class term(mpz_class(pairs) * g_B->get(L, r1 - 1) * g_B->get(R, r2 - 1),
                                       mpz_class(U) * g_B->get(U - 1, r1 - 1) * g_B->get(U - r1, r2 - 1));
                        term.canonicalize();
                        p3 += term;
                    }
                }
            }
            mpq_class mn = p1 < p2 ? p1 : p2;
            if (p3 < mn) mn = p3;
            total += mn;
        }
    }
    out_val = total;
    return total < mpq_class(1);
}

inline std::vector<int> centered_positions(int v, int s, int shift = 0) {
    int start = (v - s) / 2 + 1 + shift;
    if (start < 1) start = 1;
    if (start + s - 1 > v) start = v - s + 1;
    std::vector<int> pos(s);
    for (int i = 0; i < s; ++i) pos[i] = start + i;
    return pos;
}

// Build canonical triple-free L_ij=1 l_entries for degrees ordered around center
bool build_triple_free_entries(int m, const std::vector<int>& degs,
                               std::vector<std::pair<int, int>>& out) {
    int s = (int)degs.size();
    std::vector<int> sd = degs;
    std::sort(sd.begin(), sd.end());
    std::vector<int> idx(s);
    std::iota(idx.begin(), idx.end(), 0);
    double mid = (s - 1) * 0.5;
    std::sort(idx.begin(), idx.end(), [&](int a, int b) {
        return std::abs(a - mid) < std::abs(b - mid);
    });
    std::vector<int> ordered(s);
    for (int k = 0; k < s; ++k) ordered[idx[k]] = sd[k];

    out.clear();
    int used = 0;
    for (int i = 0; i < s; ++i) {
        for (int j = i + 1; j < s; ++j) {
            out.push_back({(1 << i) | (1 << j), 1});
            used += 1;
        }
    }
    for (int i = 0; i < s; ++i) {
        int rem = ordered[i] - (s - 1);
        if (rem < 0) return false;
        if (rem > 0) out.push_back({1 << i, rem});
        used += rem;
    }
    if (used > m) return false;
    if (m - used > 0) out.push_back({0, m - used});
    return true;
}

struct ProofStats {
    uint64_t leaves = 0;
    uint64_t exact_checks = 0;
    int max_s = 0;
    double max_p = 0.0;
    std::string method;
};

// Check triple-free degs with exact GMP certification (tries default centered pos + shifted pos if needed)
bool check_triple_free_lt1(int n, int m, int v, const std::vector<int>& degs, ProofStats& st) {
    std::vector<std::pair<int, int>> entries;
    if (!build_triple_free_entries(m, degs, entries)) return false;
    int s = (int)degs.size();
    for (int shift : {0, -1, 1}) {
        auto pos = centered_positions(v, s, shift);
        double dval = eval_s_bound_double(n, v, pos, entries);
        if (dval < 1.0001) {
            mpq_class exact_v;
            st.exact_checks++;
            if (eval_s_bound_exact_lt1(n, v, pos, entries, exact_v)) {
                st.leaves++;
                if (s > st.max_s) st.max_s = s;
                double dv = exact_v.get_d();
                if (dv > st.max_p) st.max_p = dv;
                return true;
            }
        }
        if (shift == 0 && dval > 1.01) break; // shifting by 1 won't bridge > 1%
    }
    return false;
}

// Method B: Exact E_out/(w-t) low-degree pigeonhole allowing L_ij >= 1 and L_ijk >= 0 for s = 2, 3, 4!
// Sound for fixed global minimum degree d1!
bool prove_d1_eout_pigeonhole(int n, int m, int v, int d1, ProofStats& st) {
    long long excess_all = (long long)m * n - (long long)v * d1;
    if (excess_all < 0) return true;
    int d_avg = (m * n) / v;
    long long E_pair = (long long)m * (n * (n - 1) / 2) - (long long)v * (v - 1) / 2;

    // Try degree caps D in [d1 .. d_avg + 3]
    for (int D = d1; D <= d_avg + 3; ++D) {
        int step = D + 1 - d1;
        int w = v - (int)(excess_all / step);
        if (w < 2) continue;

        // Pick x1 of degree d1 (global min).
        long long e1 = (long long)d1 * (n - 1) - (v - 1);
        if (e1 < 0) return true; // impossible pair-covering
        int max_ex12 = (int)(std::min(e1, E_pair) / (w - 1));

        // 1) Try s = 2!
        bool s2_ok = true;
        std::vector<std::pair<int, int>> surv2; // (d2, L12) pairs that did NOT pass at s=2
        for (int d2 = d1; d2 <= D; ++d2) {
            if ((long long)d1 + d2 + (long long)(v - 2) * d1 > (long long)m * n) continue;
            for (int ex12 = 0; ex12 <= max_ex12; ++ex12) {
                int L12 = 1 + ex12;
                int l1 = d1 - L12, l2 = d2 - L12, l0 = m - d1 - d2 + L12;
                if (l1 < 0 || l2 < 0 || l0 < 0) continue;
                std::vector<std::pair<int, int>> ent = {{0, l0}, {1, l1}, {2, l2}, {3, L12}};
                auto pos2 = centered_positions(v, 2);
                double dv = eval_s_bound_double(n, v, pos2, ent);
                bool pass = false;
                if (dv < 1.0001) {
                    mpq_class ev;
                    st.exact_checks++;
                    if (eval_s_bound_exact_lt1(n, v, pos2, ent, ev)) {
                        pass = true;
                        st.leaves++;
                        if (2 > st.max_s) st.max_s = 2;
                        if (ev.get_d() > st.max_p) st.max_p = ev.get_d();
                    }
                }
                if (!pass) {
                    s2_ok = false;
                    surv2.push_back({d2, L12});
                }
            }
        }
        if (s2_ok) return true;

        // 2) Extend surviving (d2, L12) to s = 3 (if w >= 3)!
        if (w < 3) continue;
        bool s3_ok = true;
        auto pos3 = centered_positions(v, 3);
        const int perms3[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
        struct Surv3 { int d2, d3, L12, L13, L23, L123; };
        std::vector<Surv3> surv3;

        for (auto [d2, L12] : surv2) {
            long long e_out1 = (long long)d1 * (n - 1) - (v - 1) - (L12 - 1);
            long long e_out2 = (long long)d2 * (n - 1) - (v - 1) - (L12 - 1);
            if (e_out1 < 0 || e_out2 < 0) continue;
            long long e_out = std::min(e_out1 + e_out2, (E_pair - (L12 - 1)));
            int max_ex3 = (int)(e_out / (w - 2));
            if (max_ex3 > 4) { s3_ok = false; surv3.clear(); break; }

            for (int d3 = d1; d3 <= D; ++d3) {
                if ((long long)d1 + d2 + d3 + (long long)(v - 3) * d1 > (long long)m * n) continue;
                for (int ex13 = 0; ex13 <= max_ex3; ++ex13) {
                    for (int ex23 = 0; ex23 <= max_ex3 - ex13; ++ex23) {
                        int L13 = 1 + ex13, L23 = 1 + ex23;
                        int max_L123 = std::min({L12, L13, L23});
                        for (int L123 = 0; L123 <= max_L123; ++L123) {
                            int l12 = L12 - L123, l13 = L13 - L123, l23 = L23 - L123;
                            int l1 = d1 - l12 - l13 - L123;
                            int l2 = d2 - l12 - l23 - L123;
                            int l3 = d3 - l13 - l23 - L123;
                            int l0 = m - (l1 + l2 + l3 + l12 + l13 + l23 + L123);
                            if (l0 < 0 || l1 < 0 || l2 < 0 || l3 < 0) continue;

                            // Find best permutation of {0,1,2} in pos3
                            int singles[3] = {l1, l2, l3};
                            int pairs[3][3] = {{0, l12, l13}, {l12, 0, l23}, {l13, l23, 0}};
                            double best_dv = 1e9;
                            int best_pi = 0;
                            std::vector<std::pair<int, int>> best_ent;
                            for (int pi = 0; pi < 6; ++pi) {
                                std::vector<std::pair<int, int>> ent;
                                ent.push_back({0, l0});
                                ent.push_back({7, L123});
                                for (int ni = 0; ni < 3; ++ni) ent.push_back({1 << ni, singles[perms3[pi][ni]]});
                                ent.push_back({3, pairs[perms3[pi][0]][perms3[pi][1]]});
                                ent.push_back({5, pairs[perms3[pi][0]][perms3[pi][2]]});
                                ent.push_back({6, pairs[perms3[pi][1]][perms3[pi][2]]});
                                double dv = eval_s_bound_double(n, v, pos3, ent);
                                if (dv < best_dv) { best_dv = dv; best_pi = pi; best_ent = ent; }
                            }
                            bool pass = false;
                            if (best_dv < 1.0001) {
                                mpq_class ev;
                                st.exact_checks++;
                                if (eval_s_bound_exact_lt1(n, v, pos3, best_ent, ev)) {
                                    pass = true;
                                    st.leaves++;
                                    if (3 > st.max_s) st.max_s = 3;
                                    if (ev.get_d() > st.max_p) st.max_p = ev.get_d();
                                }
                            }
                            if (!pass) {
                                s3_ok = false;
                                surv3.push_back({d2, d3, L12, L13, L23, L123});
                            }
                        }
                    }
                }
            }
        }
        if (s3_ok) return true;

        // 3) Extend surviving s=3 cases to s = 4 (when w >= 4 and surv3 is small enough!)
        if (w < 4 || surv3.empty() || surv3.size() > 60) continue;
        bool s4_ok = true;
        auto pos4 = centered_positions(v, 4);
        for (const auto& s3 : surv3) {
            long long e1_rem = (long long)d1 * (n - 1) - (v - 1) - (s3.L12 - 1) - (s3.L13 - 1);
            long long e2_rem = (long long)s3.d2 * (n - 1) - (v - 1) - (s3.L12 - 1) - (s3.L23 - 1);
            long long e3_rem = (long long)s3.d3 * (n - 1) - (v - 1) - (s3.L13 - 1) - (s3.L23 - 1);
            if (e1_rem < 0 || e2_rem < 0 || e3_rem < 0) continue;
            long long e_out = std::min(e1_rem + e2_rem + e3_rem,
                                       (E_pair - (s3.L12 - 1) - (s3.L13 - 1) - (s3.L23 - 1)));
            int max_ex4 = (int)(e_out / (w - 3));
            if (max_ex4 > 2) { s4_ok = false; break; }

            int degs3[3] = {d1, s3.d2, s3.d3};
            int L12 = s3.L12, L13 = s3.L13, L23 = s3.L23, L123 = s3.L123;
            for (int d4 = d1; d4 <= D && s4_ok; ++d4) {
                if ((long long)d1 + s3.d2 + s3.d3 + d4 + (long long)(v - 4) * d1 > (long long)m * n) continue;
                for (int ex14 = 0; ex14 <= max_ex4 && s4_ok; ++ex14) {
                    for (int ex24 = 0; ex24 <= max_ex4 - ex14 && s4_ok; ++ex24) {
                        for (int ex34 = 0; ex34 <= max_ex4 - ex14 - ex24 && s4_ok; ++ex34) {
                            int L14 = 1 + ex14, L24 = 1 + ex24, L34 = 1 + ex34;
                            // Branch over ALL valid triple & quad co-degrees!
                            int max_L1234 = std::min({L123, L14, L24, L34});
                            for (int L1234 = 0; L1234 <= max_L1234 && s4_ok; ++L1234) {
                                int l123 = L123 - L1234;
                                int max_l124 = std::min({L12 - L123, L14 - L1234, L24 - L1234});
                                int max_l134 = std::min({L13 - L123, L14 - L1234, L34 - L1234});
                                int max_l234 = std::min({L23 - L123, L24 - L1234, L34 - L1234});
                                for (int l124 = 0; l124 <= max_l124 && s4_ok; ++l124) {
                                    for (int l134 = 0; l134 <= max_l134 && s4_ok; ++l134) {
                                        for (int l234 = 0; l234 <= max_l234 && s4_ok; ++l234) {
                                            int l12 = L12 - L123 - l124;
                                            int l13 = L13 - L123 - l134;
                                            int l23 = L23 - L123 - l234;
                                            int l14 = L14 - L1234 - l124 - l134;
                                            int l24 = L24 - L1234 - l124 - l234;
                                            int l34 = L34 - L1234 - l134 - l234;
                                            if (l12 < 0 || l13 < 0 || l23 < 0 || l14 < 0 || l24 < 0 || l34 < 0) continue;
                                            int l1 = d1 - (l12 + l13 + l14 + l123 + l124 + l134 + L1234);
                                            int l2 = s3.d2 - (l12 + l23 + l24 + l123 + l124 + l234 + L1234);
                                            int l3 = s3.d3 - (l13 + l23 + l34 + l123 + l134 + l234 + L1234);
                                            int l4 = d4 - (l14 + l24 + l34 + l124 + l134 + l234 + L1234);
                                            if (l1 < 0 || l2 < 0 || l3 < 0 || l4 < 0) continue;
                                            int used = l1 + l2 + l3 + l4 + l12 + l13 + l14 + l23 + l24 + l34
                                                     + l123 + l124 + l134 + l234 + L1234;
                                            int l0 = m - used;
                                            if (l0 < 0) continue;
                                            int raw[16] = {l0, l1, l2, l12, l3, l13, l23, l123,
                                                           l4, l14, l24, l124, l34, l134, l234, L1234};
                                            // Try all 24 permutations of {0,1,2,3} (using fast double to pick best!)
                                            int perm[4] = {0, 1, 2, 3};
                                            double best_dv = 1e9;
                                            std::vector<std::pair<int, int>> best_ent;
                                            do {
                                                std::vector<std::pair<int, int>> ent;
                                                ent.reserve(16);
                                                for (int mask = 0; mask < 16; ++mask) {
                                                    if (raw[mask] == 0) continue;
                                                    int nmask = 0;
                                                    for (int b = 0; b < 4; ++b)
                                                        if ((mask >> b) & 1) nmask |= (1 << perm[b]);
                                                    ent.push_back({nmask, raw[mask]});
                                                }
                                                double dv = eval_s_bound_double(n, v, pos4, ent);
                                                if (dv < best_dv) { best_dv = dv; best_ent = ent; }
                                                if (best_dv < 0.995) break;
                                            } while (std::next_permutation(perm, perm + 4));

                                            bool pass = false;
                                            if (best_dv < 1.0001) {
                                                mpq_class ev;
                                                st.exact_checks++;
                                                if (eval_s_bound_exact_lt1(n, v, pos4, best_ent, ev)) {
                                                    pass = true;
                                                    st.leaves++;
                                                    if (4 > st.max_s) st.max_s = 4;
                                                    if (ev.get_d() > st.max_p) st.max_p = ev.get_d();
                                                }
                                            }
                                            if (!pass) { s4_ok = false; break; }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if (!s4_ok) break;
        }
        if (s4_ok) return true;
    }
    return false;
}

// Method A: Adaptive triple-free branch-and-prove (with Two-Way Case A/B fallback at leaves!)
bool prove_branch_triple_free(int n, int m, int v, std::vector<int>& degs, int max_s, ProofStats& st) {
    if (check_triple_free_lt1(n, m, v, degs, st)) return true;
    int t = (int)degs.size();
    if (t >= max_s) return false;

    int d1 = degs[0];
    long long E_pair = (long long)m * (n * (n - 1) / 2) - (long long)v * (v - 1) / 2;
    long long rep_sum = 0;
    long long sum_degs = 0;
    for (int di : degs) {
        rep_sum += (long long)di * (n - 1) - (v - 1);
        sum_degs += di;
    }
    // Sound tighter bound: |B_rep| <= min(rep_sum, E_pair)!
    long long rep_bound = std::min(rep_sum, E_pair);
    long long bad = rep_bound + (long long)(t * (t - 1) / 2) * (n - 2);
    long long S_min = (v - t) - bad;
    if (S_min <= 0) return false;

    long long rem_excess = (long long)m * n - (long long)v * d1 - (sum_degs - (long long)t * d1);
    if (rem_excess < 0) return true; // vacuous!

    int D_next = d1 + (int)(rem_excess / S_min);
    for (int d_next = D_next; d_next >= d1; --d_next) {
        if (sum_degs + d_next + (long long)(v - t - 1) * d1 > (long long)m * n) continue;
        degs.push_back(d_next);
        bool ok = prove_branch_triple_free(n, m, v, degs, max_s, st);
        degs.pop_back();
        if (!ok) return false;
    }
    return true;
}

// Method C: Exact Two-Way Degree Split (Case A / Case B) on B_1 = {y != x_1 : L_{x_1,y} >= 2} and S_1 = {y != x_1 : L_{x_1,y} = 1}!
// Closes tight boundary cases like (n=6, m=64, v=35, d1=9) and pushes n=6..12 even higher!
bool prove_d1_caseAB_split(int n, int m, int v, int d1, int max_s, ProofStats& st) {
    long long excess_all = (long long)m * n - (long long)v * d1;
    if (excess_all < 0) return true;
    long long e1 = (long long)d1 * (n - 1) - (v - 1);
    if (e1 < 0) return true;
    long long E_pair = (long long)m * (n * (n - 1) / 2) - (long long)v * (v - 1) / 2;
    long long b_max = std::min(e1, E_pair);
    if (b_max >= v - 1) return false;
    int d_avg = (m * n) / v;

    // Try split cutoffs D_star in [d1 .. d_avg + 2]
    for (int D_star = d1; D_star <= d_avg + 2; ++D_star) {
        // Case A: min_{y in S_1} d(y) <= D_star -> pick x_2 in S_1 (L12 = 1) with d2 in [d1 .. D_star]
        bool caseA_ok = true;
        for (int d2 = D_star; d2 >= d1; --d2) {
            if ((long long)d1 + d2 + (long long)(v - 2) * d1 > (long long)m * n) continue;
            std::vector<int> degs = {d1, d2};
            if (!prove_branch_triple_free(n, m, v, degs, max_s, st)) {
                caseA_ok = false;
                break;
            }
        }
        if (!caseA_ok) continue;

        // Case B: ALL vertices in S_1 (size v - 1 - b) have degree >= D_star + 1!
        // Check EVERY possible integer b = |B_1| in [0 .. b_max]!
        bool caseB_ok = true;
        auto pos2 = centered_positions(v, 2);
        auto pos3 = centered_positions(v, 3);
        const int perms3[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};

        for (long long b = 0; b <= b_max && caseB_ok; ++b) {
            long long s1_sz = (v - 1) - b;
            long long R_B = excess_all - s1_sz * (long long)(D_star + 1 - d1);
            if (R_B < 0) continue; // Impossible value of b!
            if (b == 0) { caseB_ok = false; break; } // No vertices in B_1 to pick from

            // Inside B_1 (size b), sum_{y in B_1} (d(y) - d1) <= R_B and sum_{y in B_1} (L_{x1,y} - 2) <= e1 - b!
            bool b_closed = false;
            for (int DB = d1; DB <= D_star && !b_closed; ++DB) {
                long long wB = b - (R_B / (DB + 1 - d1));
                if (wB < 1) continue;
                int max_L12 = 2 + (int)((e1 - b) / wB);
                // Try s = 2: pick x2 in W_B <= B_1 with d2 in [d1..DB] and L12 in [2..max_L12]!
                bool s2_ok = true;
                std::vector<std::pair<int, int>> surv2;
                for (int d2 = d1; d2 <= DB; ++d2) {
                    for (int L12 = 2; L12 <= max_L12; ++L12) {
                        int l1 = d1 - L12, l2 = d2 - L12, l0 = m - d1 - d2 + L12;
                        if (l1 < 0 || l2 < 0 || l0 < 0) continue;
                        std::vector<std::pair<int, int>> ent = {{0, l0}, {1, l1}, {2, l2}, {3, L12}};
                        double dv = eval_s_bound_double(n, v, pos2, ent);
                        bool pass = false;
                        if (dv < 1.0001) {
                            mpq_class ev;
                            st.exact_checks++;
                            if (eval_s_bound_exact_lt1(n, v, pos2, ent, ev)) {
                                pass = true;
                                st.leaves++;
                                if (2 > st.max_s) st.max_s = 2;
                                if (ev.get_d() > st.max_p) st.max_p = ev.get_d();
                            }
                        }
                        if (!pass) { s2_ok = false; surv2.push_back({d2, L12}); }
                    }
                }
                if (s2_ok) { b_closed = true; break; }

                // Try s = 3 inside W_B (if wB >= 2): pick x3 in W_B \ {x2}!
                if (wB < 2) continue;
                bool s3_ok = true;
                for (auto [d2, L12] : surv2) {
                    long long e1_rem = (e1 - b) - (L12 - 2); // sum_{y in B_1\{x2}} (L_{x1,y} - 2)
                    long long e2_rem = (long long)d2 * (n - 1) - (v - 1) - (L12 - 1); // sum_{y != x1,x2} (L_{x2,y} - 1)
                    if (e1_rem < 0 || e2_rem < 0) continue;
                    // For y in W_B \ {x2} (size wB - 1): L_{13} >= 2, L_{23} >= 1,
                    // sum (L_{13} - 2) + (L_{23} - 1) <= e1_rem + e2_rem!
                    int max_ex3 = (int)((e1_rem + e2_rem) / (wB - 1));
                    if (max_ex3 > 4) { s3_ok = false; break; }
                    for (int d3 = d1; d3 <= DB && s3_ok; ++d3) {
                        for (int ex13 = 0; ex13 <= max_ex3 && s3_ok; ++ex13) {
                            for (int ex23 = 0; ex23 <= max_ex3 - ex13 && s3_ok; ++ex23) {
                                int L13 = 2 + ex13, L23 = 1 + ex23;
                                int max_L123 = std::min({L12, L13, L23});
                                for (int L123 = 0; L123 <= max_L123 && s3_ok; ++L123) {
                                    int l12 = L12 - L123, l13 = L13 - L123, l23 = L23 - L123;
                                    int l1 = d1 - l12 - l13 - L123;
                                    int l2 = d2 - l12 - l23 - L123;
                                    int l3 = d3 - l13 - l23 - L123;
                                    int l0 = m - (l1 + l2 + l3 + l12 + l13 + l23 + L123);
                                    if (l0 < 0 || l1 < 0 || l2 < 0 || l3 < 0) continue;
                                    int singles[3] = {l1, l2, l3};
                                    int pairs[3][3] = {{0, l12, l13}, {l12, 0, l23}, {l13, l23, 0}};
                                    double best_dv = 1e9;
                                    std::vector<std::pair<int, int>> best_ent;
                                    for (int pi = 0; pi < 6; ++pi) {
                                        std::vector<std::pair<int, int>> ent;
                                        ent.push_back({0, l0}); ent.push_back({7, L123});
                                        for (int ni = 0; ni < 3; ++ni) ent.push_back({1 << ni, singles[perms3[pi][ni]]});
                                        ent.push_back({3, pairs[perms3[pi][0]][perms3[pi][1]]});
                                        ent.push_back({5, pairs[perms3[pi][0]][perms3[pi][2]]});
                                        ent.push_back({6, pairs[perms3[pi][1]][perms3[pi][2]]});
                                        double dv = eval_s_bound_double(n, v, pos3, ent);
                                        if (dv < best_dv) { best_dv = dv; best_ent = ent; }
                                    }
                                    bool pass = false;
                                    if (best_dv < 1.0001) {
                                        mpq_class ev;
                                        st.exact_checks++;
                                        if (eval_s_bound_exact_lt1(n, v, pos3, best_ent, ev)) {
                                            pass = true;
                                            st.leaves++;
                                            if (3 > st.max_s) st.max_s = 3;
                                            if (ev.get_d() > st.max_p) st.max_p = ev.get_d();
                                        }
                                    }
                                    if (!pass) { s3_ok = false; break; }
                                }
                            }
                        }
                    }
                }
                if (s3_ok) { b_closed = true; break; }
            }
            if (!b_closed) caseB_ok = false;
        }
        if (caseB_ok) return true;
    }
    return false;
}

// Method D: Exact Sorted-Degree d_(2) Branching!
// When global min degree d1 = d_(1) is strictly below average, branching on d2_star = min_{y != x1} d(y)
// eliminates fake degree excess (v-1)*(d2_star - d1) on V \ {x1}!
// 100% sound: every y in V \ {x1} has d(y) >= d2_star, and sum_{y != x1} (d(y) - d2_star) = (m*n - d1) - (v-1)*d2_star.
bool prove_branch_triple_free_with_floor(int n, int m, int v, std::vector<int>& degs,
                                         int d_floor, int max_s, ProofStats& st) {
    if (check_triple_free_lt1(n, m, v, degs, st)) return true;
    int t = (int)degs.size();
    if (t >= max_s) return false;

    int d1 = degs[0];
    long long E_pair = (long long)m * (n * (n - 1) / 2) - (long long)v * (v - 1) / 2;
    long long rep_sum = 0;
    long long sum_degs = 0;
    for (int di : degs) {
        rep_sum += (long long)di * (n - 1) - (v - 1);
        sum_degs += di;
    }
    long long rep_bound = std::min(rep_sum, E_pair);
    long long bad = rep_bound + (long long)(t * (t - 1) / 2) * (n - 2);
    long long S_min = (v - t) - bad;
    if (S_min <= 0) return false;

    // Every remaining vertex in V \ {x1..xt} has degree >= d_floor!
    long long rem_excess = (long long)m * n - sum_degs - (long long)(v - t) * d_floor;
    if (rem_excess < 0) return true; // vacuous!

    int D_next = d_floor + (int)(rem_excess / S_min);
    for (int d_next = D_next; d_next >= d_floor; --d_next) {
        if (sum_degs + d_next + (long long)(v - t - 1) * d_floor > (long long)m * n) continue;
        degs.push_back(d_next);
        bool ok = prove_branch_triple_free_with_floor(n, m, v, degs, d_floor, max_s, st);
        degs.pop_back();
        if (!ok) return false;
    }
    return true;
}

bool prove_d1_sorted_d2(int n, int m, int v, int d1, int max_s, ProofStats& st) {
    long long rem_sum = (long long)m * n - d1;
    int d2_max = (int)(rem_sum / (v - 1));
    long long e1 = (long long)d1 * (n - 1) - (v - 1);
    if (e1 < 0) return true;
    long long E_pair = (long long)m * (n * (n - 1) / 2) - (long long)v * (v - 1) / 2;
    const int perms3[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    auto pos2 = centered_positions(v, 2);
    auto pos3 = centered_positions(v, 3);

    // Branch EXHAUSTIVELY over d2_star = min_{y != x1} d(y) in [d1 .. d2_max]!
    for (int d2s = d2_max; d2s >= d1; --d2s) {
        // First try triple-free recursion with floor d2s on V \ {x1}!
        std::vector<int> degs = {d1};
        if (prove_branch_triple_free_with_floor(n, m, v, degs, d2s, max_s, st)) continue;

        // Next try E_out/(w2 - ...) pigeonhole on W2 = {y != x1 : d2s <= d(y) <= D}!
        long long E2 = rem_sum - (long long)(v - 1) * d2s;
        if (E2 < 0) continue;
        bool d2s_ok = false;
        for (int D = d2s; D <= d2_max + 2 && !d2s_ok; ++D) {
            int w2 = (v - 1) - (int)(E2 / (D + 1 - d2s));
            if (w2 < 1) continue;
            int max_ex12 = (int)(std::min(e1, E_pair) / w2);

            // s = 2: pick x2 in W2 (d2 in [d2s..D], L12 in [1..1+max_ex12])
            bool s2_ok = true;
            std::vector<std::pair<int, int>> surv2;
            for (int d2 = d2s; d2 <= D; ++d2) {
                if ((long long)d1 + d2 + (long long)(v - 2) * d2s > (long long)m * n) continue;
                for (int ex12 = 0; ex12 <= max_ex12; ++ex12) {
                    int L12 = 1 + ex12;
                    int l1 = d1 - L12, l2 = d2 - L12, l0 = m - d1 - d2 + L12;
                    if (l1 < 0 || l2 < 0 || l0 < 0) continue;
                    std::vector<std::pair<int, int>> ent = {{0, l0}, {1, l1}, {2, l2}, {3, L12}};
                    double dv = eval_s_bound_double(n, v, pos2, ent);
                    bool pass = false;
                    if (dv < 1.0001) {
                        mpq_class ev;
                        st.exact_checks++;
                        if (eval_s_bound_exact_lt1(n, v, pos2, ent, ev)) {
                            pass = true; st.leaves++;
                            if (2 > st.max_s) st.max_s = 2;
                            if (ev.get_d() > st.max_p) st.max_p = ev.get_d();
                        }
                    }
                    if (!pass) { s2_ok = false; surv2.push_back({d2, L12}); }
                }
            }
            if (s2_ok) { d2s_ok = true; break; }

            // s = 3: pick x3 in W2 \ {x2} (size w2 - 1)
            if (w2 < 2) continue;
            bool s3_ok = true;
            for (auto [d2, L12] : surv2) {
                long long e1_rem = e1 - (L12 - 1);
                long long e2_rem = (long long)d2 * (n - 1) - (v - 1) - (L12 - 1);
                if (e1_rem < 0 || e2_rem < 0) continue;
                long long e_out = std::min(e1_rem + e2_rem, (E_pair - (L12 - 1)));
                int max_ex3 = (int)(e_out / (w2 - 1));
                if (max_ex3 > 4) { s3_ok = false; break; }
                for (int d3 = d2s; d3 <= D && s3_ok; ++d3) {
                    if ((long long)d1 + d2 + d3 + (long long)(v - 3) * d2s > (long long)m * n) continue;
                    for (int ex13 = 0; ex13 <= max_ex3 && s3_ok; ++ex13) {
                        for (int ex23 = 0; ex23 <= max_ex3 - ex13 && s3_ok; ++ex23) {
                            int L13 = 1 + ex13, L23 = 1 + ex23;
                            int max_L123 = std::min({L12, L13, L23});
                            for (int L123 = 0; L123 <= max_L123 && s3_ok; ++L123) {
                                int l12 = L12 - L123, l13 = L13 - L123, l23 = L23 - L123;
                                int l1 = d1 - l12 - l13 - L123;
                                int l2 = d2 - l12 - l23 - L123;
                                int l3 = d3 - l13 - l23 - L123;
                                int l0 = m - (l1 + l2 + l3 + l12 + l13 + l23 + L123);
                                if (l0 < 0 || l1 < 0 || l2 < 0 || l3 < 0) continue;
                                int singles[3] = {l1, l2, l3};
                                int pairs[3][3] = {{0, l12, l13}, {l12, 0, l23}, {l13, l23, 0}};
                                double best_dv = 1e9;
                                std::vector<std::pair<int, int>> best_ent;
                                for (int pi = 0; pi < 6; ++pi) {
                                    std::vector<std::pair<int, int>> ent;
                                    ent.push_back({0, l0}); ent.push_back({7, L123});
                                    for (int ni = 0; ni < 3; ++ni) ent.push_back({1 << ni, singles[perms3[pi][ni]]});
                                    ent.push_back({3, pairs[perms3[pi][0]][perms3[pi][1]]});
                                    ent.push_back({5, pairs[perms3[pi][0]][perms3[pi][2]]});
                                    ent.push_back({6, pairs[perms3[pi][1]][perms3[pi][2]]});
                                    double dv = eval_s_bound_double(n, v, pos3, ent);
                                    if (dv < best_dv) { best_dv = dv; best_ent = ent; }
                                }
                                bool pass = false;
                                if (best_dv < 1.0001) {
                                    mpq_class ev;
                                    st.exact_checks++;
                                    if (eval_s_bound_exact_lt1(n, v, pos3, best_ent, ev)) {
                                        pass = true; st.leaves++;
                                        if (3 > st.max_s) st.max_s = 3;
                                        if (ev.get_d() > st.max_p) st.max_p = ev.get_d();
                                    }
                                }
                                if (!pass) { s3_ok = false; break; }
                            }
                        }
                    }
                }
            }
            if (s3_ok) { d2s_ok = true; break; }
        }
        if (!d2s_ok) return false;
    }
    return true;
}

bool prove_v_exact(int n, int m, int v, int max_s, ProofStats& st, std::string& fail_msg) {
    int d_min = (v - 1 + n - 2) / (n - 1);
    int d_max = (m * n) / v;
    for (int d1 = d_max; d1 >= d_min; --d1) {
        // First try Method A (super fast when S_min > 0!)
        std::vector<int> degs = {d1};
        if (prove_branch_triple_free(n, m, v, degs, max_s, st)) continue;
        // Second try Method B (Exact E_out/(w-t) pigeonhole allowing L_ij >= 1 and L_ijk >= 0 up to s=4!)
        if (prove_d1_eout_pigeonhole(n, m, v, d1, st)) continue;
        // Third try Method C (Exact Two-Way Case A/B Split on B_1 vs S_1!)
        if (prove_d1_caseAB_split(n, m, v, d1, max_s, st)) continue;
        // Fourth try Method D (Exact Sorted-Degree d_(2) Branching removing fake excess when d1 < d_avg!)
        if (prove_d1_sorted_d2(n, m, v, d1, max_s, st)) continue;
        std::ostringstream oss;
        oss << "v=" << v << " d1=" << d1 << " (d_min=" << d_min << ", d_max=" << d_max << ")";
        fail_msg = oss.str();
        return false;
    }
    return true;
}

int main(int argc, char** argv) {
    int n = 7;
    int m_start = 128;
    int m_end = 150;
    int max_s = 6;
    int threads = 8;
    std::string out_json = "";

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "-n" && i + 1 < argc) n = std::stoi(argv[++i]);
        else if (a == "--m-start" && i + 1 < argc) m_start = std::stoi(argv[++i]);
        else if (a == "--m-end" && i + 1 < argc) m_end = std::stoi(argv[++i]);
        else if (a == "--max-s" && i + 1 < argc) max_s = std::stoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = std::stoi(argv[++i]);
        else if (a == "--out" && i + 1 < argc) out_json = argv[++i];
    }

    // Find max possible v from Schoenheim bound for m_end (start at 2*n - 1 per Blind Referee audit!)
    int v_cap = std::max(1, 2 * n - 1);
    while (schoenheim_lb(n, v_cap) <= m_end) v_cap++;
    g_B = new BinomTable(v_cap + 20);

    std::cout << "=== Exact GMP Property B Lower Bound Prover: n=" << n
              << " m=[" << m_start << ".." << m_end << "] max_s=" << max_s
              << " threads=" << threads << " (v_cap=" << v_cap << ") ===\n" << std::flush;

    int best_proved = 0;
    bool proved_any = false;
    std::string last_fail = "";
    uint64_t best_leaves = 0, best_exact = 0;
    int best_max_s = 0, best_v_cnt = 0;
    double best_max_p = 0.0, best_dt = 0.0;

    for (int m = m_start; m <= m_end; ++m) {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<int> active_vs;
        for (int v = std::max(1, 2 * n - 1); ; ++v) {
            if (schoenheim_lb(n, v) > m) break;
            if (random_coloring_lb(n, v) > m) continue;
            active_vs.push_back(v);
        }
        // Check from hardest ends first (reverse + interleaved) in parallel with early stop!
        std::atomic<bool> failed(false);
        std::string fail_msg;
        uint64_t tot_leaves = 0, tot_exact = 0;
        int tot_max_s = 0;
        double tot_max_p = 0.0;

#ifdef _OPENMP
        omp_set_num_threads(threads);
#pragma omp parallel for schedule(dynamic, 1)
#endif
        for (int idx = (int)active_vs.size() - 1; idx >= 0; --idx) {
            if (failed.load()) continue;
            int v = active_vs[idx];
            ProofStats st;
            std::string fmsg;
            bool ok = prove_v_exact(n, m, v, max_s, st, fmsg);
#pragma omp critical
            {
                if (!ok) {
                    if (!failed.load()) fail_msg = fmsg;
                    failed.store(true);
                } else {
                    tot_leaves += st.leaves;
                    tot_exact += st.exact_checks;
                    if (st.max_s > tot_max_s) tot_max_s = st.max_s;
                    if (st.max_p > tot_max_p) tot_max_p = st.max_p;
                }
            }
        }

        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (!failed.load()) {
            best_proved = m + 1;
            proved_any = true;
            best_leaves = tot_leaves;
            best_exact = tot_exact;
            best_max_s = tot_max_s;
            best_max_p = tot_max_p;
            best_v_cnt = (int)active_vs.size();
            best_dt = dt;
            std::cout << "  PROVED m(" << n << ") >= " << (m + 1)
                      << " [v_active=" << active_vs.size()
                      << " (" << (active_vs.empty() ? 0 : active_vs.front()) << ".." << (active_vs.empty() ? 0 : active_vs.back()) << ")"
                      << ", leaves=" << tot_leaves << ", gmp_checks=" << tot_exact
                      << ", max_s=" << tot_max_s << ", max_p=" << std::fixed << std::setprecision(6) << tot_max_p
                      << ", t=" << std::setprecision(2) << dt << "s]\n" << std::flush;
        } else {
            last_fail = fail_msg;
            std::cout << "  STOPPED at m=" << m << " (" << fail_msg << ", t=" << std::fixed << std::setprecision(2) << dt << "s)\n" << std::flush;
            break;
        }
    }

    if (!out_json.empty()) {
        std::ofstream ofs(out_json);
        ofs << "{\n"
            << "  \"n\": " << n << ",\n"
            << "  \"proved_any\": " << (proved_any ? "true" : "false") << ",\n"
            << "  \"proved_lower_bound\": " << best_proved << ",\n"
            << "  \"active_v_count\": " << best_v_cnt << ",\n"
            << "  \"exact_gmp_leaves\": " << best_leaves << ",\n"
            << "  \"exact_gmp_checks\": " << best_exact << ",\n"
            << "  \"max_locked_s\": " << best_max_s << ",\n"
            << "  \"max_leaf_prob_approx\": " << std::setprecision(10) << best_max_p << ",\n"
            << "  \"wall_seconds\": " << std::setprecision(4) << best_dt << ",\n"
            << "  \"first_unproved_case\": \"" << last_fail << "\"\n"
            << "}\n";
    }
    delete g_B;
    return 0;
}
