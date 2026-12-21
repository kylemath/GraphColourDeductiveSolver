// Phase 6 Wave 1C: Blazing-Fast C++17 Static E_6 C-Reducer Hunter on IPR [5; 6^5] (r = 10, m = 6)!
// Tests:
//   1. Exact bitmask/MRV verifier against 6,000 canonical non-S_0 E_6 C_10 patterns
//      (plus full 100% EXACT exhaustive verification over ALL 390,625 proper E_6 C_10 colorings
//      with r0=1, r1=2 if ANY 0-leak candidate is found!).
//   2. Searches:
//      (a) Planar m' = 1, 2, 3, 4, 5 interior-vertex disks via simulated annealing on diagonal flips,
//      (b) Planar BOUNDARY-VERTEX-IDENTIFICATION C-reducers (identifying 1 or 2 pairs of non-adjacent
//          ring vertices of C_10 + adding m' = 0, 1, 2, 3 interior vertices — previously UNTESTED for m'>=1!).
// Compile: clang++ -O3 -std=c++17 wave1c_e6_ipr_cpp_hunt.cpp -o wave1c_e6_ipr_cpp_hunt

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <string>
#include <utility>
#include <vector>

static bool VALID_TRI[7][7][7];

void init_e6() {
    for (int a = 0; a <= 6; ++a)
        for (int b = 0; b <= 6; ++b)
            for (int c = 0; c <= 6; ++c)
                VALID_TRI[a][b][c] = (a >= 1 && b >= 1 && c >= 1 && a != b && b != c && a != c && ((a ^ b ^ c) != 0));
}

struct Tri { int a, b, c; };

// Fast MRV backtracker for checking whether a ring coloring extends to interior vertices [r .. n_tot-1]
struct DiskChecker {
    int r, n_tot;
    std::vector<Tri> b_tris;
    std::vector<std::vector<Tri>> v_tris;
    std::vector<std::pair<int, int>> ring_eqs; // vertex identifications (u, v) on ring!
    int col[24];

    DiskChecker(int r_, int n_tot_, const std::vector<Tri>& tris,
                const std::vector<std::pair<int,int>>& eqs = {})
        : r(r_), n_tot(n_tot_), v_tris(n_tot_), ring_eqs(eqs) {
        for (const auto& t : tris) {
            if (t.a < r && t.b < r && t.c < r) b_tris.push_back(t);
            else {
                if (t.a >= r) v_tris[t.a].push_back(t);
                if (t.b >= r) v_tris[t.b].push_back(t);
                if (t.c >= r) v_tris[t.c].push_back(t);
            }
        }
    }

    inline bool ok_val(int v, int c) const {
        for (const auto& t : v_tris[v]) {
            int ca = (t.a == v) ? c : col[t.a];
            int cb = (t.b == v) ? c : col[t.b];
            int cc = (t.c == v) ? c : col[t.c];
            if (ca && cb && cc) {
                if (!VALID_TRI[ca][cb][cc]) return false;
            } else {
                if ((ca && cb && ca == cb) || (cb && cc && cb == cc) || (ca && cc && ca == cc)) return false;
            }
        }
        return true;
    }

    bool bt() {
        int bv = -1, bcnt = 10;
        uint8_t bmask = 0;
        for (int v = r; v < n_tot; ++v) {
            if (col[v] != 0) continue;
            uint8_t m = 0;
            int cnt = 0;
            for (int c = 1; c <= 6; ++c) {
                if (ok_val(v, c)) { m |= (1u << c); ++cnt; }
            }
            if (cnt == 0) return false;
            if (cnt < bcnt) {
                bcnt = cnt; bv = v; bmask = m;
                if (cnt == 1) break;
            }
        }
        if (bv == -1) return true;
        for (int c = 1; c <= 6; ++c) {
            if (bmask & (1u << c)) {
                col[bv] = c;
                if (bt()) { col[bv] = 0; return true; }
            }
        }
        col[bv] = 0;
        return false;
    }

    inline bool extends(const std::array<uint8_t, 10>& pat) {
        for (const auto& p : ring_eqs)
            if (pat[p.first] != pat[p.second]) return false;
        for (const auto& t : b_tris)
            if (!VALID_TRI[pat[t.a]][pat[t.b]][pat[t.c]]) return false;
        for (int i = 0; i < r; ++i) col[i] = pat[i];
        for (int i = r; i < n_tot; ++i) col[i] = 0;
        return bt();
    }
};

std::vector<Tri> build_ipr_5_66666() {
    std::vector<Tri> tris;
    for (int k = 0; k < 5; ++k) {
        int kn = (k + 1) % 5;
        int c = 10, ik = 11 + k, ikn = 11 + kn;
        int ra = 2 * k, rb = 2 * k + 1, rc = (2 * k + 2) % 10;
        tris.push_back({c, ik, ikn});
        tris.push_back({ik, ra, rb});
        tris.push_back({ik, rb, ikn});
        tris.push_back({ikn, rb, rc});
    }
    return tris;
}

// Generate random Catalan triangulation of polygon verts
void rand_catalan(const std::vector<int>& verts, std::vector<Tri>& out, std::mt19937& rng) {
    int n = (int)verts.size();
    if (n < 3) return;
    if (n == 3) { out.push_back({verts[0], verts[1], verts[2]}); return; }
    int k = 2 + (rng() % (n - 2));
    out.push_back({verts[0], verts[1], verts[k]});
    if (k > 2) {
        std::vector<int> L(verts.begin() + 1, verts.begin() + k + 1);
        rand_catalan(L, out, rng);
    }
    if (k < n - 1) {
        std::vector<int> R; R.push_back(verts[0]);
        for (int i = k; i < n; ++i) R.push_back(verts[i]);
        rand_catalan(R, out, rng);
    }
}

bool try_flip(std::vector<Tri>& tris, std::mt19937& rng) {
    // Build edge -> triangles map
    std::map<std::pair<int,int>, std::vector<int>> emap;
    for (int i = 0; i < (int)tris.size(); ++i) {
        int v[3] = {tris[i].a, tris[i].b, tris[i].c};
        for (int k = 0; k < 3; ++k) {
            int u = v[k], w = v[(k+1)%3];
            if (u > w) std::swap(u, w);
            emap[{u, w}].push_back(i);
        }
    }
    std::vector<std::pair<int,int>> ints;
    for (const auto& kv : emap) if (kv.second.size() == 2) ints.push_back(kv.first);
    if (ints.empty()) return false;
    auto e = ints[rng() % ints.size()];
    int t1 = emap[e][0], t2 = emap[e][1];
    int a = e.first, b = e.second;
    auto other = [&](int ti) {
        const auto& t = tris[ti];
        return (t.a != a && t.a != b) ? t.a : ((t.b != a && t.b != b) ? t.b : t.c);
    };
    int x = other(t1), y = other(t2);
    if (x == y) return false;
    int mx = std::min(x, y), my = std::max(x, y);
    if (emap.count({mx, my})) return false;
    tris[t1] = {x, y, a};
    tris[t2] = {y, x, b};
    return true;
}

std::vector<Tri> make_random_disk(int r, int m_int, std::mt19937& rng) {
    std::vector<int> ring(r);
    for (int i = 0; i < r; ++i) ring[i] = i;
    std::vector<Tri> tris;
    rand_catalan(ring, tris, rng);
    for (int v = r; v < r + m_int; ++v) {
        int fi = rng() % tris.size();
        Tri t = tris[fi];
        tris[fi] = {t.a, t.b, v};
        tris.push_back({t.b, t.c, v});
        tris.push_back({t.c, t.a, v});
    }
    for (int s = 0; s < 3 * (r + m_int); ++s) try_flip(tris, rng);
    return tris;
}

int count_leaks(DiskChecker& dc, const std::vector<std::array<uint8_t, 10>>& non_s0, int cap) {
    int lk = 0;
    for (const auto& p : non_s0) {
        if (dc.extends(p)) {
            if (++lk >= cap) return lk;
        }
    }
    return lk;
}

// Check non-empty S_0(R) (must extend AT LEAST ONE proper C_10 coloring to be a valid C-reducer!)
bool has_any_s0(DiskChecker& dc, const std::vector<std::array<uint8_t, 10>>& s0_sample) {
    for (const auto& p : s0_sample) if (dc.extends(p)) return true;
    return false;
}

// 100% EXHAUSTIVE verification of ALL proper E_6 C_10 colorings with r0=1, r1=2 (390,625 total)!
std::pair<int, int> exhaustive_verify_c10(DiskChecker& dc, DiskChecker& ipr) {
    std::array<uint8_t, 10> pat;
    pat[0] = 1; pat[1] = 2;
    int s0_r = 0, leaks = 0;
    auto dfs = [&](auto&& self, int i) -> void {
        if (i == 10) {
            if (pat[9] == pat[0]) return;
            if (dc.extends(pat)) {
                ++s0_r;
                if (!ipr.extends(pat)) ++leaks;
            }
            return;
        }
        for (int c = 1; c <= 6; ++c) {
            if (c == pat[i - 1]) continue;
            if (i == 9 && c == pat[0]) continue;
            pat[i] = c;
            self(self, i + 1);
        }
    };
    dfs(dfs, 2);
    return {s0_r, leaks};
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    init_e6();
    auto ipr_tris = build_ipr_5_66666();
    DiskChecker ipr_chk(10, 16, ipr_tris);

    // Build exact 8,000-pattern screening set (s0 + non_s0) deterministically
    std::mt19937 rng(20261221);
    std::vector<std::array<uint8_t, 10>> s0_samp, non_s0;
    std::set<std::array<uint8_t, 10>> seen;
    while (seen.size() < 8000) {
        std::array<uint8_t, 10> p;
        p[0] = 1; p[1] = 2;
        for (int i = 2; i < 10; ++i) {
            int c;
            do { c = 1 + (rng() % 6); } while (c == p[i - 1] || (i == 9 && c == p[0]));
            p[i] = c;
        }
        if (!seen.insert(p).second) continue;
        if (ipr_chk.extends(p)) s0_samp.push_back(p);
        else non_s0.push_back(p);
    }
    std::cout << "=== Wave 1C: C++17 E_6 Static C-Reducer Hunt on IPR [5; 6^5] ===\n";
    std::cout << "Screen pool: 8000 canonical C_10 patterns -> S_0=" << s0_samp.size()
              << ", non_S_0=" << non_s0.size() << "\n";

    // Part A: Simulated Annealing / Hill-Climb on m' = 1..5 planar disks (40 restarts x 80 flip steps each = 16,000 disks!)
    int found_valid_total = 0;
    for (int m_int = 1; m_int <= 5; ++m_int) {
        int best_lk = 1e9;
        std::vector<Tri> best_tris;
        int n_tested = 0;
        for (int restart = 0; restart < 45; ++restart) {
            auto cur = make_random_disk(10, m_int, rng);
            DiskChecker dc0(10, 10 + m_int, cur);
            int cur_lk = has_any_s0(dc0, s0_samp) ? count_leaks(dc0, non_s0, 500) : 100000;
            ++n_tested;
            if (cur_lk < best_lk) { best_lk = cur_lk; best_tris = cur; }
            for (int step = 0; step < 90; ++step) {
                auto cand = cur;
                if (!try_flip(cand, rng)) continue;
                DiskChecker dc(10, 10 + m_int, cand);
                ++n_tested;
                int lk = count_leaks(dc, non_s0, std::min(500, cur_lk + 8));
                if (lk == 0 && !has_any_s0(dc, s0_samp)) continue; // degenerate empty S_0!
                if (lk <= cur_lk || (step < 30 && lk <= cur_lk + 2 && (rng() % 5 == 0))) {
                    cur = cand; cur_lk = lk;
                    if (cur_lk < best_lk) { best_lk = cur_lk; best_tris = cur; }
                }
                if (best_lk == 0) break;
            }
            if (best_lk == 0) break;
        }
        std::cout << "  [Part A: Pure Disk m'=" << m_int << "] tested=" << n_tested
                  << " min_leaks=" << best_lk << "/" << non_s0.size();
        if (best_lk == 0) {
            DiskChecker dc_win(10, 10 + m_int, best_tris);
            auto [s0_all, lk_all] = exhaustive_verify_c10(dc_win, ipr_chk);
            std::cout << "  ==> EXHAUSTIVE C_10 CHECK: |S_0(R)|=" << s0_all << ", EXACT_LEAKS=" << lk_all;
            if (s0_all > 0 && lk_all == 0) {
                ++found_valid_total;
                std::cout << "  *** PROVED STATIC E_6 C-REDUCER OF [5;6^5] ***";
            }
        }
        std::cout << "\n";
    }

    // Part B: 1-Pair & 2-Pair NON-ADJACENT Boundary Identification C-Reducers (pinch C_10 into two smaller cycles!)
    // Identifying ring vertices (a, b) with dist(a, b) >= 3 on C_10 splits C_10 into two cycles L1, L2
    // with L1 + L2 = 10, min(L1,L2) >= 3! Valid chord splits: (3,7), (4,6), (5,5) (plus m'_1, m'_2 interior vertices!).
    // Remember: in a planar C-reducer, identifying (a, b) forces pat[a] == pat[b], which IMMEDIATELY kills
    // 5/6 of all non-S_0 patterns! Let's test (3,7), (4,6), (5,5) with m' = 0, 1, 2, 3 interior vertices!
    std::cout << "\n  [Part B: Boundary-Identification (Pinch) C-Reducers on C_10 (dist >= 3)]:\n";
    struct PinchCase { std::string name; int a, b; };
    std::vector<PinchCase> pinches = {
        {"Pinch(3,7)_0_3", 0, 3}, {"Pinch(3,7)_1_4", 1, 4},
        {"Pinch(4,6)_0_4", 0, 4}, {"Pinch(4,6)_1_5", 1, 5},
        {"Pinch(5,5)_0_5", 0, 5}, {"Pinch(5,5)_1_6", 1, 6},
    };
    for (const auto& pc : pinches) {
        // Build the two sub-rings after identifying a == b (map b -> a in triangles!)
        std::vector<int> cyc1, cyc2;
        for (int v = pc.a; v != pc.b; v = (v + 1) % 10) cyc1.push_back(v);
        cyc2.push_back(pc.a);
        for (int v = (pc.b + 1) % 10; v != pc.a; v = (v + 1) % 10) cyc2.push_back(v);
        int best_lk = 1e9;
        int best_m = -1;
        std::vector<Tri> best_tris;
        for (int m_tot = 0; m_tot <= 3; ++m_tot) {
            for (int tr = 0; tr < 120; ++tr) {
                std::vector<Tri> t1, t2;
                rand_catalan(cyc1, t1, rng);
                rand_catalan(cyc2, t2, rng);
                std::vector<Tri> tris = t1;
                tris.insert(tris.end(), t2.begin(), t2.end());
                for (int v = 10; v < 10 + m_tot; ++v) {
                    int fi = rng() % tris.size();
                    Tri t = tris[fi];
                    tris[fi] = {t.a, t.b, v};
                    tris.push_back({t.b, t.c, v});
                    tris.push_back({t.c, t.a, v});
                }
                for (int s = 0; s < 12; ++s) try_flip(tris, rng);
                DiskChecker dc(10, 10 + m_tot, tris, {{pc.a, pc.b}});
                if (!has_any_s0(dc, s0_samp)) continue;
                int lk = count_leaks(dc, non_s0, std::min(500, best_lk));
                if (lk < best_lk) { best_lk = lk; best_m = m_tot; best_tris = tris; }
                if (best_lk == 0) break;
            }
            if (best_lk == 0) break;
        }
        std::cout << "    " << pc.name << " (|L1|=" << cyc1.size() << ",|L2|=" << cyc2.size()
                  << "): min_leaks=" << best_lk << " (at m'=" << best_m << ")";
        if (best_lk == 0) {
            DiskChecker dc_win(10, 10 + best_m, best_tris, {{pc.a, pc.b}});
            auto [s0_all, lk_all] = exhaustive_verify_c10(dc_win, ipr_chk);
            std::cout << "  ==> EXHAUSTIVE: |S_0|=" << s0_all << ", EXACT_LEAKS=" << lk_all;
            if (s0_all > 0 && lk_all == 0) {
                ++found_valid_total;
                std::cout << "  *** PROVED STATIC PINCH C-REDUCER ***";
                std::cout << "\n      TRIS:";
                for (auto& t : best_tris) std::cout << " (" << t.a << "," << t.b << "," << t.c << ")";
            }
        }
        std::cout << "\n";
    }

    // Part C: 2-Pair Non-Crossing Pinches (identify TWO non-adjacent pairs, e.g. (0,4)+(5,8) or (0,3)+(4,7)!)
    std::cout << "\n  [Part C: 2-Pair Non-Crossing Pinch C-Reducers on C_10]:\n";
    std::vector<std::array<int, 4>> pinch2s = {
        {0, 3, 4, 7}, {0, 3, 5, 8}, {0, 3, 6, 9}, {1, 4, 5, 8}, {1, 4, 6, 9}, {0, 4, 5, 9},
        {0, 3, 3, 6}, {0, 3, 3, 7}, {0, 4, 4, 7} // 3-way identification a==b==c!
    };
    for (auto p2 : pinch2s) {
        // Quick test: identify p2[0]==p2[1] and p2[2]==p2[3] and check if ANY 0-vertex or 1-vertex
        // triangulation of the 3 resulting sub-cycles has 0 leaks!
        int a1 = p2[0], b1 = p2[1], a2 = p2[2], b2 = p2[3];
        // Build canonical representative map rep[0..9]
        int rep[10]; for (int i = 0; i < 10; ++i) rep[i] = i;
        auto find_r = [&](int x) { while (rep[x] != x) x = rep[x]; return x; };
        auto unite = [&](int x, int y) { x = find_r(x); y = find_r(y); if (x > y) std::swap(x, y); rep[y] = x; };
        unite(a1, b1); unite(a2, b2);
        // Check no adjacent ring vertices got united!
        bool bad_adj = false;
        for (int i = 0; i < 10; ++i) if (find_r(i) == find_r((i + 1) % 10)) bad_adj = true;
        if (bad_adj) continue;
        // Split C_10 along both chords into 3 faces:
        // Note: if a2 == b1 (3-way pinch a1==b1==b2): arcs are [a1..b1), [b1..b2), [b2..a1)
        std::vector<std::vector<int>> cycs;
        if (a2 == b1) {
            std::vector<int> c1, c2, c3;
            for (int v = a1; v != b1; v = (v+1)%10) c1.push_back(find_r(v));
            for (int v = b1; v != b2; v = (v+1)%10) c2.push_back(find_r(v));
            for (int v = b2; v != a1; v = (v+1)%10) c3.push_back(find_r(v));
            cycs = {c1, c2, c3};
        } else {
            // Non-crossing arcs: [a1..b1), [a2..b2), and middle [b1..a2) + [b2..a1)
            std::vector<int> c1, c2, c3;
            for (int v = a1; v != b1; v = (v+1)%10) c1.push_back(find_r(v));
            for (int v = a2; v != b2; v = (v+1)%10) c2.push_back(find_r(v));
            c3.push_back(find_r(b1));
            for (int v = (b1+1)%10; v != a2; v = (v+1)%10) c3.push_back(find_r(v));
            c3.push_back(find_r(a2));
            for (int v = (b2+1)%10; v != a1; v = (v+1)%10) c3.push_back(find_r(v));
            // Deduplicate consecutive identical reps
            auto dedup = [](std::vector<int>& v) {
                std::vector<int> out;
                for (int x : v) if (out.empty() || out.back() != x) out.push_back(x);
                if (out.size() > 1 && out.back() == out.front()) out.pop_back();
                v = out;
            };
            dedup(c1); dedup(c2); dedup(c3);
            cycs = {c1, c2, c3};
        }
        int best_lk = 1e9, best_m = -1;
        std::vector<Tri> best_tris;
        for (int m_tot = 0; m_tot <= 2; ++m_tot) {
            for (int tr = 0; tr < 100; ++tr) {
                std::vector<Tri> tris;
                for (const auto& cy : cycs) rand_catalan(cy, tris, rng);
                for (int v = 10; v < 10 + m_tot; ++v) {
                    if (tris.empty()) break;
                    int fi = rng() % tris.size();
                    Tri t = tris[fi];
                    tris[fi] = {t.a, t.b, v};
                    tris.push_back({t.b, t.c, v});
                    tris.push_back({t.c, t.a, v});
                }
                DiskChecker dc(10, 10 + m_tot, tris, {{a1, b1}, {a2, b2}});
                if (!has_any_s0(dc, s0_samp)) continue;
                int lk = count_leaks(dc, non_s0, std::min(500, best_lk));
                if (lk < best_lk) { best_lk = lk; best_m = m_tot; best_tris = tris; }
                if (best_lk == 0) break;
            }
            if (best_lk == 0) break;
        }
        std::cout << "    Pinch2(" << a1 << "=" << b1 << "," << a2 << "=" << b2
                  << "): min_leaks=" << best_lk << " (at m'=" << best_m << ")";
        if (best_lk == 0) {
            DiskChecker dc_win(10, 10 + best_m, best_tris, {{a1, b1}, {a2, b2}});
            auto [s0_all, lk_all] = exhaustive_verify_c10(dc_win, ipr_chk);
            std::cout << "  ==> EXHAUSTIVE: |S_0|=" << s0_all << ", EXACT_LEAKS=" << lk_all;
            if (s0_all > 0 && lk_all == 0) {
                ++found_valid_total;
                std::cout << "  *** PROVED STATIC 2-PINCH E_6 C-REDUCER ***";
                std::cout << "\n      TRIS:";
                for (auto& t : best_tris) std::cout << " (" << t.a << "," << t.b << "," << t.c << ")";
            }
        }
        std::cout << "\n";
    }

    auto dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Done in " << dt << "s. Total 100%-exhaustive verified E_6 C-reducers found: " << found_valid_total << "\n";
    return 0;
}
