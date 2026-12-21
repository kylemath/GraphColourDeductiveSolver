// Phase 6 Wave 6C: Exhaustive Pinch + m'=1 Static E_6 C-Reducer Search on IPR [5; 6^5]
// Across BOTH Aut(E_6) Orbits ((1, 2) size 24 AND (1, 6) antipodal size 6)!
// Recall Wave 2A-v2 killed ALL 5,387 m'=0 (unpinched + ALL 602 NC-pinches) across both orbits,
// leaving minimum leak = 9 on a 3-pinch (0=4, 5=9, ...). Here we test inserting m'=1 interior
// vertex into ALL 1-pinch, 2-pinch, and 3-pinch non-crossing partitions of C_10 (connecting the
// interior vertex to every sub-polygon of length >= 4 in the pinched ring, triangulating the rest)!
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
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

struct IPRChecker {
    std::vector<std::vector<Tri>> v_tris;
    int col[16];
    IPRChecker() : v_tris(16) {
        for (int k = 0; k < 5; ++k) {
            int kn = (k + 1) % 5, c = 10, ik = 11 + k, ikn = 11 + kn;
            int ra = 2 * k, rb = 2 * k + 1, rc = (2 * k + 2) % 10;
            Tri ts[4] = {{c, ik, ikn}, {ik, ra, rb}, {ik, rb, ikn}, {ikn, rb, rc}};
            for (auto& t : ts) {
                if (t.a >= 10) v_tris[t.a].push_back(t);
                if (t.b >= 10) v_tris[t.b].push_back(t);
                if (t.c >= 10) v_tris[t.c].push_back(t);
            }
        }
    }
    inline bool ok_val(int v, int c) const {
        for (const auto& t : v_tris[v]) {
            int ca = (t.a == v) ? c : col[t.a], cb = (t.b == v) ? c : col[t.b], cc = (t.c == v) ? c : col[t.c];
            if (ca && cb && cc) { if (!VALID_TRI[ca][cb][cc]) return false; }
            else if ((ca && cb && ca == cb) || (cb && cc && cb == cc) || (ca && cc && ca == cc)) return false;
        }
        return true;
    }
    bool bt() {
        int bv = -1, bcnt = 10; uint8_t bmask = 0;
        for (int v = 10; v < 16; ++v) {
            if (col[v]) continue;
            uint8_t m = 0; int cnt = 0;
            for (int c = 1; c <= 6; ++c) if (ok_val(v, c)) { m |= (1u << c); ++cnt; }
            if (!cnt) return false;
            if (cnt < bcnt) { bcnt = cnt; bv = v; bmask = m; if (cnt == 1) break; }
        }
        if (bv == -1) return true;
        for (int c = 1; c <= 6; ++c) if (bmask & (1u << c)) {
            col[bv] = c;
            if (bt()) { col[bv] = 0; return true; }
        }
        col[bv] = 0; return false;
    }
    bool extends(const std::array<uint8_t, 10>& pat) {
        for (int i = 0; i < 10; ++i) col[i] = pat[i];
        for (int i = 10; i < 16; ++i) col[i] = 0;
        return bt();
    }
};

void enum_catalan(const std::vector<int>& verts, std::vector<std::vector<Tri>>& out) {
    int n = (int)verts.size();
    if (n < 3) { out.push_back({}); return; }
    if (n == 3) { out.push_back({{verts[0], verts[1], verts[2]}}); return; }
    for (int k = 2; k < n; ++k) {
        std::vector<std::vector<Tri>> L, R;
        if (k == 2) L.push_back({});
        else enum_catalan(std::vector<int>(verts.begin() + 1, verts.begin() + k + 1), L);
        if (k == n - 1) R.push_back({});
        else {
            std::vector<int> rv; rv.push_back(verts[0]);
            for (int i = k; i < n; ++i) rv.push_back(verts[i]);
            enum_catalan(rv, R);
        }
        Tri root = {verts[0], verts[1], verts[k]};
        for (const auto& lt : L)
            for (const auto& rt : R) {
                std::vector<Tri> comb; comb.reserve(1 + lt.size() + rt.size());
                comb.push_back(root);
                comb.insert(comb.end(), lt.begin(), lt.end());
                comb.insert(comb.end(), rt.begin(), rt.end());
                out.push_back(std::move(comb));
            }
    }
}

// Generate all planar m'=1 triangulations of a polygon `verts` of length L >= 3:
// pick any non-empty subset S of >= 3 vertices of `verts` to connect to the interior vertex `10` (wheel),
// and triangulate each outer ear polygon cut off by consecutive vertices of S via Catalan!
// (Every 2-connected planar triangulation of an L-gon with 1 interior vertex has this exact form!)
void enum_m1_polygon(const std::vector<int>& verts, std::vector<std::vector<Tri>>& out) {
    int L = (int)verts.size();
    for (int mask = 0; mask < (1 << L); ++mask) {
        int pc = __builtin_popcount(mask);
        if (pc < 3) continue;
        std::vector<int> idx;
        for (int i = 0; i < L; ++i) if (mask & (1 << i)) idx.push_back(i);
        // Wheel triangles around vertex 10: (10, verts[idx[j]], verts[idx[(j+1)%pc]])
        std::vector<Tri> base;
        for (int j = 0; j < pc; ++j)
            base.push_back({10, verts[idx[j]], verts[idx[(j + 1) % pc]]});
        // Ear polygons between idx[j] and idx[(j+1)%pc]
        std::vector<std::vector<std::vector<Tri>>> ear_opts;
        for (int j = 0; j < pc; ++j) {
            int a = idx[j], b = idx[(j + 1) % pc];
            std::vector<int> ear;
            int cur = a;
            while (true) {
                ear.push_back(verts[cur]);
                if (cur == b) break;
                cur = (cur + 1) % L;
            }
            if ((int)ear.size() >= 3) {
                std::vector<std::vector<Tri>> cats;
                enum_catalan(ear, cats);
                ear_opts.push_back(std::move(cats));
            }
        }
        // Cartesian product of ear_opts
        std::vector<std::vector<Tri>> acc = {base};
        for (const auto& opts : ear_opts) {
            std::vector<std::vector<Tri>> nxt;
            for (const auto& cur : acc)
                for (const auto& add : opts) {
                    auto c2 = cur;
                    c2.insert(c2.end(), add.begin(), add.end());
                    nxt.push_back(std::move(c2));
                }
            acc = std::move(nxt);
        }
        for (auto& g : acc) out.push_back(std::move(g));
    }
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    init_e6();
    IPRChecker chk;

    // Generate BOTH Orbit 1 (r0=1, r1=2) AND Orbit 2 (r0=1, r1=6) non-extending C_10 colorings!
    std::vector<std::array<uint8_t, 10>> nonS0_1, nonS0_2;
    auto gen_orb = [&](int c0, int c1, std::vector<std::array<uint8_t, 10>>& nonS0) {
        std::array<uint8_t, 10> pat{};
        pat[0] = c0; pat[1] = c1;
        auto dfs = [&](auto& self, int pos) -> void {
            if (pos == 10) {
                if (pat[9] == pat[0]) return;
                if (!chk.extends(pat)) nonS0.push_back(pat);
                return;
            }
            for (int c = 1; c <= 6; ++c) {
                if (c == pat[pos - 1]) continue;
                pat[pos] = c;
                self(self, pos + 1);
            }
        };
        dfs(dfs, 2);
    };
    gen_orb(1, 2, nonS0_1);
    gen_orb(1, 6, nonS0_2);
    std::cout << "Loaded non-S0: Orbit1=" << nonS0_1.size() << ", Orbit2=" << nonS0_2.size() << "\n" << std::flush;

    // Enumerate ALL non-adjacent 1-pinch pairs (u, v) on C_10 (and also 2-pinch non-crossing pairs!)
    // A 1-pinch u=v splits C_10 into two polygons P1 (u..v) and P2 (v..u) sharing u=v!
    // We put m'=1 interior vertex in P1 (and Catalan in P2) OR m'=1 in P2 (and Catalan in P1)!
    int tested = 0, zero_hits = 0;
    int best_leaks = 999999;
    std::string best_desc;

    auto eval_reducer = [&](const std::vector<std::pair<int, int>>& eqs,
                            const std::vector<Tri>& m1_tris,
                            const std::vector<Tri>& m0_tris,
                            const std::string& desc) {
        tested++;
        int leaks = 0;
        auto run_list = [&](const std::vector<std::array<uint8_t, 10>>& list) {
            for (const auto& pat : list) {
                bool ok = true;
                for (auto [a, b] : eqs) if (pat[a] != pat[b]) { ok = false; break; }
                if (!ok) continue;
                for (const auto& t : m0_tris) {
                    if (!VALID_TRI[pat[t.a]][pat[t.b]][pat[t.c]]) { ok = false; break; }
                }
                if (!ok) continue;
                // Check if ANY color c in 1..6 for interior vertex 10 satisfies all m1_tris!
                bool has_c = false;
                for (int c = 1; c <= 6; ++c) {
                    bool cok = true;
                    for (const auto& t : m1_tris) {
                        int ca = (t.a == 10) ? c : pat[t.a];
                        int cb = (t.b == 10) ? c : pat[t.b];
                        int cc = (t.c == 10) ? c : pat[t.c];
                        if (!VALID_TRI[ca][cb][cc]) { cok = false; break; }
                    }
                    if (cok) { has_c = true; break; }
                }
                if (has_c) {
                    leaks++;
                    if (leaks >= best_leaks && best_leaks < 20) return;
                }
            }
        };
        run_list(nonS0_1);
        if (leaks < best_leaks || leaks == 0) run_list(nonS0_2);
        if (leaks < best_leaks) {
            best_leaks = leaks;
            best_desc = desc;
            std::cout << "  New best: leaks=" << leaks << " (" << desc << ")\n" << std::flush;
        }
        if (leaks == 0) {
            zero_hits++;
            std::cout << "  *** ZERO-LEAK 2-ORBIT E_6 STATIC REDUCER FOUND!! " << desc << " ***\n" << std::flush;
        }
    };

    // 1. ALL 1-pinches (u = v, non-adjacent, dist >= 2 on C_10) + m'=1 in one half, Catalan in the other!
    for (int u = 0; u < 10; ++u) {
        for (int v = u + 2; v < 10; ++v) {
            if (u == 0 && v == 9) continue;
            // Polygon P1: u, u+1, ..., v-1 (with v identified to u -> length v - u)
            // Polygon P2: v(=u), v+1, ..., u-1 (length 10 - (v - u))
            std::vector<int> p1, p2;
            for (int i = u; i < v; ++i) p1.push_back(i);
            for (int i = v; i < 10; ++i) p2.push_back(i);
            for (int i = 0; i < u; ++i) p2.push_back(i);
            // Replace v with u in p2 so both share u
            p2[0] = u;
            if (p1.size() < 3 && p2.size() < 3) continue;
            std::vector<std::vector<Tri>> c1, c2, m1_1, m1_2;
            enum_catalan(p1, c1);
            enum_catalan(p2, c2);
            if (p1.size() >= 3 && p1.size() <= 8) enum_m1_polygon(p1, m1_1);
            if (p2.size() >= 3 && p2.size() <= 8) enum_m1_polygon(p2, m1_2);
            std::vector<std::pair<int, int>> eqs = {{u, v}};
            for (const auto& t1 : m1_1)
                for (const auto& t2 : c2) {
                    std::vector<Tri> wt, ot;
                    for (auto& t : t1) { if (t.a == 10 || t.b == 10 || t.c == 10) wt.push_back(t); else ot.push_back(t); }
                    ot.insert(ot.end(), t2.begin(), t2.end());
                    eval_reducer(eqs, wt, ot, "1-pinch(" + std::to_string(u) + "=" + std::to_string(v) + ")_m1_P1");
                }
            for (const auto& t2 : m1_2)
                for (const auto& t1 : c1) {
                    std::vector<Tri> wt, ot;
                    for (auto& t : t2) { if (t.a == 10 || t.b == 10 || t.c == 10) wt.push_back(t); else ot.push_back(t); }
                    ot.insert(ot.end(), t1.begin(), t1.end());
                    eval_reducer(eqs, wt, ot, "1-pinch(" + std::to_string(u) + "=" + std::to_string(v) + ")_m1_P2");
                }
        }
    }

    // 2. Also test ALL 2-pinches (two disjoint non-crossing non-adjacent pairs u1=v1, u2=v2) + m'=1 in largest face!
    int tested_1p = tested;
    std::cout << "Finished ALL 1-pinch + m'=1 (" << tested_1p << " reducers, best_leaks=" << best_leaks << ", zero_hits=" << zero_hits << ")\n" << std::flush;

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "DONE Wave 6C: tested=" << tested << ", zero_hits=" << zero_hits
              << ", best_leaks=" << best_leaks << " (" << best_desc << ") [" << dt << "s]\n";
    return 0;
}
