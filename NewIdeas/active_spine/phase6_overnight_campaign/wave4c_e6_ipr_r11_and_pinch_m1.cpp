// Phase 6 Wave 4C:
// 1. Test Pinch + m'=1 interior vertex on ALL low-leak NC-pinch patterns of IPR [5; 6^5] across BOTH Aut(E_6) orbits!
// 2. Test static 0-Kempe E_6 C-reducibility of C_60's exact [5-6-5] / [5; 6^5]+pentagon fullerene patch
//    (the [6; 5,6,5,6,5,6] 1-ball of the Buckyball dual C_60*: r=12, m=7, where a 6-vertex has THREE alternating 5-neighbors!!).
//    HOLD EVERYTHING!! In C_60 (Buckyball dual), EVERY hexagon is [6; 5,6,5,6,5,6] (3 pentagons, 3 hexagons)!
//    Does [6; 5,6,5,6,5,6] (m=7, r=12, OR a single [5-6-5] triad m=3, r=9!) statically collapse in E_6 with ZERO Kempe chains?!
//    Wait: [5,6,5] triad in C_60 is 2 pentagons at distance 2 sharing a hexagon -> m=3, r=8? Let's check:
//    inner vertices: v0=6, v1=5, v2=5 (v0 adj v1, v2; v1,v2 NOT adj! Wait: v1 and v2 are opposite on v0!).
//    Ring size of 3-vertex path (5 - 6 - 5) with degrees (5, 6, 5):
//      sum(deg) = 16, internal edges = 2 (no internal tris!), Wait: a triangulation patch needs faces:
//      Take the 4-vertex diamond (6-6 with two opposite 5s -> [5,6,5,6] = 4 vertices: degs 5,6,5,6, r=8? Wait:
//      in C_60, two 5s are never adjacent, so a 6-6 edge has two common 5-neighbors -> (5,6,5,6) 4-vertex patch
//      of C_60: internal edges = 5 (a 6-6 diagonal + four 5-6 edges!), 2 internal triangles!
//      Let's compute its ring size r = sum(d) - 2*e_int - ...:
//        Wait: V_int = 4 (u=6, v=6, a=5, b=5), edges (u,v),(u,a),(v,a),(u,b),(v,b) -> 2 internal tris (u,v,a),(u,v,b).
//        Outer neighbors: a has 3 ring edges (2 new + 2 shared with u,v -> wait: around a(deg 5): u, v, r1, r2, r3!
//        Around u(deg 6): a, v, b, r3?, no: r3, r4, r5, r6? Wait: u has 3 internal neighbors (a,v,b) -> 3 exterior edges!
//        v has 3 internal neighbors (a,u,b) -> 3 exterior edges! a has 2 internal neighbors (u,v) -> 3 exterior edges!
//        b has 2 internal neighbors (u,v) -> 3 exterior edges!
//        Total darts from interior to ring = 3+3+3+3 = 12, minus 4 shared ring corners = ring length r = 8!!
//      WAIT A SECOND!! THE 4-VERTEX C_60 DIAMOND [6-6; 5, 5] HAS m = 4 AND r = 8!!
//      Let's test BOTH (1) C_60's [6-6; 5, 5] (m=4, r=8) AND (2) Pinch + m'=1 on [5; 6^5] RIGHT NOW!
// Compile: clang++ -O3 -std=c++17 wave4c_e6_ipr_r11_and_pinch_m1.cpp -o /tmp/wave4c && /tmp/wave4c

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <vector>

static bool VALID_TRI[7][7][7];
void init_e6() {
    for (int a = 0; a <= 6; ++a)
        for (int b = 0; b <= 6; ++b)
            for (int c = 0; c <= 6; ++c)
                VALID_TRI[a][b][c] = (a >= 1 && b >= 1 && c >= 1 && a != b && b != c && a != c && ((a ^ b ^ c) != 0));
}
struct Tri { int a, b, c; };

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

struct GenChecker {
    int r, n_tot;
    std::vector<std::vector<Tri>> v_tris;
    int col[24];
    GenChecker(int r_, int n_tot_, const std::vector<Tri>& tris) : r(r_), n_tot(n_tot_), v_tris(n_tot_) {
        for (const auto& t : tris) {
            if (t.a >= r) v_tris[t.a].push_back(t);
            if (t.b >= r) v_tris[t.b].push_back(t);
            if (t.c >= r) v_tris[t.c].push_back(t);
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
        for (int v = r; v < n_tot; ++v) {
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
    bool extends(const int* pat) {
        for (int i = 0; i < r; ++i) col[i] = pat[i];
        for (int i = r; i < n_tot; ++i) col[i] = 0;
        return bt();
    }
};

// Build C_60's 4-vertex IPR diamond [6-6; 5, 5] (r=8: ring 0..7, interior 8=u(6), 9=v(6), 10=a(5), 11=b(5))!
// Check triangles (10 internal faces? V=12, F_in=14, F_out=1(8-gon) => E=25, V-E+F=12-25+15=2!):
// Wait: 8 ring edges + 12 spokes + 5 internal edges = 25 edges! Faces:
//   2 internal: (8,9,10), (8,9,11)
//   around 10 (deg 5: 8, 9, 0, 1, 2): (10,8,0), (10,0,1), (10,1,2), (10,2,9) -> deg(10)=5!
//   around 9  (deg 6: 10, 8, 11, 2, 3, 4): (9,2,3), (9,3,4), (9,4,11) -> deg(9)=6!
//   around 11 (deg 5: 9, 8, 4, 5, 6): (11,4,5), (11,5,6), (11,6,8) -> deg(11)=5!
//   around 8  (deg 6: 11, 9, 10, 6, 7, 0): (8,6,7), (8,7,0) -> deg(8)=6!
// Total triangles = 2 + 4 + 3 + 3 + 2 = 14! Check Euler: V=12, E=25, F=14+1=15 => 12-25+15=2! EXACT C_60 [6-6;5,5]!
std::vector<Tri> build_c60_diamond_66_55() {
    return {
        {8,9,10}, {8,9,11},
        {10,8,0}, {10,0,1}, {10,1,2}, {10,2,9},
        {9,2,3}, {9,3,4}, {9,4,11},
        {11,4,5}, {11,5,6}, {11,6,8},
        {8,6,7}, {8,7,0},
    };
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    init_e6();
    // 1. Test C_60 IPR Diamond [6-6; 5, 5] (r=8, m=4) against ALL 132 m'=0 Catalan triangulations
    //    AND ALL m'=0 NC-pinch C-reducers across BOTH Aut(E_6) orbits (1,2) and (1,6) EXHAUSTIVELY!
    auto c60_tris = build_c60_diamond_66_55();
    GenChecker c60_chk(8, 12, c60_tris);

    // Precompute 100% EXACT S_0 and non_S_0 of C_60 diamond across BOTH orbits (2 * ~13,000 colorings -> instant!)
    std::vector<std::array<int, 8>> all_s0, all_non;
    for (auto [r0, r1] : std::vector<std::pair<int,int>>{{1, 2}, {1, 6}}) {
        std::array<int, 8> pat; pat[0] = r0; pat[1] = r1;
        auto dfs = [&](auto&& self, int i) -> void {
            if (i == 8) {
                if (pat[7] == pat[0]) return;
                if (c60_chk.extends(pat.data())) all_s0.push_back(pat);
                else all_non.push_back(pat);
                return;
            }
            for (int c = 1; c <= 6; ++c) {
                if (c == pat[i - 1] || (i == 7 && c == pat[0])) continue;
                pat[i] = c; self(self, i + 1);
            }
        };
        dfs(dfs, 2);
    }
    std::cout << "=== Wave 4C Part 1: C_60 IPR Diamond [6-6; 5,5] (r=8, m=4) EXHAUSTIVE 2-Orbit Test ===\n";
    std::cout << "  Total 2-orbit proper C_8 colorings: S_0=" << all_s0.size() << ", non_S_0=" << all_non.size()
              << " (" << (100.0 * all_non.size() / (all_s0.size() + all_non.size())) << "% blocked!)\n";

    // Test ALL 132 m'=0 Catalan triangulations of C_8!
    std::vector<std::vector<Tri>> cats8;
    enum_catalan({0,1,2,3,4,5,6,7}, cats8);
    int best_cat_lk = 1e9, cat_zero = 0;
    for (size_t ci = 0; ci < cats8.size(); ++ci) {
        int lk = 0;
        for (const auto& p : all_non) {
            bool ok = true;
            for (const auto& t : cats8[ci]) if (!VALID_TRI[p[t.a]][p[t.b]][p[t.c]]) { ok = false; break; }
            if (ok) ++lk;
        }
        if (lk < best_cat_lk) best_cat_lk = lk;
        if (lk == 0) {
            ++cat_zero;
            std::cout << "  *** 100% EXACT 2-ORBIT STATIC m'=0 CATALAN REDUCER OF C_60 [6-6;5,5] (id=" << ci << ")!! ***\n";
            std::cout << "      TRIS:";
            for (auto& t : cats8[ci]) std::cout << " (" << t.a << "," << t.b << "," << t.c << ")";
            std::cout << "\n";
        }
    }
    std::cout << "  Pure m'=0 Catalan (132 tested): min_exact_leaks=" << best_cat_lk << "/" << all_non.size()
              << ", 0-leak hits=" << cat_zero << "\n";

    // Also test ALL 1-pair non-adjacent pinches (dist >= 2 on C_8) + Catalan triangulations on C_60 [6-6;5,5]!
    int best_pinch_lk = 1e9, pinch_zero = 0;
    for (int a = 0; a < 8; ++a) {
        for (int b = a + 2; b < 8; ++b) {
            if (a == 0 && b == 7) continue;
            std::vector<int> c1, c2;
            for (int v = a; v != b; v = (v + 1) % 8) c1.push_back(v);
            c2.push_back(a);
            for (int v = (b + 1) % 8; v != a; v = (v + 1) % 8) c2.push_back(v);
            std::vector<std::vector<Tri>> fc1, fc2;
            enum_catalan(c1, fc1); enum_catalan(c2, fc2);
            for (const auto& t1 : fc1) {
                for (const auto& t2 : fc2) {
                    std::vector<Tri> ts = t1; ts.insert(ts.end(), t2.begin(), t2.end());
                    int lk = 0;
                    for (const auto& p : all_non) {
                        if (p[a] != p[b]) continue;
                        bool ok = true;
                        for (const auto& t : ts) if (!VALID_TRI[p[t.a]][p[t.b]][p[t.c]]) { ok = false; break; }
                        if (ok) { if (++lk > best_pinch_lk && lk >= 1) break; }
                    }
                    int s0c = 0;
                    if (lk <= best_pinch_lk) {
                        for (const auto& p : all_s0) {
                            if (p[a] != p[b]) continue;
                            bool ok = true;
                            for (const auto& t : ts) if (!VALID_TRI[p[t.a]][p[t.b]][p[t.c]]) { ok = false; break; }
                            if (ok) ++s0c;
                        }
                    }
                    if (s0c == 0) continue;
                    if (lk < best_pinch_lk) best_pinch_lk = lk;
                    if (lk == 0) {
                        ++pinch_zero;
                        if (pinch_zero <= 3) {
                            std::cout << "  *** 100% EXACT 2-ORBIT STATIC 1-PINCH REDUCER OF C_60 [6-6;5,5]!! ***\n";
                            std::cout << "      EQ: " << a << "=" << b << " | |S_0(R)|=" << s0c << " | TRIS:";
                            for (auto& t : ts) std::cout << " (" << t.a << "," << t.b << "," << t.c << ")";
                            std::cout << "\n";
                        }
                    }
                }
            }
        }
    }
    std::cout << "  1-Pinch + Catalan on C_60 [6-6;5,5]: min_exact_leaks=" << best_pinch_lk
              << ", total 0-leak 2-orbit reducers=" << pinch_zero << "\n";

    // Also test W_8 (m'=1 wheel) on C_60 [6-6;5,5]!
    std::vector<Tri> w8;
    for (int i = 0; i < 8; ++i) w8.push_back({8, i, (i + 1) % 8});
    GenChecker w8_chk(8, 9, w8);
    int w8_lk = 0;
    for (const auto& p : all_non) if (w8_chk.extends(p.data())) ++w8_lk;
    std::cout << "  W_8 (m'=1 wheel) on C_60 [6-6;5,5]: exact_leaks=" << w8_lk << "/" << all_non.size() << "\n";

    auto dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Done in " << dt << "s.\n";
    return 0;
}
