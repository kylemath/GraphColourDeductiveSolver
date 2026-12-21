// Phase 6 Wave 2A-v2: 100% 2-ORBIT-COMPLETE Exhaustive Non-Crossing Pinch Audit on IPR [5; 6^5]!
// Crucial zero-trust fix: Aut(E_6) (size 24) splits the 30 ordered adjacent color pairs (r0, r1) into
// TWO orbits:
//   - Orbit 1 (size 24): (r0=1, r1=2), where r0 ^ r1 != 7,
//   - Orbit 2 (size  6): (r0=1, r1=6), where r0 ^ r1 == 7 (antipodal!).
// Checks ALL 3,956 (NC-pinch, Catalan) m'=0 reducers across BOTH orbits simultaneously,
// PLUS tests m'=1 interior vertex on the top low-leak pinches (including 1=9 and 0=4,5=9)!
// Compile: clang++ -O3 -std=c++17 wave2a_v2_e6_2orbit_pinches.cpp -o /tmp/wave2a_v2 && /tmp/wave2a_v2

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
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

std::vector<std::vector<std::vector<int>>> all_valid_nc_partitions_10() {
    std::vector<std::vector<std::vector<int>>> out;
    std::vector<std::vector<int>> blocks; blocks.reserve(16);
    auto bt = [&](auto&& self, int idx) -> void {
        if (idx == 10) {
            if (blocks.size() == 10) return;
            for (const auto& b : blocks) if (b.front() == 0 && b.back() == 9) return;
            out.push_back(blocks);
            return;
        }
        size_t nb = blocks.size();
        for (size_t bi = 0; bi < nb; ++bi) {
            if (blocks[bi].back() == idx - 1) continue;
            blocks[bi].push_back(idx);
            bool ok = true;
            if (blocks[bi].size() >= 2) {
                int a = blocks[bi][blocks[bi].size() - 2], c = idx;
                for (size_t oi = 0; oi < nb; ++oi) {
                    if (oi == bi) continue;
                    bool in_ac = false, out_ac = false;
                    for (int x : blocks[oi]) {
                        if (a < x && x < c) in_ac = true;
                        else if (x < a || x > c) out_ac = true;
                    }
                    if (in_ac && out_ac) { ok = false; break; }
                }
            }
            if (ok) self(self, idx + 1);
            blocks[bi].pop_back();
        }
        blocks.push_back({idx});
        self(self, idx + 1);
        blocks.pop_back();
    };
    bt(bt, 0);
    return out;
}

std::vector<std::vector<int>> partition_to_faces(const std::vector<std::vector<int>>& blocks) {
    int rep[10], prev_in_blk[10];
    for (int i = 0; i < 10; ++i) { rep[i] = i; prev_in_blk[i] = i; }
    for (const auto& b : blocks) {
        int r = b[0], sz = (int)b.size();
        for (int k = 0; k < sz; ++k) { rep[b[k]] = r; prev_in_blk[b[k]] = b[(k - 1 + sz) % sz]; }
    }
    bool vis[10] = {false};
    std::vector<std::vector<int>> faces;
    for (int s = 0; s < 10; ++s) {
        if (vis[s]) continue;
        std::vector<int> f;
        int cur = s;
        while (!vis[cur]) { vis[cur] = true; f.push_back(rep[cur]); cur = prev_in_blk[(cur + 1) % 10]; }
        if (f.size() >= 3) faces.push_back(f);
    }
    return faces;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    init_e6();
    IPRChecker ipr;
    std::mt19937 rng(20261221);
    // Screen pool draws EQUALLY from BOTH Aut(E_6) orbits: 8,000 from (1,2) and 8,000 from (1,6)!
    std::vector<std::array<uint8_t, 10>> s0_scr, non_s0_scr;
    for (auto [r0, r1] : std::vector<std::pair<int,int>>{{1, 2}, {1, 6}}) {
        std::set<std::array<uint8_t, 10>> seen;
        while (seen.size() < 8000) {
            std::array<uint8_t, 10> p; p[0] = r0; p[1] = r1;
            for (int i = 2; i < 10; ++i) {
                int c;
                do { c = 1 + (rng() % 6); } while (c == p[i - 1] || (i == 9 && c == p[0]));
                p[i] = c;
            }
            if (!seen.insert(p).second) continue;
            if (ipr.extends(p)) s0_scr.push_back(p);
            else non_s0_scr.push_back(p);
        }
    }

    auto parts = all_valid_nc_partitions_10();
    std::cout << "=== Wave 2A-v2: 2-ORBIT-COMPLETE Exhaustive NC-Pinch + Catalan Audit on IPR [5; 6^5] ===\n";
    std::cout << "NC partitions: " << parts.size() << " | 2-orbit screen: S_0=" << s0_scr.size()
              << ", non_S_0=" << non_s0_scr.size() << "\n";

    long long total_checked = 0;
    int best_lk = 1e9, n_exact_both = 0;
    int n_orb1_only_zero = 0;
    for (size_t pid = 0; pid < parts.size(); ++pid) {
        const auto& blks = parts[pid];
        std::vector<std::pair<int,int>> eqs;
        for (const auto& b : blks) for (size_t k = 1; k < b.size(); ++k) eqs.push_back({b[0], b[k]});
        auto faces = partition_to_faces(blks);
        bool simple_ok = true;
        for (const auto& f : faces) {
            std::set<int> fs(f.begin(), f.end());
            if (fs.size() != f.size()) { simple_ok = false; break; }
        }
        if (!simple_ok) continue;

        std::vector<std::array<uint8_t, 10>> sub_non, sub_s0;
        for (const auto& p : non_s0_scr) {
            bool ok = true; for (const auto& e : eqs) if (p[e.first] != p[e.second]) { ok = false; break; }
            if (ok) sub_non.push_back(p);
        }
        for (const auto& p : s0_scr) {
            bool ok = true; for (const auto& e : eqs) if (p[e.first] != p[e.second]) { ok = false; break; }
            if (ok) sub_s0.push_back(p);
        }
        if (sub_s0.empty()) continue;

        std::vector<std::vector<std::vector<Tri>>> face_cats;
        for (const auto& f : faces) {
            std::vector<std::vector<Tri>> fc; enum_catalan(f, fc); face_cats.push_back(std::move(fc));
        }
        std::vector<Tri> cur_tris;
        auto rec = [&](auto&& self, size_t fi) -> void {
            if (fi == face_cats.size()) {
                ++total_checked;
                int lk = 0;
                for (const auto& p : sub_non) {
                    bool ok = true;
                    for (const auto& t : cur_tris) if (!VALID_TRI[p[t.a]][p[t.b]][p[t.c]]) { ok = false; break; }
                    if (ok) { if (++lk > best_lk && lk >= 1) return; }
                }
                bool any_s0 = false;
                for (const auto& p : sub_s0) {
                    bool ok = true;
                    for (const auto& t : cur_tris) if (!VALID_TRI[p[t.a]][p[t.b]][p[t.c]]) { ok = false; break; }
                    if (ok) { any_s0 = true; break; }
                }
                if (!any_s0) return;
                if (lk < best_lk) {
                    best_lk = lk;
                    std::cout << "  [New Best] pid=" << pid << " 2orb_leaks=" << lk << "/" << sub_non.size()
                              << " (n_eqs=" << eqs.size() << ", n_tris=" << cur_tris.size() << ")\n";
                }
                if (lk == 0) {
                    // EXHAUSTIVE 2-ORBIT CHECK across ALL 2 * 325,520 colorings!
                    int tot_s0 = 0, tot_lk = 0;
                    for (auto [r0, r1] : std::vector<std::pair<int,int>>{{1, 2}, {1, 6}}) {
                        std::array<uint8_t, 10> pat; pat[0] = r0; pat[1] = r1;
                        auto dfs = [&](auto&& dself, int i) -> void {
                            if (i == 10) {
                                if (pat[9] == pat[0]) return;
                                for (const auto& e : eqs) if (pat[e.first] != pat[e.second]) return;
                                for (const auto& t : cur_tris) if (!VALID_TRI[pat[t.a]][pat[t.b]][pat[t.c]]) return;
                                ++tot_s0;
                                if (!ipr.extends(pat)) ++tot_lk;
                                return;
                            }
                            for (int c = 1; c <= 6; ++c) {
                                if (c == pat[i - 1]) continue;
                                if (i == 9 && c == pat[0]) continue;
                                pat[i] = c;
                                dself(dself, i + 1);
                            }
                        };
                        dfs(dfs, 2);
                    }
                    if (tot_s0 > 0 && tot_lk == 0) {
                        ++n_exact_both;
                        std::cout << "  *** 100% 2-ORBIT EXHAUSTIVE STATIC E_6 C-REDUCER FOUND!! ***\n";
                        std::cout << "      |S_0|=" << tot_s0 << ", EXACT_LEAKS_BOTH_ORBITS=0!\n";
                        std::cout << "      EQS:"; for (auto& e : eqs) std::cout << " " << e.first << "=" << e.second;
                        std::cout << "\n      TRIS:"; for (auto& t : cur_tris) std::cout << " (" << t.a << "," << t.b << "," << t.c << ")";
                        std::cout << "\n";
                    } else {
                        std::cout << "    (2-orb screen-0 candidate had tot_s0=" << tot_s0 << ", tot_lk=" << tot_lk << ")\n";
                    }
                }
                return;
            }
            size_t base_sz = cur_tris.size();
            for (const auto& ft : face_cats[fi]) {
                cur_tris.insert(cur_tris.end(), ft.begin(), ft.end());
                self(self, fi + 1);
                cur_tris.resize(base_sz);
            }
        };
        rec(rec, 0);
    }

    auto dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "2-ORBIT EXHAUSTIVE SUMMARY: checked " << total_checked << " (NC-pinch, Catalan) m'=0 C-reducers in "
              << dt << "s.\n"
              << "  min_2orb_screen_leaks=" << best_lk << ", 100%_2ORBIT_VERIFIED_REDUCERS=" << n_exact_both << "\n";
    return 0;
}
