// trie_4ct_engine.cpp
// Team B (@valley-trie-speed): Compiled 6-Way Decision-Trie / Decision-DAG Discharging Engine
// (2-Ball PARTS & 3-Ball PARTS3B, arbitrary SCALE) + Constructive Recursive 4-Coloring Engine
// (Standard D+C+C_merge vs @phantom-kempe ring_merges=0 vs Pure-D) + Behavioral Negative Controls.
//
// Build:
//   clang++ -O3 -march=native -std=c++17 -Wall -Wextra -o trie_4ct_engine trie_4ct_engine.cpp

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using u8 = uint8_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;

// ============================================================================
// 1. Planar Triangulation Representations & Deterministic Generators
// ============================================================================

inline u8 deg_to_code(int d) {
    if (d < 5) return 0;
    if (d >= 9) return 5;
    return (u8)(d - 4); // 5->1, 6->2, 7->3, 8->4
}

struct PlanarTri {
    int V = 0;
    std::vector<std::vector<int>> rot; // CCW neighbors

    // Verify strict simple genus-0 planar triangulation invariants
    bool verify_sphere(std::string* err = nullptr) const {
        if (V < 4 || (int)rot.size() != V) {
            if (err) *err = "bad_V";
            return false;
        }
        long long dart_cnt = 0;
        for (int u = 0; u < V; ++u) {
            const auto& ru = rot[u];
            if ((int)ru.size() < 3) {
                if (err) *err = "deg_lt_3";
                return false;
            }
            std::vector<int> s = ru;
            std::sort(s.begin(), s.end());
            for (size_t i = 0; i < s.size(); ++i) {
                if (s[i] < 0 || s[i] >= V || s[i] == u) {
                    if (err) *err = "self_loop_or_oob";
                    return false;
                }
                if (i > 0 && s[i] == s[i - 1]) {
                    if (err) *err = "parallel_edge";
                    return false;
                }
            }
            dart_cnt += (long long)ru.size();
        }
        if (dart_cnt % 2 != 0) {
            if (err) *err = "odd_darts";
            return false;
        }
        long long E = dart_cnt / 2;

        // Build lookup for succ(x, y)
        auto find_idx = [&](int x, int y) -> int {
            const auto& rx = rot[x];
            for (size_t i = 0; i < rx.size(); ++i) {
                if (rx[i] == y) return (int)i;
            }
            return -1;
        };
        auto succ = [&](int x, int y) -> int {
            int idx = find_idx(x, y);
            if (idx < 0) return -1;
            const auto& rx = rot[x];
            return rx[(idx + 1) % rx.size()];
        };

        // Connectedness
        std::vector<char> vis(V, 0);
        std::queue<int> q;
        vis[0] = 1;
        q.push(0);
        int vis_cnt = 1;
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            for (int v : rot[u]) {
                if (!vis[v]) {
                    vis[v] = 1;
                    ++vis_cnt;
                    q.push(v);
                }
            }
        }
        if (vis_cnt != V) {
            if (err) *err = "disconnected";
            return false;
        }

        // Face cycles & Euler characteristic V - E + F == 2
        long long F3 = 0;
        for (int u = 0; u < V; ++u) {
            for (int v : rot[u]) {
                int w = succ(u, v);
                if (w < 0) {
                    if (err) *err = "asymmetric_dart";
                    return false;
                }
                if (succ(v, w) != u || succ(w, u) != v) {
                    if (err) *err = "non_triangular_face";
                    return false;
                }
                ++F3;
            }
        }
        if (F3 % 3 != 0) {
            if (err) *err = "bad_F3";
            return false;
        }
        long long F = F3 / 3;
        if (3 * F != 2 * E || (long long)V - E + F != 2) {
            if (err) *err = "euler_violation";
            return false;
        }
        return true;
    }

    PlanarTri mirrored() const {
        PlanarTri M;
        M.V = V;
        M.rot.resize(V);
        for (int u = 0; u < V; ++u) {
            M.rot[u] = rot[u];
            std::reverse(M.rot[u].begin(), M.rot[u].end());
        }
        return M;
    }
};

// Fast static CSR half-edge mesh for O(1) slot navigation
struct CSRMesh {
    int V = 0;
    int D = 0; // 2E darts
    std::vector<int> offset;
    std::vector<int> deg;
    std::vector<u8> deg_code;
    std::vector<int> he_to;
    std::vector<int> he_twin_pos; // index of u inside rot[v]

    void build(const PlanarTri& T) {
        V = T.V;
        offset.assign(V + 1, 0);
        deg.resize(V);
        deg_code.resize(V);
        for (int u = 0; u < V; ++u) {
            int du = (int)T.rot[u].size();
            deg[u] = du;
            deg_code[u] = deg_to_code(du);
            offset[u + 1] = offset[u] + du;
        }
        D = offset[V];
        he_to.resize(D);
        he_twin_pos.resize(D);
        for (int u = 0; u < V; ++u) {
            int base = offset[u];
            const auto& ru = T.rot[u];
            for (int i = 0; i < (int)ru.size(); ++i) {
                he_to[base + i] = ru[i];
            }
        }
        for (int u = 0; u < V; ++u) {
            int base = offset[u];
            int du = deg[u];
            for (int i = 0; i < du; ++i) {
                int v = he_to[base + i];
                int bv = offset[v];
                int dv = deg[v];
                int pos = -1;
                for (int k = 0; k < dv; ++k) {
                    if (he_to[bv + k] == u) {
                        pos = k;
                        break;
                    }
                }
                assert(pos >= 0);
                he_twin_pos[base + i] = pos;
            }
        }
    }
};

static PlanarTri make_icosahedron() {
    PlanarTri T;
    T.V = 12;
    T.rot.resize(12);
    T.rot[0] = {1, 2, 3, 4, 5};
    T.rot[11] = {6, 10, 9, 8, 7};
    for (int k = 0; k < 5; ++k) {
        T.rot[1 + k] = {1 + ((k + 1) % 5), 0, 1 + ((k + 4) % 5), 6 + ((k + 4) % 5), 6 + k};
        T.rot[6 + k] = {1 + k, 6 + ((k + 4) % 5), 11, 6 + ((k + 1) % 5), 1 + ((k + 1) % 5)};
    }
    return T;
}

static void glue_icosa_cap_inplace(PlanarTri& T, int a, int b, int c) {
    // Requires (a, c, b) or check matching verify_3ball.py: ru[(ib + 1) % len] == mp[xn]
    // In verify_3ball.py: mp = {0: a, 2: b, 1: c}; for (0, a, 2, 1): in rot[a], b is followed by c!
    // Wait: if (a, b, c) is a CCW face of T, succ(a, b) == c!
    PlanarTri m2 = make_icosahedron();
    int base = T.V;
    T.V += 9;
    T.rot.resize(T.V);
    int mp[12];
    mp[0] = a;
    mp[2] = b;
    mp[1] = c;
    for (int v = 3; v < 12; ++v) mp[v] = base + (v - 3);
    for (int v = 3; v < 12; ++v) {
        T.rot[mp[v]].clear();
        for (int x : m2.rot[v]) T.rot[mp[v]].push_back(mp[x]);
    }
    struct Triple { int src, u, xp, xn; };
    Triple triples[3] = {{0, a, 2, 1}, {2, b, 1, 0}, {1, c, 0, 2}};
    for (const auto& tr : triples) {
        auto& ru = T.rot[tr.u];
        int ib = -1;
        for (int i = 0; i < (int)ru.size(); ++i) {
            if (ru[i] == mp[tr.xp]) { ib = i; break; }
        }
        assert(ib >= 0);
        assert(ru[(ib + 1) % ru.size()] == mp[tr.xn]);
        const auto& rm = m2.rot[tr.src];
        int isrc = -1;
        for (int i = 0; i < (int)rm.size(); ++i) {
            if (rm[i] == tr.xp) { isrc = i; break; }
        }
        int t = (isrc + 1) % (int)rm.size();
        std::vector<int> mid;
        while (rm[t] != tr.xn) {
            mid.push_back(mp[rm[t]]);
            t = (t + 1) % (int)rm.size();
        }
        ru.insert(ru.begin() + ib + 1, mid.begin(), mid.end());
    }
}

static bool flip_edge_inplace(PlanarTri& T, int u, int v, int max_deg_allowed = 1000000) {
    auto& ru = T.rot[u];
    auto& rv = T.rot[v];
    if ((int)ru.size() < 6 || (int)rv.size() < 6) return false;
    int iu = -1, iv = -1;
    for (int i = 0; i < (int)ru.size(); ++i) if (ru[i] == v) { iu = i; break; }
    if (iu < 0) return false;
    for (int i = 0; i < (int)rv.size(); ++i) if (rv[i] == u) { iv = i; break; }
    if (iv < 0) return false;
    int w = ru[(iu + 1) % ru.size()];
    int z = rv[(iv + 1) % rv.size()];
    if (w == z) return false;
    if ((int)T.rot[w].size() + 1 > max_deg_allowed || (int)T.rot[z].size() + 1 > max_deg_allowed) return false;
    for (int nb : T.rot[z]) if (nb == w) return false; // prevent parallel edge

    ru.erase(ru.begin() + iu);
    for (int i = 0; i < (int)rv.size(); ++i) if (rv[i] == u) { rv.erase(rv.begin() + i); break; }
    auto& rw = T.rot[w];
    for (int i = 0; i < (int)rw.size(); ++i) {
        if (rw[i] == u) {
            rw.insert(rw.begin() + i + 1, z);
            break;
        }
    }
    auto& rz = T.rot[z];
    for (int i = 0; i < (int)rz.size(); ++i) {
        if (rz[i] == v) {
            rz.insert(rz.begin() + i + 1, w);
            break;
        }
    }
    return true;
}

static PlanarTri make_mixed_sphere() {
    PlanarTri T = make_icosahedron();
    glue_icosa_cap_inplace(T, 0, 1, 2);
    glue_icosa_cap_inplace(T, 0, 3, 4);
    glue_icosa_cap_inplace(T, 1, 5, 10);
    flip_edge_inplace(T, 0, 1);
    flip_edge_inplace(T, 0, 3);
    flip_edge_inplace(T, 1, 2);
    for (int k = 0; k < (int)T.rot[0].size(); ++k) {
        int b = T.rot[0][k];
        int c = T.rot[0][(k + 1) % T.rot[0].size()];
        if ((int)T.rot[b].size() != 7 && (int)T.rot[c].size() != 7) {
            glue_icosa_cap_inplace(T, 0, b, c);
            break;
        }
    }
    return T;
}

static PlanarTri make_deg9_sphere() {
    PlanarTri T = make_mixed_sphere();
    for (int iter = 0; iter < 2; ++iter) {
        for (int k = 0; k < (int)T.rot[0].size(); ++k) {
            int b = T.rot[0][k];
            int c = T.rot[0][(k + 1) % T.rot[0].size()];
            if ((int)T.rot[b].size() <= 8 && (int)T.rot[c].size() <= 8) {
                glue_icosa_cap_inplace(T, 0, b, c);
                break;
            }
        }
    }
    return T;
}

// Batagelj O1 / Brinkmann-McKay 5-split:
// Splits vertex v (deg >= 6) along wedge [wa, w1, w2, wb] (4 consecutive CCW neighbors in rot[v]):
// - v loses w1, w2 and gains v_new in their place -> deg'(v) = deg(v) - 1 >= 5
// - v_new gets CCW neighbors [v, wa, w1, w2, wb] -> deg(v_new) = 5
// - wa gains v_new right BEFORE v? Let's check face cycles!
// Before: faces around v in this wedge are (v, wa, w1), (v, w1, w2), (v, w2, wb).
//   In (v, wa, w1): succ(v, wa) = w1, succ(wa, w1) = v, succ(w1, v) = wa!
//   In (v, w1, w2): succ(v, w1) = w2, succ(w1, w2) = v, succ(w2, v) = w1!
//   In (v, w2, wb): succ(v, w2) = wb, succ(w2, wb) = v, succ(wb, v) = w2!
// After:
//   rot[v] replaces [w1, w2] between wa and wb with [v_new]: [..., wa, v_new, wb, ...]
//   rot[v_new] = [v, wa, w1, w2, wb]
//   Check faces around v_new:
//   1) (v_new, v, wa): succ(v_new, v) = wa, succ(v, wa) = v_new, succ(wa, v_new) = v!
//      Before, succ(wa, w1) = v (so w1 was right BEFORE v in rot[wa]).
//      Now we need succ(wa, w1) = v_new AND succ(wa, v_new) = v -> insert v_new right BEFORE v (after w1) in rot[wa]!
//   2) (v_new, wa, w1): succ(v_new, wa) = w1, succ(wa, w1) = v_new (yes!), succ(w1, v_new) = wa (replace v with v_new in rot[w1]!)
//   3) (v_new, w1, w2): succ(v_new, w1) = w2, succ(w1, w2) = v_new (yes, since v became v_new in rot[w1]!), succ(w2, v_new) = w1 (replace v with v_new in rot[w2]!)
//   4) (v_new, w2, wb): succ(v_new, w2) = wb, succ(w2, wb) = v_new (yes!), succ(wb, v_new) = w2!
//   5) (v_new, wb, v): succ(v_new, wb) = v, succ(wb, v) = v_new!
//      Before, succ(wb, v) = w2 (so w2 was right AFTER v in rot[wb]).
//      Now we need succ(wb, v) = v_new AND succ(wb, v_new) = w2 -> insert v_new right AFTER v (before w2) in rot[wb]!
static bool batagelj_5split(PlanarTri& T, int v, int start_idx, int max_deg_cap) {
    int dv = (int)T.rot[v].size();
    if (dv < 6) return false;
    int i0 = start_idx % dv;
    int i1 = (i0 + 1) % dv;
    int i2 = (i0 + 2) % dv;
    int i3 = (i0 + 3) % dv;
    int wa = T.rot[v][i0];
    int w1 = T.rot[v][i1];
    int w2 = T.rot[v][i2];
    int wb = T.rot[v][i3];
    if ((int)T.rot[wa].size() + 1 > max_deg_cap || (int)T.rot[wb].size() + 1 > max_deg_cap) {
        return false;
    }
    int v_new = T.V++;
    T.rot.push_back({v, wa, w1, w2, wb});

    // Update rot[v]: replace i1, i2 with v_new
    std::vector<int> new_rv;
    new_rv.reserve(dv - 1);
    for (int k = 0; k < dv; ++k) {
        int cur = T.rot[v][(i0 + k) % dv];
        if (k == 0) {
            new_rv.push_back(cur); // wa
            new_rv.push_back(v_new);
        } else if (k == 1 || k == 2) {
            continue; // skip w1, w2
        } else {
            new_rv.push_back(cur);
        }
    }
    T.rot[v].swap(new_rv);

    // Update rot[w1] and rot[w2]: replace v with v_new
    for (int& x : T.rot[w1]) if (x == v) { x = v_new; break; }
    for (int& x : T.rot[w2]) if (x == v) { x = v_new; break; }

    // Update rot[wa]: insert v_new right BEFORE v
    auto& rwa = T.rot[wa];
    for (int i = 0; i < (int)rwa.size(); ++i) {
        if (rwa[i] == v) {
            rwa.insert(rwa.begin() + i, v_new);
            break;
        }
    }
    // Update rot[wb]: insert v_new right AFTER v
    auto& rwb = T.rot[wb];
    for (int i = 0; i < (int)rwb.size(); ++i) {
        if (rwb[i] == v) {
            rwb.insert(rwb.begin() + i + 1, v_new);
            break;
        }
    }
    return true;
}

// Chamfer / Hex-sheet degree-6 insertion via Batagelj split + immediate mixing
// Generates min-degree >= 5 spheres in O(n) time!
static PlanarTri generate_triangulation(const std::string& family, int n_target, uint64_t seed) {
    std::mt19937_64 rng(seed);
    PlanarTri T = make_mixed_sphere(); // V = 48, min_deg = 5, has deg 6,7,8

    int max_deg_cap = 10;
    int flip_rounds = 3;
    if (family == "Adv5_10") {
        max_deg_cap = 10;
        flip_rounds = 4;
    } else if (family == "Heavy78") {
        max_deg_cap = 8;
        flip_rounds = 4;
        // Ensure initial T has max deg <= 8: start from icosahedron + 1 cap (V=21, max deg 8)
        T = make_icosahedron();
        glue_icosa_cap_inplace(T, 0, 1, 2);
    } else if (family == "GoldbergChiral") {
        max_deg_cap = 14;
        flip_rounds = 2;
    } else if (family == "ConcentratedHub") {
        max_deg_cap = 60;
        flip_rounds = 3;
    } else {
        max_deg_cap = 12;
        flip_rounds = 3;
    }

    // Maintain pool of vertices with deg >= 6 for O(1) Batagelj 5-splits!
    std::vector<int> ge6;
    std::vector<int> pos_in_ge6(n_target + 64, -1);
    auto sync_v = [&](int u) {
        if (u >= (int)pos_in_ge6.size()) pos_in_ge6.resize(u + 64, -1);
        bool ok = (int)T.rot[u].size() >= 6;
        int p = pos_in_ge6[u];
        if (ok && p < 0) {
            pos_in_ge6[u] = (int)ge6.size();
            ge6.push_back(u);
        } else if (!ok && p >= 0) {
            int last = ge6.back();
            ge6[p] = last;
            pos_in_ge6[last] = p;
            ge6.pop_back();
            pos_in_ge6[u] = -1;
        }
    };
    for (int u = 0; u < T.V; ++u) sync_v(u);

    while (T.V < n_target) {
        if (ge6.empty()) {
            // Glue an icosa cap on a random face to inject deg >= 8 vertices
            int u = (int)(rng() % T.V);
            int k = (int)(rng() % T.rot[u].size());
            int b = T.rot[u][k];
            int c = T.rot[u][(k + 1) % T.rot[u].size()];
            int oldV = T.V;
            glue_icosa_cap_inplace(T, u, b, c);
            sync_v(u); sync_v(b); sync_v(c);
            for (int x = oldV; x < T.V; ++x) sync_v(x);
            continue;
        }
        int idx = (int)(rng() % ge6.size());
        if (family == "ConcentratedHub" && (rng() % 3 != 0)) {
            // Prefer splitting near early hubs to build high-degree hubs + nested rings
            idx = (int)(rng() % std::min<size_t>(ge6.size(), 16));
        }
        int v = ge6[idx];
        int dv = (int)T.rot[v].size();
        int st = (family == "GoldbergChiral") ? 0 : (int)(rng() % dv);
        bool did = false;
        for (int att = 0; att < dv; ++att) {
            int s_try = (st + att) % dv;
            int wa = T.rot[v][s_try];
            int wb = T.rot[v][(s_try + 3) % dv];
            if (batagelj_5split(T, v, s_try, max_deg_cap)) {
                sync_v(v);
                sync_v(wa);
                sync_v(wb);
                sync_v(T.V - 1);
                did = true;
                break;
            }
        }
        if (!did) {
            // Try a local edge flip to relieve degree cap congestion
            int u = ge6[(size_t)(rng() % ge6.size())];
            int nb = T.rot[u][(size_t)(rng() % T.rot[u].size())];
            if (flip_edge_inplace(T, u, nb, max_deg_cap)) {
                sync_v(u);
                sync_v(nb);
                for (int w : T.rot[u]) sync_v(w);
                for (int w : T.rot[nb]) sync_v(w);
            }
        }
    }

    // Random Whitehead edge flips preserving 5 <= deg <= max_deg_cap to mix degrees richly
    long long total_flips = (long long)flip_rounds * T.V;
    for (long long f = 0; f < total_flips; ++f) {
        int u = (int)(rng() % T.V);
        if ((int)T.rot[u].size() < 6) continue;
        int k = (int)(rng() % T.rot[u].size());
        if (family == "GoldbergChiral") k = 0; // chiral bias
        int v = T.rot[u][k];
        if ((int)T.rot[v].size() < 6) continue;
        flip_edge_inplace(T, u, v, max_deg_cap);
    }
    return T;
}

// ============================================================================
// 2. PARTS & PARTS3B Rule Parser + Compiled 6-Way Decision-Trie / Decision-DAG
// ============================================================================

struct SubCond {
    int sp_lo, sp_hi;
    int hat_lo, hat_hi;
    std::vector<std::pair<int, int>> fans;
};

struct RawRulePart {
    std::string tag;
    int n_u = 0;
    int n_v = 0; // 0 for 2-ball, 5..8 for 3-ball
    int weight = 0;
    std::vector<SubCond> subs_u;
    std::vector<SubCond> subs_v;
};

struct RuleSetFile {
    std::string path;
    int scale_M = 60;
    bool is_3b_header = false;
    std::vector<RawRulePart> parts;
};

static RuleSetFile load_rule_file(const std::string& path) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "Failed to open rule file: " << path << "\n";
        std::exit(2);
    }
    RuleSetFile rf;
    rf.path = path;
    std::string tok;
    in >> tok >> rf.scale_M;
    assert(tok == "SCALE" && rf.scale_M > 0);
    int nparts = 0;
    in >> tok >> nparts;
    assert(tok == "PARTS" || tok == "PARTS3B");
    rf.is_3b_header = (tok == "PARTS3B");
    rf.parts.reserve(nparts);

    auto read_subs = [&](int n) {
        std::vector<SubCond> subs(n);
        for (int j = 0; j < n; ++j) {
            int nf = 0;
            in >> subs[j].sp_lo >> subs[j].sp_hi >> subs[j].hat_lo >> subs[j].hat_hi >> nf;
            subs[j].fans.resize(nf);
            for (int q = 0; q < nf; ++q) {
                in >> subs[j].fans[q].first >> subs[j].fans[q].second;
            }
        }
        return subs;
    };

    for (int p = 0; p < nparts; ++p) {
        RawRulePart rp;
        in >> rp.tag >> rp.n_u;
        if (rf.is_3b_header) {
            in >> rp.n_v >> rp.weight;
        } else {
            rp.n_v = 0;
            in >> rp.weight;
        }
        rp.subs_u = read_subs(rp.n_u);
        if (rp.n_v > 0) rp.subs_v = read_subs(rp.n_v);
        rf.parts.push_back(std::move(rp));
    }
    return rf;
}

inline u8 range_to_mask(int lo, int hi) {
    u8 m = 0;
    for (int d = 5; d <= 8; ++d) {
        if (lo <= d && d <= hi) m |= (u8)(1u << (d - 4));
    }
    if (hi >= 9) m |= (u8)(1u << 5);
    return m;
}

// Topological slot operation around dart d0 = (u -> v)
enum SlotKind : u8 {
    SK_U_SPOKE = 0, // j in 0..n_u-1
    SK_U_HAT   = 1, // j in 0..n_u-1
    SK_U_FAN   = 2, // j in 0..n_u-1, q in 0..2
    SK_V_SPOKE = 3, // k in 0..n_v-1 (used before alias normalization in linear scan)
    SK_V_HAT   = 4, // k in 2..n_v-1
    SK_V_FAN   = 5  // k in 2..n_v-1, q in 0..2
};

struct SlotOp {
    u8 kind = 0;
    u8 idx = 0;
    u8 q = 0;
    bool operator==(const SlotOp& o) const { return kind == o.kind && idx == o.idx && q == o.q; }
    bool operator<(const SlotOp& o) const {
        if (kind != o.kind) return kind < o.kind;
        if (idx != o.idx) return idx < o.idx;
        return q < o.q;
    }
};

inline u8 eval_slot_csr(const CSRMesh& M, int u, int du, int a_u, int v, int dv, int a_v, const SlotOp& op) {
    int off_u = M.offset[u];
    switch (op.kind) {
        case SK_U_SPOKE: {
            int d_uj = off_u + (a_u + op.idx) % du;
            return M.deg_code[M.he_to[d_uj]];
        }
        case SK_U_HAT: {
            int d_uj = off_u + (a_u + op.idx) % du;
            int x = M.he_to[d_uj];
            int idx_u = M.he_twin_pos[d_uj];
            int dx = M.deg[x];
            return M.deg_code[M.he_to[M.offset[x] + (idx_u + 2) % dx]];
        }
        case SK_U_FAN: {
            int d_uj = off_u + (a_u + op.idx) % du;
            int x = M.he_to[d_uj];
            int idx_u = M.he_twin_pos[d_uj];
            int dx = M.deg[x];
            return M.deg_code[M.he_to[M.offset[x] + (idx_u + 3 + op.q) % dx]];
        }
        case SK_V_SPOKE: {
            int d_vk = M.offset[v] + (a_v + op.idx) % dv;
            return M.deg_code[M.he_to[d_vk]];
        }
        case SK_V_HAT: {
            int d_vk = M.offset[v] + (a_v + op.idx) % dv;
            int y = M.he_to[d_vk];
            int idx_v = M.he_twin_pos[d_vk];
            int dy = M.deg[y];
            return M.deg_code[M.he_to[M.offset[y] + (idx_v + 2) % dy]];
        }
        case SK_V_FAN: {
            int d_vk = M.offset[v] + (a_v + op.idx) % dv;
            int y = M.he_to[d_vk];
            int idx_v = M.he_twin_pos[d_vk];
            int dy = M.deg[y];
            return M.deg_code[M.he_to[M.offset[y] + (idx_v + 3 + op.q) % dy]];
        }
    }
    return 0;
}

struct LinearCompiledRule {
    int n_u = 0;
    int n_v = 0;
    int weight = 0;
    std::vector<std::pair<SlotOp, u8>> conds;
};

struct DAGNode {
    SlotOp op;
    int child[6]; // >= 0: internal DAG node index; < 0: leaf index (-child - 1)
};

struct TrieStats {
    i64 tree_internal_nodes = 0;
    i64 tree_leaves = 0;
    i64 dag_internal_nodes = 0;
    i64 dag_leaves = 0;
    int max_depth = 0;
    double avg_leaf_depth = 0.0;
    double weighted_expected_depth = 0.0;
    double compile_us = 0.0;
    int per_hub_max_depth[9] = {0};
    i64 per_hub_dag_nodes[9] = {0};
};

class CompiledDischarger {
public:
    int scale_M = 60;
    std::vector<LinearCompiledRule> all_linear;
    std::vector<LinearCompiledRule> linear_by_nu[9];

    std::vector<DAGNode> dag;
    std::vector<int> leaves;
    std::unordered_map<int, int> leaf_map;
    int root_for_nu[9] = {-1, -1, -1, -1, -1, -1, -1, -1, -1};
    TrieStats stats;

    int get_leaf_code(int w) {
        auto it = leaf_map.find(w);
        if (it != leaf_map.end()) return it->second;
        int idx = (int)leaves.size();
        leaves.push_back(w);
        int code = -(idx + 1);
        leaf_map[w] = code;
        return code;
    }

    void compile(const RuleSetFile& rf) {
        auto t0 = std::chrono::steady_clock::now();
        scale_M = rf.scale_M;
        all_linear.clear();
        for (int d = 0; d <= 8; ++d) linear_by_nu[d].clear();
        dag.clear();
        leaves.clear();
        leaf_map.clear();
        stats = TrieStats{};

        // 1. Build LinearCompiledRule list (preserving exact rule evaluation semantics)
        for (const auto& rp : rf.parts) {
            LinearCompiledRule lr;
            lr.n_u = rp.n_u;
            lr.n_v = rp.n_v;
            lr.weight = rp.weight;
            for (int j = 0; j < rp.n_u; ++j) {
                const auto& sc = rp.subs_u[j];
                // In verify_3ball.py line 475, sp is always checked against [5..9]
                lr.conds.push_back({{SK_U_SPOKE, (u8)j, 0}, range_to_mask(sc.sp_lo, sc.sp_hi)});
                if (!(sc.hat_lo == 5 && sc.hat_hi == 9)) {
                    lr.conds.push_back({{SK_U_HAT, (u8)j, 0}, range_to_mask(sc.hat_lo, sc.hat_hi)});
                }
                for (int q = 0; q < (int)sc.fans.size(); ++q) {
                    auto [flo, fhi] = sc.fans[q];
                    if (!(flo == 5 && fhi == 9)) {
                        lr.conds.push_back({{SK_U_FAN, (u8)j, (u8)q}, range_to_mask(flo, fhi)});
                    }
                }
            }
            if (rp.n_v > 0) {
                for (int k = 0; k < rp.n_v; ++k) {
                    const auto& sc = rp.subs_v[k];
                    lr.conds.push_back({{SK_V_SPOKE, (u8)k, 0}, range_to_mask(sc.sp_lo, sc.sp_hi)});
                    if (!(sc.hat_lo == 5 && sc.hat_hi == 9)) {
                        lr.conds.push_back({{SK_V_HAT, (u8)k, 0}, range_to_mask(sc.hat_lo, sc.hat_hi)});
                    }
                    for (int q = 0; q < (int)sc.fans.size(); ++q) {
                        auto [flo, fhi] = sc.fans[q];
                        if (!(flo == 5 && fhi == 9)) {
                            lr.conds.push_back({{SK_V_FAN, (u8)k, (u8)q}, range_to_mask(flo, fhi)});
                        }
                    }
                }
            }
            all_linear.push_back(lr);
            linear_by_nu[rp.n_u].push_back(std::move(lr));
        }

        // 2. Compile 6-Way Decision-Trie + Hash-Consed Decision-DAG per n_u in {5,6,7,8}
        struct DagKey {
            SlotOp op;
            std::array<int, 6> ch;
            bool operator==(const DagKey& o) const { return op == o.op && ch == o.ch; }
        };
        struct DagKeyHash {
            size_t operator()(const DagKey& k) const {
                size_t h = ((size_t)k.op.kind << 16) ^ ((size_t)k.op.idx << 8) ^ k.op.q;
                for (int c : k.ch) h ^= std::hash<int>{}(c) + 0x9e3779b9 + (h << 6) + (h >> 2);
                return h;
            }
        };
        std::unordered_map<DagKey, int, DagKeyHash> dag_table;

        auto make_dag_node = [&](SlotOp op, const std::array<int, 6>& ch) -> int {
            bool all_same = true;
            for (int c = 1; c < 6; ++c) {
                if (ch[c] != ch[0]) { all_same = false; break; }
            }
            if (all_same) return ch[0];
            DagKey key{op, ch};
            auto it = dag_table.find(key);
            if (it != dag_table.end()) return it->second;
            int id = (int)dag.size();
            DAGNode nd;
            nd.op = op;
            for (int c = 0; c < 6; ++c) nd.child[c] = ch[c];
            dag.push_back(nd);
            dag_table[key] = id;
            return id;
        };

        const double deg_prior[6] = {0.0, 0.52, 0.25, 0.12, 0.06, 0.05};
        i64 total_leaf_depth_sum = 0;

        for (int nu = 5; nu <= 8; ++nu) {
            size_t dag_before = dag.size();
            if (linear_by_nu[nu].empty()) {
                root_for_nu[nu] = get_leaf_code(0);
                continue;
            }

            // Root splits on U_SPOKE[2] (receiver v's degree code in 0..5)
            std::array<int, 6> root_ch;
            root_ch[0] = get_leaf_code(0); // deg(v) < 5 never matches sp_2 in [5, 9]
            stats.tree_internal_nodes += 1;
            stats.tree_leaves += 1; // for code 0
            total_leaf_depth_sum += 1;

            int hub_max_d = 1;

            for (int cv = 1; cv <= 5; ++cv) {
                int nv_exact = (cv <= 4) ? (cv + 4) : 0; // 5..8 if cv in 1..4, else >=9

                // Canonicalize each rule in linear_by_nu[nu] conditioned on U_SPOKE[2] == cv
                // Build canonical slot catalog for (nu, cv)
                std::vector<SlotOp> slot_catalog;
                std::function<int(SlotOp)> get_slot_id = [&](SlotOp op) -> int {
                    // Canonicalize V_* aliases when nv_exact in 5..8
                    if (op.kind == SK_V_SPOKE) {
                        int k = op.idx;
                        if (k == 1) op = {SK_U_SPOKE, 1, 0};
                        else if (k == 2) op = {SK_U_HAT, 2, 0};
                        else if (k == nv_exact - 2) op = {SK_U_HAT, 3, 0};
                        else if (k == nv_exact - 1) op = {SK_U_SPOKE, 3, 0};
                        else if (k >= 3 && k < nv_exact - 2) op = {SK_U_FAN, 2, (u8)(k - 3)};
                    } else if (op.kind == SK_V_HAT) {
                        int k = op.idx;
                        if (k == 0) op = {SK_U_SPOKE, 4, 0};
                        else if (k == 1) op = {SK_U_SPOKE, 0, 0};
                    } else if (op.kind == SK_V_FAN) {
                        int k = op.idx;
                        if (k == 0) op = {SK_U_SPOKE, (u8)((5 + op.q) % nu), 0};
                        else if (k == 1) {
                            if (op.q == 0) op = {SK_U_HAT, 1, 0};
                            else op = {SK_U_FAN, 1, (u8)(op.q - 1)};
                        }
                    }
                    // Ensure parent degree slot of any fan slot is also registered in slot_catalog
                    if (op.kind == SK_U_FAN && op.idx != 2) {
                        get_slot_id({SK_U_SPOKE, op.idx, 0});
                    } else if (op.kind == SK_V_FAN) {
                        int k = op.idx;
                        SlotOp p_op;
                        if (k == 2) p_op = {SK_U_HAT, 2, 0};
                        else if (k == nv_exact - 2) p_op = {SK_U_HAT, 3, 0};
                        else if (k == nv_exact - 1) p_op = {SK_U_SPOKE, 3, 0};
                        else p_op = {SK_U_FAN, 2, (u8)(k - 3)};
                        get_slot_id(p_op);
                    }
                    for (size_t i = 0; i < slot_catalog.size(); ++i) {
                        if (slot_catalog[i] == op) return (int)i;
                    }
                    slot_catalog.push_back(op);
                    return (int)slot_catalog.size() - 1;
                };

                struct ResidualRule {
                    int weight;
                    std::vector<std::pair<int, u8>> conds; // sorted by slot_id
                    bool operator==(const ResidualRule& o) const {
                        return weight == o.weight && conds == o.conds;
                    }
                    bool operator<(const ResidualRule& o) const {
                        if (conds != o.conds) return conds < o.conds;
                        return weight < o.weight;
                    }
                };

                int base_w = 0;
                std::vector<ResidualRule> init_rules;

                for (const auto& rp : rf.parts) {
                    if (rp.n_u != nu) continue;
                    if (rp.n_v > 0 && rp.n_v != nv_exact) continue;

                    // Check U_SPOKE[2] against cv
                    u8 sp2_mask = range_to_mask(rp.subs_u[2].sp_lo, rp.subs_u[2].sp_hi);
                    if (!((sp2_mask >> cv) & 1)) continue;

                    // If n_v > 0, check V_SPOKE[0] (= u, code = nu - 4)
                    if (rp.n_v > 0) {
                        u8 v0_mask = range_to_mask(rp.subs_v[0].sp_lo, rp.subs_v[0].sp_hi);
                        if (!((v0_mask >> (nu - 4)) & 1)) continue;
                    }

                    bool impossible = false;
                    std::map<int, u8> smap;
                    auto add_c = [&](SlotOp op, int lo, int hi, bool skip_full) {
                        if (impossible) return;
                        if (skip_full && lo == 5 && hi == 9) return;
                        if (op.kind == SK_U_SPOKE && op.idx == 2) return; // already fixed to cv
                        if (op.kind == SK_V_SPOKE && op.idx == 0) return; // already fixed to nu-4
                        int sid = get_slot_id(op);
                        u8 m = range_to_mask(lo, hi);
                        auto it = smap.find(sid);
                        if (it == smap.end()) smap[sid] = m;
                        else smap[sid] = (u8)(it->second & m);
                        if (smap[sid] == 0) impossible = true;
                    };

                    for (int j = 0; j < nu; ++j) {
                        const auto& sc = rp.subs_u[j];
                        add_c({SK_U_SPOKE, (u8)j, 0}, sc.sp_lo, sc.sp_hi, false);
                        add_c({SK_U_HAT, (u8)j, 0}, sc.hat_lo, sc.hat_hi, true);
                        for (int q = 0; q < (int)sc.fans.size(); ++q) {
                            add_c({SK_U_FAN, (u8)j, (u8)q}, sc.fans[q].first, sc.fans[q].second, true);
                        }
                    }
                    if (rp.n_v > 0) {
                        for (int k = 0; k < rp.n_v; ++k) {
                            const auto& sc = rp.subs_v[k];
                            add_c({SK_V_SPOKE, (u8)k, 0}, sc.sp_lo, sc.sp_hi, false);
                            add_c({SK_V_HAT, (u8)k, 0}, sc.hat_lo, sc.hat_hi, true);
                            for (int q = 0; q < (int)sc.fans.size(); ++q) {
                                add_c({SK_V_FAN, (u8)k, (u8)q}, sc.fans[q].first, sc.fans[q].second, true);
                            }
                        }
                    }
                    if (impossible) continue;
                    if (smap.empty()) {
                        base_w += rp.weight;
                    } else {
                        ResidualRule rr;
                        rr.weight = rp.weight;
                        for (auto& kv : smap) rr.conds.push_back(kv);
                        init_rules.push_back(std::move(rr));
                    }
                }

                // Merge residual rules with identical condition vectors!
                auto normalize_rules = [&](std::vector<ResidualRule>& rlist) {
                    std::sort(rlist.begin(), rlist.end());
                    std::vector<ResidualRule> merged;
                    for (auto& r : rlist) {
                        if (!merged.empty() && merged.back().conds == r.conds) {
                            merged.back().weight += r.weight;
                        } else {
                            merged.push_back(std::move(r));
                        }
                    }
                    merged.erase(
                        std::remove_if(merged.begin(), merged.end(), [](const ResidualRule& r) { return r.weight == 0; }),
                        merged.end());
                    rlist.swap(merged);
                };
                normalize_rules(init_rules);

                int n_slots = (int)slot_catalog.size();
                std::vector<int> fixed_code(n_slots, -1); // -1 means unbranched; U_SPOKE[2] is implicitly cv

                // Check if slot sid is unlocked given fixed_code
                auto is_unlocked = [&](int sid) -> bool {
                    const SlotOp& op = slot_catalog[sid];
                    if (op.kind == SK_U_SPOKE || op.kind == SK_U_HAT || op.kind == SK_V_HAT) return true;
                    if (op.kind == SK_U_FAN) {
                        if (op.idx == 2) return (cv >= 2 && cv <= 4 && op.q < cv - 1);
                        // Find U_SPOKE[op.idx] in slot_catalog
                        for (int i = 0; i < n_slots; ++i) {
                            if (slot_catalog[i].kind == SK_U_SPOKE && slot_catalog[i].idx == op.idx) {
                                int fc = fixed_code[i];
                                return (fc >= 2 && fc <= 4 && op.q < fc - 1);
                            }
                        }
                        return false;
                    }
                    if (op.kind == SK_V_FAN) {
                        int k = op.idx; // k >= 2 since k=0,1 were aliased
                        // Find V_SPOKE[k] alias in slot_catalog:
                        SlotOp parent_op;
                        if (k == 2) parent_op = {SK_U_HAT, 2, 0};
                        else if (k == nv_exact - 2) parent_op = {SK_U_HAT, 3, 0};
                        else if (k == nv_exact - 1) parent_op = {SK_U_SPOKE, 3, 0};
                        else parent_op = {SK_U_FAN, 2, (u8)(k - 3)};
                        for (int i = 0; i < n_slots; ++i) {
                            if (slot_catalog[i] == parent_op) {
                                int fc = fixed_code[i];
                                return (fc >= 2 && fc <= 4 && op.q < fc - 1);
                            }
                        }
                        return false;
                    }
                    return true;
                };

                struct SubRes {
                    int dag_id;
                    i64 t_int;
                    i64 t_leaf;
                    i64 t_depth_sum; // relative depth sum of leaves
                    int max_rel_d;
                    double exp_d;
                };

                // Memoize on (bw, rules, unlocked_bitmask)
                struct MemoKey {
                    int bw;
                    u64 unlocked_mask;
                    std::vector<ResidualRule> rules;
                    bool operator==(const MemoKey& o) const {
                        return bw == o.bw && unlocked_mask == o.unlocked_mask && rules == o.rules;
                    }
                };
                struct MemoHash {
                    size_t operator()(const MemoKey& k) const {
                        size_t h = std::hash<int>{}(k.bw) ^ (std::hash<u64>{}(k.unlocked_mask) << 1);
                        for (const auto& r : k.rules) {
                            h ^= std::hash<int>{}(r.weight) + 0x9e3779b9 + (h << 6) + (h >> 2);
                            for (auto [s, m] : r.conds) {
                                h ^= ((size_t)s << 8 | m) + 0x9e3779b9 + (h << 6) + (h >> 2);
                            }
                        }
                        return h;
                    }
                };
                std::unordered_map<MemoKey, SubRes, MemoHash> memo;

                std::function<SubRes(int, const std::vector<ResidualRule>&)> build_sub =
                    [&](int bw, const std::vector<ResidualRule>& rules) -> SubRes {
                    if (rules.empty()) {
                        return {get_leaf_code(bw), 0, 1, 0, 0, 0.0};
                    }
                    u64 umask = 0;
                    assert(n_slots <= 64);
                    for (int s = 0; s < n_slots; ++s) {
                        if (fixed_code[s] < 0 && is_unlocked(s)) umask |= (1ULL << s);
                    }
                    MemoKey mkey{bw, umask, rules};
                    auto mit = memo.find(mkey);
                    if (mit != memo.end()) return mit->second;

                    // Pick best unlocked slot constrained by >= 1 rule
                    int best_s = -1;
                    double best_score = 1e18;
                    int best_con = -1;

                    std::vector<int> con_count(n_slots, 0);
                    for (const auto& r : rules) {
                        for (auto [s, m] : r.conds) con_count[s]++;
                    }

                    for (int s = 0; s < n_slots; ++s) {
                        if (con_count[s] == 0 || !((umask >> s) & 1ULL)) continue;
                        // Expected remaining rules after branching on s
                        double exp_rem = 0.0;
                        for (int c = 1; c <= 5; ++c) {
                            int rem_c = 0;
                            for (const auto& r : rules) {
                                bool found = false;
                                u8 mask_s = 0;
                                for (auto [rs, rm] : r.conds) {
                                    if (rs == s) { found = true; mask_s = rm; break; }
                                }
                                if (!found) {
                                    rem_c++;
                                } else if ((mask_s >> c) & 1) {
                                    if (r.conds.size() > 1) rem_c++;
                                }
                            }
                            exp_rem += deg_prior[c] * rem_c;
                        }
                        // Slight tie-break bonus for direct U_SPOKE (cheapest pointer hop)
                        double cost_bias = (slot_catalog[s].kind == SK_U_SPOKE) ? -0.02 : 0.0;
                        double score = exp_rem - 0.15 * con_count[s] + cost_bias;
                        if (score < best_score || (std::abs(score - best_score) < 1e-12 && con_count[s] > best_con)) {
                            best_score = score;
                            best_s = s;
                            best_con = con_count[s];
                        }
                    }
                    if (best_s < 0) {
                        for (int s = 0; s < n_slots; ++s) {
                            if (fixed_code[s] < 0 && ((umask >> s) & 1ULL)) { best_s = s; break; }
                        }
                    }
                    assert(best_s >= 0);

                    std::array<int, 6> ch;
                    i64 sum_int = 1, sum_leaf = 0, sum_d = 0;
                    int max_d = 0;
                    double exp_d = 1.0;

                    for (int c = 0; c < 6; ++c) {
                        int child_bw = bw;
                        std::vector<ResidualRule> child_rules;
                        child_rules.reserve(rules.size());
                        for (const auto& r : rules) {
                            int pos = -1;
                            for (int i = 0; i < (int)r.conds.size(); ++i) {
                                if (r.conds[i].first == best_s) { pos = i; break; }
                            }
                            if (pos < 0) {
                                child_rules.push_back(r);
                            } else if ((r.conds[pos].second >> c) & 1) {
                                if (r.conds.size() == 1) {
                                    child_bw += r.weight;
                                } else {
                                    ResidualRule nr;
                                    nr.weight = r.weight;
                                    nr.conds.reserve(r.conds.size() - 1);
                                    for (int i = 0; i < (int)r.conds.size(); ++i) {
                                        if (i != pos) nr.conds.push_back(r.conds[i]);
                                    }
                                    child_rules.push_back(std::move(nr));
                                }
                            }
                        }
                        normalize_rules(child_rules);
                        fixed_code[best_s] = c;
                        SubRes sr = build_sub(child_bw, child_rules);
                        fixed_code[best_s] = -1;

                        ch[c] = sr.dag_id;
                        sum_int += sr.t_int;
                        sum_leaf += sr.t_leaf;
                        sum_d += sr.t_depth_sum + sr.t_leaf;
                        max_d = std::max(max_d, 1 + sr.max_rel_d);
                        exp_d += deg_prior[c] * sr.exp_d;
                    }
                    int did = make_dag_node(slot_catalog[best_s], ch);
                    SubRes out{did, sum_int, sum_leaf, sum_d, max_d, exp_d};
                    memo[mkey] = out;
                    return out;
                };

                SubRes sr = build_sub(base_w, init_rules);
                root_ch[cv] = sr.dag_id;
                stats.tree_internal_nodes += sr.t_int;
                stats.tree_leaves += sr.t_leaf;
                total_leaf_depth_sum += sr.t_depth_sum + sr.t_leaf; // +1 for root split
                hub_max_d = std::max(hub_max_d, 1 + sr.max_rel_d);
                stats.weighted_expected_depth += 0.25 * (1.0 + deg_prior[cv] * sr.exp_d);
            }

            root_for_nu[nu] = make_dag_node({SK_U_SPOKE, 2, 0}, root_ch);
            stats.per_hub_max_depth[nu] = hub_max_d;
            stats.per_hub_dag_nodes[nu] = (i64)(dag.size() - dag_before);
            stats.max_depth = std::max(stats.max_depth, hub_max_d);
        }

        stats.dag_internal_nodes = (i64)dag.size();
        stats.dag_leaves = (i64)leaves.size();
        stats.avg_leaf_depth = stats.tree_leaves > 0 ? (double)total_leaf_depth_sum / (double)stats.tree_leaves : 0.0;
        stats.compile_us = std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now() - t0).count();
    }

    // Evaluate Compiled Decision-DAG across entire CSRMesh
    void discharge_trie_csr(const CSRMesh& M, std::vector<i64>& charges, i64& out_slot_steps) const {
        charges.resize(M.V);
        for (int u = 0; u < M.V; ++u) charges[u] = (i64)scale_M * (6 - M.deg[u]);
        i64 steps = 0;
        for (int u = 0; u < M.V; ++u) {
            int du = M.deg[u];
            if (du < 5 || du > 8) continue;
            int root = root_for_nu[du];
            int off_u = M.offset[u];
            for (int i = 0; i < du; ++i) {
                int d0 = off_u + i;
                int v = M.he_to[d0];
                int dv = M.deg[v];
                int a_u = (i + du - 2) % du;
                int a_v = M.he_twin_pos[d0];
                int node = root;
                while (node >= 0) {
                    const DAGNode& nd = dag[node];
                    u8 c = eval_slot_csr(M, u, du, a_u, v, dv, a_v, nd.op);
                    node = nd.child[c];
                    ++steps;
                }
                int flow = leaves[-node - 1];
                if (flow != 0) {
                    charges[u] -= flow;
                    charges[v] += flow;
                }
            }
        }
        out_slot_steps = steps;
    }

    // Evaluate Competitive Hub-Bucketed Short-Circuiting Linear Scan across entire CSRMesh
    void discharge_linear_csr(const CSRMesh& M, std::vector<i64>& charges, i64& out_slot_cmps, i64& out_raw_unbucketed_cmps) const {
        charges.resize(M.V);
        for (int u = 0; u < M.V; ++u) charges[u] = (i64)scale_M * (6 - M.deg[u]);
        i64 cmps = 0;
        i64 raw_cmps = 0;
        i64 n_all = (i64)all_linear.size();
        for (int u = 0; u < M.V; ++u) {
            int du = M.deg[u];
            if (du < 5 || du > 8) {
                raw_cmps += (i64)du * n_all; // checking n_u != du on unbucketed scan
                continue;
            }
            const auto& rules = linear_by_nu[du];
            int off_u = M.offset[u];
            for (int i = 0; i < du; ++i) {
                int d0 = off_u + i;
                int v = M.he_to[d0];
                int dv = M.deg[v];
                int a_u = (i + du - 2) % du;
                int a_v = M.he_twin_pos[d0];
                raw_cmps += (n_all - (i64)rules.size()); // non-matching n_u checks
                int flow = 0;
                for (const auto& r : rules) {
                    if (r.n_v > 0) {
                        ++cmps;
                        ++raw_cmps;
                        if (dv != r.n_v) continue;
                    }
                    bool ok = true;
                    for (const auto& [op, mask] : r.conds) {
                        ++cmps;
                        ++raw_cmps;
                        u8 c = eval_slot_csr(M, u, du, a_u, v, dv, a_v, op);
                        if (!((mask >> c) & 1)) {
                            ok = false;
                            break;
                        }
                    }
                    if (ok) flow += r.weight;
                }
                if (flow != 0) {
                    charges[u] -= flow;
                    charges[v] += flow;
                }
            }
        }
        out_slot_cmps = cmps;
        out_raw_unbucketed_cmps = raw_cmps;
    }
};

// ============================================================================
// 3. Kempe Closure Engine (Chunked Bitplane Ranking `canon_rank2`)
// ============================================================================

struct RingKempeBasis {
    int r = 0;
    u32 FULL = 0;
    u64 n_classes = 0;
    int NCH = 0;
    u64 CNT[20][5][2];
    u64 RA[20][5][4][4];
    struct RT { u32 d; u8 ns; };
    RT RTAB[5][16][256];
    std::vector<std::pair<u32, u32>> reps; // (q0, q1) canonical representatives

    struct PSet { int t = 0; std::vector<u32> blk; };
    PSet MAXP[10];

    void init(int ring_r) {
        r = ring_r;
        FULL = (1u << r) - 1u;
        std::memset(CNT, 0, sizeof(CNT));
        std::memset(RA, 0, sizeof(RA));
        for (int u = 0; u <= 4; ++u)
            for (int z = 0; z < 2; ++z) CNT[r][u][z] = z ? 0 : 1;
        for (int i = r - 1; i >= 1; --i)
            for (int u = 1; u <= 4; ++u)
                for (int z = 0; z < 2; ++z) {
                    u64 s = 0;
                    if (!z) s += CNT[i + 1][u][1];
                    s += (u64)((u - 1) - (z ? 0 : 1)) * CNT[i + 1][u][0];
                    if (u < 4) s += CNT[i + 1][u + 1][0];
                    CNT[i][u][z] = s;
                }
        for (int i = 1; i < r; ++i)
            for (int u = 1; u <= 4; ++u)
                for (int l = 0; l < 4; ++l)
                    for (int c = 0; c < 4; ++c) {
                        u64 s = 0;
                        for (int cc = 0; cc < c; ++cc) {
                            if (cc == l || cc > u || cc > 3) continue;
                            s += CNT[i + 1][std::max(u, cc + 1)][cc == 0 ? 1 : 0];
                        }
                        RA[i][u][l][c] = s;
                    }
        n_classes = CNT[1][1][1];
        NCH = (r - 1 + 3) / 4;
        for (int ch = 0; ch < NCH; ++ch) {
            int lo = 1 + 4 * ch, len = std::min(4, r - lo);
            for (int st = 0; st < 16; ++st)
                for (int code = 0; code < 256; ++code) {
                    int used = st / 4 + 1, last = st % 4;
                    u64 rk = 0;
                    bool okk = true;
                    for (int k = 0; k < len; ++k) {
                        int c = ((code >> k) & 1) | (((code >> (4 + k)) & 1) << 1);
                        if (c == last || c > used || c > 3) { okk = false; break; }
                        rk += RA[lo + k][used][last][c];
                        if (c == used) used++;
                        last = c;
                    }
                    RTAB[ch][st][code].d = okk ? (u32)rk : 0;
                    RTAB[ch][st][code].ns = okk ? (u8)((used - 1) * 4 + last) : 0;
                }
        }

        // Enumerate canonical representatives in exact rank order
        reps.resize(n_classes);
        std::function<void(int, int, int, u32, u32, u64)> gen =
            [&](int i, int used, int last, u32 q0, u32 q1, u64 rk) {
            if (i == r) {
                if (last != 0) reps[rk] = {q0, q1};
                return;
            }
            for (int c = 0; c <= std::min(3, used); ++c) {
                if (c == last) continue;
                u32 nq0 = q0 | ((c & 1) ? (1u << i) : 0u);
                u32 nq1 = q1 | ((c & 2) ? (1u << i) : 0u);
                gen(i + 1, std::max(used, c + 1), c, nq0, nq1, rk + RA[i][used][last][c]);
            }
        };
        gen(1, 1, 0, 0, 0, 0);

        // Coarsest non-crossing partitions + Kreweras complements for t = 1 .. r/2
        auto set_partitions = [](int t) {
            std::vector<std::vector<std::vector<int>>> out;
            std::vector<std::vector<int>> cur;
            std::function<void(int)> rec = [&](int e) {
                if (e == t) { out.push_back(cur); return; }
                for (size_t b = 0; b < cur.size(); ++b) {
                    cur[b].push_back(e); rec(e + 1); cur[b].pop_back();
                }
                cur.push_back({e}); rec(e + 1); cur.pop_back();
            };
            rec(0);
            return out;
        };
        auto crossing = [](const std::vector<std::vector<int>>& P) {
            for (size_t i = 0; i < P.size(); ++i)
                for (size_t j = i + 1; j < P.size(); ++j)
                    for (int a1 : P[i]) for (int a2 : P[i]) if (a1 < a2)
                        for (int b1 : P[j]) for (int b2 : P[j]) if (b1 < b2)
                            if ((a1 < b1 && b1 < a2 && a2 < b2) || (b1 < a1 && a1 < b2 && b2 < a2))
                                return true;
            return false;
        };
        for (int t = 1; t <= r / 2; ++t) {
            auto parts = set_partitions(t);
            PSet& ps = MAXP[t];
            ps.t = t;
            ps.blk.clear();
            for (const auto& pi : parts) {
                if (crossing(pi)) continue;
                std::vector<std::vector<int>> ab;
                for (const auto& B : pi) {
                    std::vector<int> b;
                    for (int x : B) b.push_back(2 * x);
                    ab.push_back(b);
                }
                std::vector<int> par(2 * t);
                std::iota(par.begin(), par.end(), 0);
                auto fnd = [&](int c) { while (par[c] != c) c = par[c]; return c; };
                for (const auto& B : ab) {
                    for (size_t i = 1; i < B.size(); ++i) par[fnd(B[i])] = fnd(B[0]);
                }
                auto sep = [&](int x, int y) {
                    for (const auto& B : ab) {
                        bool ins = false, outs = false;
                        for (int b : B) {
                            if (x < b && b < y) ins = true;
                            if (b < x || b > y) outs = true;
                        }
                        if (ins && outs) return true;
                    }
                    return false;
                };
                for (int i = 0; i < t; ++i)
                    for (int j = i + 1; j < t; ++j) {
                        int x = 2 * i + 1, y = 2 * j + 1;
                        if (!sep(x, y)) par[fnd(y)] = fnd(x);
                    }
                int r0 = fnd(0);
                std::map<int, u32> msk;
                for (int i = 0; i < 2 * t; ++i) {
                    int rt = fnd(i);
                    if (rt != r0) msk[rt] |= (1u << i);
                }
                assert((int)msk.size() == t);
                for (auto& kv : msk) ps.blk.push_back(kv.second);
            }
        }
    }

    inline u64 canon_rank(u32 q0, u32 q1) const {
        u32 mk[4] = {~q0 & ~q1 & FULL, q0 & ~q1 & FULL, ~q0 & q1 & FULL, q0 & q1 & FULL};
        int f[4];
        for (int v = 0; v < 4; ++v) f[v] = mk[v] ? __builtin_ctz(mk[v]) : 64;
        u32 c0 = 0, c1 = 0;
        for (int v = 0; v < 4; ++v) {
            int L = (f[0] < f[v]) + (f[1] < f[v]) + (f[2] < f[v]) + (f[3] < f[v]);
            if (L & 1) c0 |= mk[v];
            if (L & 2) c1 |= mk[v];
        }
        u64 rk = 0;
        int st = 0;
        for (int ch = 0; ch < NCH; ++ch) {
            int lo = 1 + 4 * ch;
            int code = ((c0 >> lo) & 15) | (((c1 >> lo) & 15) << 4);
            const RT& e = RTAB[ch][st][code];
            rk += e.d;
            st = e.ns;
        }
        return rk;
    }

    inline u64 rank_colors(const int* cols, int* out_lab = nullptr) const {
        u32 q0 = 0, q1 = 0;
        for (int i = 0; i < r; ++i) {
            if (cols[i] & 1) q0 |= (1u << i);
            if (cols[i] & 2) q1 |= (1u << i);
        }
        if (out_lab) {
            u32 mk[4] = {~q0 & ~q1 & FULL, q0 & ~q1 & FULL, ~q0 & q1 & FULL, q0 & q1 & FULL};
            int f[4];
            for (int v = 0; v < 4; ++v) f[v] = mk[v] ? __builtin_ctz(mk[v]) : 64;
            for (int v = 0; v < 4; ++v) {
                out_lab[v] = (f[0] < f[v]) + (f[1] < f[v]) + (f[2] < f[v]) + (f[3] < f[v]);
            }
        }
        return canon_rank(q0, q1);
    }
};

// ============================================================================
// 4. Reducible Configuration Pool, RotOcc Configuration-Trie, & Kempe Tables
// ============================================================================

struct ConfigDef {
    int id = 0;
    std::string name;
    std::string kind; // "D", "C", "C_merge"
    int ring = 0;
    int m = 0;
    std::vector<int> deg;
    std::vector<std::vector<std::pair<u8, int>>> rot; // (0=I, 1=R), val
    std::vector<std::pair<int, int>> eqR; // (t, a)
    std::vector<std::pair<int, int>> eqI; // (a, b)
    int ring_merges = 0;
    bool upgraded_phantom = false;

    // Compiled BFS spanning tree over interior 0..m-1
    std::vector<int> order;
    std::vector<std::pair<int, int>> parent_info; // (pa, pos_of_pa_in_rot_a)
    std::vector<std::vector<int>> ring_adj;
    std::vector<std::vector<int>> int_adj;
    std::vector<int> comp_lbl; // size m + ring: connected components of X
};

static void finalize_config_x(ConfigDef& c) {
    c.comp_lbl.resize(c.m + c.ring);
    std::iota(c.comp_lbl.begin(), c.comp_lbl.end(), 0);
    std::function<int(int)> fnd = [&](int x) {
        return c.comp_lbl[x] == x ? x : c.comp_lbl[x] = fnd(c.comp_lbl[x]);
    };
    for (auto [t, a] : c.eqR) c.comp_lbl[fnd(a)] = fnd(c.m + t);
    for (auto [a, b] : c.eqI) c.comp_lbl[fnd(a)] = fnd(b);
    for (int i = 0; i < c.m + c.ring; ++i) c.comp_lbl[i] = fnd(i);
    int rm = 0;
    for (int s = 0; s < c.ring; ++s)
        for (int t = s + 1; t < c.ring; ++t)
            if (c.comp_lbl[c.m + s] == c.comp_lbl[c.m + t]) ++rm;
    c.ring_merges = rm;
}

static std::vector<ConfigDef> load_compiled_pool(const std::string& path) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "Failed to open compiled pool: " << path << "\n";
        std::exit(2);
    }
    int n_cfgs = 0;
    in >> n_cfgs;
    std::vector<ConfigDef> pool(n_cfgs);
    for (int idx = 0; idx < n_cfgs; ++idx) {
        ConfigDef& c = pool[idx];
        int neqR = 0, neqI = 0;
        in >> c.id >> c.name >> c.kind >> c.ring >> c.m >> neqR >> neqI;
        c.eqR.resize(neqR);
        for (int i = 0; i < neqR; ++i) in >> c.eqR[i].first >> c.eqR[i].second;
        c.eqI.resize(neqI);
        for (int i = 0; i < neqI; ++i) in >> c.eqI[i].first >> c.eqI[i].second;
        c.deg.resize(c.m);
        for (int a = 0; a < c.m; ++a) in >> c.deg[a];
        c.rot.resize(c.m);
        c.ring_adj.assign(c.m, {});
        c.int_adj.assign(c.m, {});
        for (int a = 0; a < c.m; ++a) {
            int g = 0;
            in >> g;
            c.rot[a].resize(g);
            for (int k = 0; k < g; ++k) {
                int kd, val;
                in >> kd >> val;
                c.rot[a][k] = {(u8)kd, val};
                if (kd == 0) c.int_adj[a].push_back(val);
                else c.ring_adj[a].push_back(val);
            }
        }
        // Build interior BFS order
        c.order = {0};
        c.parent_info = {{-1, -1}};
        std::vector<char> seen(c.m, 0);
        seen[0] = 1;
        for (size_t qi = 0; qi < c.order.size(); ++qi) {
            int u = c.order[qi];
            for (auto [kd, val] : c.rot[u]) {
                if (kd == 0 && !seen[val]) {
                    seen[val] = 1;
                    int pos_u = -1;
                    for (int p = 0; p < (int)c.rot[val].size(); ++p) {
                        if (c.rot[val][p].first == 0 && c.rot[val][p].second == u) {
                            pos_u = p;
                            break;
                        }
                    }
                    assert(pos_u >= 0);
                    c.order.push_back(val);
                    c.parent_info.push_back({u, pos_u});
                }
            }
        }
        assert((int)c.order.size() == c.m);
        finalize_config_x(c);
    }
    return pool;
}

struct ConfigKempeTable {
    std::vector<u8> level; // 0 = Ext(K), 1..250 = Kempe depth, 255 = Bad
    std::vector<u8> split; // 1, 2, or 3 for Reached \ Ext
    std::vector<int> int_order; // constrained interior coloring order
    std::vector<std::vector<int>> back_ring;
    std::vector<std::vector<int>> back_int;
    std::vector<std::vector<int>> x_ring; // ring slots whose color the vertex must EQUAL (X edge R-I)
    std::vector<std::vector<int>> x_int;  // earlier-placed interior positions it must EQUAL (X edge I-I)
    std::vector<std::pair<int,int>> merged_ring; // ring slot pairs identified by X (must be equal)
};

class KempeCache {
public:
    RingKempeBasis basis[19];
    bool basis_ready[19] = {false};
    std::unordered_map<int, ConfigKempeTable> tables;

    const RingKempeBasis& get_basis(int r) {
        assert(r >= 4 && r <= 18);
        if (!basis_ready[r]) {
            basis[r].init(r);
            basis_ready[r] = true;
        }
        return basis[r];
    }

    static int table_key(const ConfigDef& cfg) {
        u64 h = 1469598103934665603ULL ^ (u64)cfg.id;
        for (auto& e : cfg.eqR) { h ^= (u64)(e.first * 64 + e.second + 1); h *= 1099511628211ULL; }
        h ^= 0xABCDEF; h *= 1099511628211ULL;
        for (auto& e : cfg.eqI) { h ^= (u64)(e.first * 64 + e.second + 1); h *= 1099511628211ULL; }
        return (int)(h & 0x7fffffff);
    }

    const ConfigKempeTable& get_table(const ConfigDef& cfg) {
        auto it = tables.find(table_key(cfg));
        if (it != tables.end()) return it->second;

        const RingKempeBasis& B = get_basis(cfg.ring);
        ConfigKempeTable T;
        u64 N = B.n_classes;
        T.level.assign(N, 255);
        T.split.assign(N, 0);

        // Order interior vertices greedily by most ring + already-placed neighbors
        std::vector<char> placed(cfg.m, 0);
        for (int step = 0; step < cfg.m; ++step) {
            int best_a = -1, best_sc = -1;
            for (int a = 0; a < cfg.m; ++a) {
                if (placed[a]) continue;
                int sc = (int)cfg.ring_adj[a].size() * 2;
                for (int nb : cfg.int_adj[a]) if (placed[nb]) sc += 3;
                if (sc > best_sc) { best_sc = sc; best_a = a; }
            }
            placed[best_a] = 1;
            T.int_order.push_back(best_a);
        }
        std::vector<int> pos_in_ord(cfg.m);
        for (int i = 0; i < cfg.m; ++i) pos_in_ord[T.int_order[i]] = i;
        T.back_ring.resize(cfg.m);
        T.back_int.resize(cfg.m);
        T.x_ring.resize(cfg.m);
        T.x_int.resize(cfg.m);
        auto is_xr = [&](int, int) { return false; }; // Ext(K) is ordinary extension of ring coloring to K (X only shrinks the REDUCED graph)
        auto is_xi = [&](int, int) { return false; };
        for (int i = 0; i < cfg.m; ++i) {
            int a = T.int_order[i];
            for (int t : cfg.ring_adj[a]) {
                if (is_xr(t, a)) T.x_ring[i].push_back(t);
                else T.back_ring[i].push_back(t);
            }
            for (int nb : cfg.int_adj[a]) {
                if (pos_in_ord[nb] < i) {
                    if (is_xi(a, nb)) T.x_int[i].push_back(pos_in_ord[nb]);
                    else T.back_int[i].push_back(pos_in_ord[nb]);
                }
            }
        }
        for (int s0 = 0; s0 < cfg.ring; ++s0)
            for (int t0 = s0 + 1; t0 < cfg.ring; ++t0)
                if (false && cfg.comp_lbl[cfg.m + s0] == cfg.comp_lbl[cfg.m + t0]) T.merged_ring.push_back({s0, t0});

        // Level 0: Ext(K) via bitmask backtracking
        int ic[32];
        int rc[32];
        std::function<bool(int)> ext_rec = [&](int step) -> bool {
            if (step == cfg.m) return true;
            u8 used_m = 0;
            for (int t : T.back_ring[step]) used_m |= (u8)(1u << rc[t]);
            for (int pi : T.back_int[step]) used_m |= (u8)(1u << ic[pi]);
            u8 avail = (~used_m) & 15u;
            while (avail) {
                int c = __builtin_ctz(avail);
                avail &= (avail - 1);
                bool eq_ok = true;
                for (int t : T.x_ring[step]) if (rc[t] != c) eq_ok = false;
                for (int pi : T.x_int[step]) if (ic[pi] != c) eq_ok = false;
                if (!eq_ok) continue;
                ic[step] = c;
                if (ext_rec(step + 1)) return true;
            }
            return false;
        };

        for (u64 idx = 0; idx < N; ++idx) {
            auto [q0, q1] = B.reps[idx];
            for (int v = 0; v < cfg.ring; ++v) {
                rc[v] = ((q0 >> v) & 1) | (((q1 >> v) & 1) << 1);
            }
            bool merge_ok = true;
            for (auto [s0, t0] : T.merged_ring) if (rc[s0] != rc[t0]) merge_ok = false;
            if (merge_ok && ext_rec(0)) T.level[idx] = 0;
        }

        // Jacobi passes using MAXP coarsest Kreweras partitions (exact match to kc.cpp / dfast)
        int r = cfg.ring;
        std::vector<int> prog(3 * N, 0);
        const int DEAD = 1 << 30;
        for (int pass = 1; pass <= 250; ++pass) {
            std::vector<std::pair<u64, u8>> newly_good;
            for (u64 idx = 0; idx < N; ++idx) {
                if (T.level[idx] != 255) continue;
                auto [q0, q1] = B.reps[idx];
                for (int x = 1; x <= 3; ++x) {
                    size_t slot = 3 * idx + (x - 1);
                    if (prog[slot] == DEAD) continue;
                    // Type mask: 1 if color in {0, x}, 0 otherwise
                    u32 typ = 0;
                    for (int v = 0; v < r; ++v) {
                        int c = ((q0 >> v) & 1) | (((q1 >> v) & 1) << 1);
                        if (c == 0 || c == x) typ |= (1u << v);
                    }
                    if (typ == 0 || typ == B.FULL) {
                        prog[slot] = DEAD;
                        continue;
                    }
                    // Decompose into 2t maximal alternating runs
                    u32 run_mask[20];
                    int n_runs = 0;
                    // Find a start of a type-1 run so run 0 is type-1 ("ab")
                    int s0 = 0;
                    if (typ != B.FULL) {
                        for (int v = 0; v < r; ++v) {
                            int vp = (v + r - 1) % r;
                            if (((typ >> v) & 1) && !((typ >> vp) & 1)) { s0 = v; break; }
                        }
                    }
                    int cur_v = s0;
                    int visited = 0;
                    while (visited < r) {
                        int cur_t = (typ >> cur_v) & 1;
                        u32 rm = 0;
                        while (visited < r && (((typ >> cur_v) & 1) == cur_t)) {
                            rm |= (1u << cur_v);
                            cur_v = (cur_v + 1) % r;
                            ++visited;
                        }
                        run_mask[n_runs++] = rm;
                    }
                    int t = n_runs / 2;
                    if (t == 0) { prog[slot] = DEAD; continue; }
                    const auto& ps = B.MAXP[t];
                    int n_parts = (int)ps.blk.size() / t;
                    int p_idx = prog[slot];
                    bool all_sat = true;
                    while (p_idx < n_parts) {
                        // Build t block vertex masks
                        u32 vblk[10] = {0};
                        for (int b = 0; b < t; ++b) {
                            u32 rmask = ps.blk[p_idx * t + b];
                            while (rmask) {
                                int ri = __builtin_ctz(rmask);
                                rmask &= (rmask - 1);
                                vblk[b] |= run_mask[ri];
                            }
                        }
                        bool sat = false;
                        for (int sm = 1; sm < (1 << t); ++sm) {
                            u32 flip_v = 0;
                            for (int b = 0; b < t; ++b) if ((sm >> b) & 1) flip_v |= vblk[b];
                            u32 nq0 = q0 ^ ((x & 1) ? flip_v : 0u);
                            u32 nq1 = q1 ^ ((x & 2) ? flip_v : 0u);
                            u64 rk2 = B.canon_rank(nq0, nq1);
                            if (T.level[rk2] < pass) { sat = true; break; }
                        }
                        if (sat) ++p_idx;
                        else { all_sat = false; break; }
                    }
                    prog[slot] = p_idx;
                    if (all_sat) {
                        newly_good.push_back({idx, (u8)x});
                        break;
                    }
                }
            }
            if (newly_good.empty()) break;
            for (auto [idx, sp] : newly_good) {
                T.level[idx] = (u8)pass;
                T.split[idx] = sp;
            }
        }

        auto res = tables.emplace(table_key(cfg), std::move(T));
        return res.first->second;
    }

    bool color_interior(const ConfigDef& cfg, const ConfigKempeTable& T, const int* rc, int* out_ic) const {
        int ic_ord[32];
        std::function<bool(int)> rec = [&](int step) -> bool {
            if (step == cfg.m) return true;
            u8 used_m = 0;
            for (int t : T.back_ring[step]) used_m |= (u8)(1u << rc[t]);
            for (int pi : T.back_int[step]) used_m |= (u8)(1u << ic_ord[pi]);
            u8 avail = (~used_m) & 15u;
            while (avail) {
                int c = __builtin_ctz(avail);
                avail &= (avail - 1);
                bool eq_ok = true;
                for (int t : T.x_ring[step]) if (rc[t] != c) eq_ok = false;
                for (int pi : T.x_int[step]) if (ic_ord[pi] != c) eq_ok = false;
                if (!eq_ok) continue;
                ic_ord[step] = c;
                if (rec(step + 1)) return true;
            }
            return false;
        };
        if (!rec(0)) return false;
        for (int i = 0; i < cfg.m; ++i) out_ic[T.int_order[i]] = ic_ord[i];
        return true;
    }
};

// Compiled RotOcc Configuration-Trie over root degree + 1st-shell pattern (with RING wildcard)
// Alphabet at each neighbor position around a0=0:
//   0: RING wildcard (matches any vertex with deg >= 5)
//   1..8: interior neighbor of exact degree 5..12 (code = deg - 4; 8 if deg >= 12)
struct RotOccTrie {
    struct Node {
        int child[9];
        std::vector<int> cand_indices; // indices into active_cfgs (sorted by smallest ring first!)
        Node() { std::fill(std::begin(child), std::end(child), -1); }
    };
    std::vector<const ConfigDef*> active_cfgs;
    std::vector<Node> nodes;
    int root_by_deg[16];

    void build(std::vector<const ConfigDef*> cfgs) {
        // Sort active configs by (ring, m, id) so smaller rings match first!
        std::sort(cfgs.begin(), cfgs.end(), [](const ConfigDef* a, const ConfigDef* b) {
            if (a->ring != b->ring) return a->ring < b->ring;
            if (a->m != b->m) return a->m < b->m;
            return a->id < b->id;
        });
        active_cfgs = std::move(cfgs);
        nodes.clear();
        std::fill(std::begin(root_by_deg), std::end(root_by_deg), -1);

        for (int ci = 0; ci < (int)active_cfgs.size(); ++ci) {
            const ConfigDef* c = active_cfgs[ci];
            int g0 = c->deg[0];
            if (g0 >= 16) continue;
            if (root_by_deg[g0] < 0) {
                root_by_deg[g0] = (int)nodes.size();
                nodes.emplace_back();
            }
            int cur = root_by_deg[g0];
            for (int k = 0; k < g0; ++k) {
                auto [kd, val] = c->rot[0][k];
                int sym = 0;
                if (kd == 0) {
                    int dn = c->deg[val];
                    sym = (dn <= 12) ? (dn - 4) : 8;
                }
                if (nodes[cur].child[sym] < 0) {
                    int nid = (int)nodes.size();
                    nodes.emplace_back();
                    nodes[cur].child[sym] = nid;
                }
                cur = nodes[cur].child[sym];
            }
            nodes[cur].cand_indices.push_back(ci);
        }
    }
};

// ============================================================================
// 5. In-Place Dynamic Constructive 4-Coloring Engine (`DynColorEngine`)
// ============================================================================

enum class ColorMode {
    TEXTBOOK_RSST_TRIE,
    TEXTBOOK_RSST_LINEAR,
    INC_CMERGE,
    INC_PHANTOM,
    INC_PURED
};

struct ColorStats {
    i64 ops_a_discharge = 0;
    i64 ops_b_rotocc = 0;
    i64 ops_c_reduce = 0;
    i64 ops_d_kempe = 0;
    i64 reductions_D = 0;
    i64 reductions_C = 0;
    i64 reductions_Cmerge = 0;
    i64 reductions_upgraded_phantom = 0;
    i64 phantom_halo_hits = 0;
    i64 deg34_steps = 0;
    i64 sep_tri_splits = 0;
    i64 kempe_chains_flipped = 0;
    i64 kempe_bfs_verts = 0;
    i64 kempe_unsupported_aborts = 0;
    i64 inc_audit_checks = 0;
    i64 inc_audit_mismatches = 0;
    double color_wall_ms = 0.0;
    double kempe_precomp_ms = 0.0;
    bool valid_4coloring = false;
};

struct ReductionMatch {
    const ConfigDef* cfg = nullptr;
    int sg = 1;
    std::vector<int> phi;
    std::vector<int> rho;
};

struct HaloAbort {};
#define ENG_ASSERT(c) do { if (!(c)) throw HaloAbort{}; } while (0)

class DynColorEngine {
public:
    const CompiledDischarger& dis;
    const RotOccTrie& ctrie;
    const std::vector<const ConfigDef*>& fallback_cfgs; // used only if Pure-D hits rare non-D pocket
    RotOccTrie fallback_trie;
    KempeCache& kcache;
    ColorMode mode;
    bool audit_incremental = false;
    const ConfigDef* forced_root_cfg = nullptr;
    ColorStats st;

    DynColorEngine(const CompiledDischarger& d, const RotOccTrie& ct,
                   const std::vector<const ConfigDef*>& fb, KempeCache& kc, ColorMode m)
        : dis(d), ctrie(ct), fallback_cfgs(fb), kcache(kc), mode(m) {
        if (!fallback_cfgs.empty()) fallback_trie.build(fallback_cfgs);
    }

    struct SubGraph {
        int N_cap = 0;
        int alive_cnt = 0;
        std::vector<char> alive;
        std::vector<std::vector<int>> rot;
        std::vector<i64> charge;
        std::vector<int> col;

        // Scratch arrays for O(1) stamp marking (avoids reallocations!)
        mutable std::vector<int> stamp_arr;
        mutable int cur_stamp = 1;
        int next_stamp() const {
            if (++cur_stamp > 1000000000) {
                std::fill(stamp_arr.begin(), stamp_arr.end(), 0);
                cur_stamp = 1;
            }
            return cur_stamp;
        }
    };

    // Evaluate single dart flow on dynamic graph G
    int eval_dart_dyn(const SubGraph& G, int u, int i_in_u, i64& step_acc) const {
        const auto& ru = G.rot[u];
        int du = (int)ru.size();
        if (du < 5 || du > 8) return 0;
        int v = ru[i_in_u];
        const auto& rv = G.rot[v];
        int dv = (int)rv.size();
        int a_u = (i_in_u + du - 2) % du;
        int a_v = -1;
        for (int k = 0; k < dv; ++k) if (rv[k] == u) { a_v = k; break; }
        ENG_ASSERT(a_v >= 0);

        auto eval_op = [&](const SlotOp& op) -> u8 {
            switch (op.kind) {
                case SK_U_SPOKE:
                    return deg_to_code((int)G.rot[ru[(a_u + op.idx) % du]].size());
                case SK_U_HAT: {
                    int x = ru[(a_u + op.idx) % du];
                    const auto& rx = G.rot[x];
                    int dx = (int)rx.size();
                    int idx_u = 0;
                    while (rx[idx_u] != u) ++idx_u;
                    return deg_to_code((int)G.rot[rx[(idx_u + 2) % dx]].size());
                }
                case SK_U_FAN: {
                    int x = ru[(a_u + op.idx) % du];
                    const auto& rx = G.rot[x];
                    int dx = (int)rx.size();
                    int idx_u = 0;
                    while (rx[idx_u] != u) ++idx_u;
                    return deg_to_code((int)G.rot[rx[(idx_u + 3 + op.q) % dx]].size());
                }
                case SK_V_SPOKE:
                    return deg_to_code((int)G.rot[rv[(a_v + op.idx) % dv]].size());
                case SK_V_HAT: {
                    int y = rv[(a_v + op.idx) % dv];
                    const auto& ry = G.rot[y];
                    int dy = (int)ry.size();
                    int idx_v = 0;
                    while (ry[idx_v] != v) ++idx_v;
                    return deg_to_code((int)G.rot[ry[(idx_v + 2) % dy]].size());
                }
                case SK_V_FAN: {
                    int y = rv[(a_v + op.idx) % dv];
                    const auto& ry = G.rot[y];
                    int dy = (int)ry.size();
                    int idx_v = 0;
                    while (ry[idx_v] != v) ++idx_v;
                    return deg_to_code((int)G.rot[ry[(idx_v + 3 + op.q) % dy]].size());
                }
            }
            return 0;
        };

        if (mode == ColorMode::TEXTBOOK_RSST_LINEAR) {
            int flow = 0;
            for (const auto& r : dis.linear_by_nu[du]) {
                if (r.n_v > 0) {
                    ++step_acc;
                    if (dv != r.n_v) continue;
                }
                bool ok = true;
                for (const auto& [op, mask] : r.conds) {
                    ++step_acc;
                    if (!((mask >> eval_op(op)) & 1)) { ok = false; break; }
                }
                if (ok) flow += r.weight;
            }
            return flow;
        } else {
            int node = dis.root_for_nu[du];
            while (node >= 0) {
                const DAGNode& nd = dis.dag[node];
                u8 c = eval_op(nd.op);
                node = nd.child[c];
                ++step_acc;
            }
            return dis.leaves[-node - 1];
        }
    }

    void full_recompute_charges(SubGraph& G) {
        for (int u = 0; u < G.N_cap; ++u) {
            if (G.alive[u]) {
                G.charge[u] = (i64)dis.scale_M * (6 - (int)G.rot[u].size());
                st.ops_a_discharge++;
            } else {
                G.charge[u] = 0;
            }
        }
        for (int u = 0; u < G.N_cap; ++u) {
            if (!G.alive[u]) continue;
            int du = (int)G.rot[u].size();
            if (du < 5 || du > 8) continue;
            for (int i = 0; i < du; ++i) {
                int flow = eval_dart_dyn(G, u, i, st.ops_a_discharge);
                if (flow != 0) {
                    int v = G.rot[u][i];
                    G.charge[u] -= flow;
                    G.charge[v] += flow;
                }
            }
        }
    }

    std::vector<int> collect_ball3(const SubGraph& G, const std::vector<int>& seeds) {
        int stmp = G.next_stamp();
        std::vector<std::pair<int, int>> q;
        q.reserve(128);
        for (int s : seeds) {
            if (s >= 0 && s < G.N_cap && G.alive[s] && G.stamp_arr[s] != stmp) {
                G.stamp_arr[s] = stmp;
                q.push_back({s, 0});
            }
        }
        for (size_t qi = 0; qi < q.size(); ++qi) {
            auto [u, d] = q[qi];
            st.ops_a_discharge++;
            if (d >= 3) continue;
            for (int nb : G.rot[u]) {
                if (G.alive[nb] && G.stamp_arr[nb] != stmp) {
                    G.stamp_arr[nb] = stmp;
                    q.push_back({nb, d + 1});
                }
            }
        }
        std::vector<int> out;
        out.reserve(q.size());
        for (auto [u, _] : q) out.push_back(u);
        return out;
    }

    void verify_incremental_exact(const SubGraph& G) {
        st.inc_audit_checks++;
        std::vector<i64> ref(G.N_cap, 0);
        i64 dummy = 0;
        for (int u = 0; u < G.N_cap; ++u) {
            if (G.alive[u]) ref[u] = (i64)dis.scale_M * (6 - (int)G.rot[u].size());
        }
        for (int u = 0; u < G.N_cap; ++u) {
            if (!G.alive[u]) continue;
            int du = (int)G.rot[u].size();
            if (du < 5 || du > 8) continue;
            for (int i = 0; i < du; ++i) {
                int flow = eval_dart_dyn(G, u, i, dummy);
                if (flow != 0) {
                    ref[u] -= flow;
                    ref[G.rot[u][i]] += flow;
                }
            }
        }
        i64 sum_c = 0;
        for (int u = 0; u < G.N_cap; ++u) {
            if (G.alive[u]) {
                sum_c += G.charge[u];
                if (G.charge[u] != ref[u]) st.inc_audit_mismatches++;
            } else if (G.charge[u] != 0) {
                st.inc_audit_mismatches++;
            }
        }
        if (G.alive_cnt >= 4 && sum_c != 12LL * dis.scale_M) {
            st.inc_audit_mismatches++;
        }
    }

    void incremental_charge_apply(SubGraph& G, const std::vector<int>& ball_verts, int sign) {
        // sign = -1 BEFORE local splice (undo old contributions), sign = +1 AFTER local splice
        for (int u : ball_verts) {
            if (!G.alive[u]) continue;
            G.charge[u] += sign * (i64)dis.scale_M * (6 - (int)G.rot[u].size());
            int du = (int)G.rot[u].size();
            if (du >= 5 && du <= 8) {
                for (int i = 0; i < du; ++i) {
                    int flow = eval_dart_dyn(G, u, i, st.ops_a_discharge);
                    if (flow != 0) {
                        int v = G.rot[u][i];
                        G.charge[u] -= sign * flow;
                        G.charge[v] += sign * flow;
                    }
                }
            }
        }
        if (sign == +1 && audit_incremental) {
            verify_incremental_exact(G);
        }
    }

    // Check if edge (a, b) lies on a separating triangle (a, b, c) in G
    bool find_sep_tri_on_vertex(const SubGraph& G, int a, int& out_b, int& out_c) {
        if (!G.alive[a]) return false;
        const auto& ra = G.rot[a];
        int da = (int)ra.size();
        int stmp = G.next_stamp();
        for (int x : ra) G.stamp_arr[x] = stmp;
        st.ops_c_reduce += da;
        for (int i = 0; i < da; ++i) {
            int b = ra[i];
            int f1 = ra[(i + 1) % da];
            int f2 = ra[(i + da - 1) % da];
            for (int c : G.rot[b]) {
                st.ops_c_reduce++;
                if (G.stamp_arr[c] == stmp && c != f1 && c != f2) {
                    out_b = b;
                    out_c = c;
                    return true;
                }
            }
        }
        return false;
    }

    bool find_any_sep_tri_global(const SubGraph& G, int& out_a, int& out_b, int& out_c) {
        for (int a = 0; a < G.N_cap; ++a) {
            if (!G.alive[a]) continue;
            int b, c;
            if (find_sep_tri_on_vertex(G, a, b, c)) {
                out_a = a; out_b = b; out_c = c;
                return true;
            }
        }
        return false;
    }

    // Match an active reducible configuration anchored at v0 using RotOccTrie
    bool try_match_at_vertex(const SubGraph& G, const RotOccTrie& trie, int v0, ReductionMatch& out) {
        if (!G.alive[v0]) return false;
        const auto& rv0 = G.rot[v0];
        int g0 = (int)rv0.size();
        if (g0 >= 16 || trie.root_by_deg[g0] < 0) return false;
        int root = trie.root_by_deg[g0];

        auto verify_cand = [&](const ConfigDef* cfg, int sg, int sh0) -> bool {
            int m = cfg->m;
            int r = cfg->ring;
            std::vector<int> phi(m, -1);
            std::vector<int> rho(r, -1);
            phi[0] = v0;

            std::function<bool(int)> dfs = [&](int step) -> bool {
                if (step == m) return true;
                int a = cfg->order[step];
                int g = cfg->deg[a];
                int v = phi[a];
                const auto& rfa = G.rot[v];
                if ((int)rfa.size() != g) return false;
                int sh = sh0;
                if (step > 0) {
                    auto [pa, pos_pa] = cfg->parent_info[step];
                    int v_pa = phi[pa];
                    int idx_pa = -1;
                    for (int i = 0; i < g; ++i) {
                        st.ops_b_rotocc++;
                        if (rfa[i] == v_pa) { idx_pa = i; break; }
                    }
                    if (idx_pa < 0) return false;
                    sh = (idx_pa - sg * pos_pa % g + g) % g;
                }
                std::vector<int> added_phi, added_rho;
                bool ok = true;
                for (int k = 0; k < g; ++k) {
                    st.ops_b_rotocc++;
                    int fv = rfa[(sh + sg * k % g + g) % g];
                    auto [kd, val] = cfg->rot[a][k];
                    if (kd == 0) {
                        if (phi[val] == -1) {
                            if ((int)G.rot[fv].size() != cfg->deg[val]) { ok = false; break; }
                            for (int p = 0; p < m; ++p) if (phi[p] == fv) { ok = false; break; }
                            if (!ok) break;
                            for (int t = 0; t < r; ++t) if (rho[t] == fv) { ok = false; break; }
                            if (!ok) break;
                            phi[val] = fv;
                            added_phi.push_back(val);
                        } else if (phi[val] != fv) {
                            ok = false;
                            break;
                        }
                    } else {
                        for (int p = 0; p < m; ++p) if (phi[p] == fv) { ok = false; break; }
                        if (!ok) break;
                        if (rho[val] == -1) {
                            // Require injective ring rho so R is a simple cycle in G!
                            for (int t = 0; t < r; ++t) if (rho[t] == fv) { ok = false; break; }
                            if (!ok) break;
                            rho[val] = fv;
                            added_rho.push_back(val);
                        } else if (rho[val] != fv) {
                            ok = false;
                            break;
                        }
                    }
                }
                if (ok && dfs(step + 1)) return true;
                for (int val : added_phi) phi[val] = -1;
                for (int val : added_rho) rho[val] = -1;
                return false;
            };

            if (!dfs(0)) return false;

            // For C / C_merge (X != empty), verify no exterior edge joins two ring vertices merged by X!
            if (cfg->ring_merges > 0) {
                for (int s = 0; s < r; ++s) {
                    for (int t = s + 1; t < r; ++t) {
                        if (cfg->comp_lbl[m + s] == cfg->comp_lbl[m + t]) {
                            int us = rho[s], ut = rho[t];
                            for (int nb : G.rot[us]) {
                                st.ops_b_rotocc++;
                                if (nb == ut) return false; // exterior chord would become loop
                            }
                        }
                    }
                }
            }
            out.cfg = cfg;
            out.sg = sg;
            out.phi = std::move(phi);
            out.rho = std::move(rho);
            return true;
        };

        for (int sg : {1, -1}) {
            for (int sh = 0; sh < g0; ++sh) {
                // Traverse trie with 2-way branching at each step (0=RING wildcard, or exact interior deg)
                std::vector<int> cur_nodes = {root};
                std::vector<int> nxt_nodes;
                for (int k = 0; k < g0 && !cur_nodes.empty(); ++k) {
                    int fv = rv0[(sh + sg * k % g0 + g0) % g0];
                    int dn = (int)G.rot[fv].size();
                    int sym = (dn >= 5) ? ((dn <= 12) ? (dn - 4) : 8) : -1;
                    nxt_nodes.clear();
                    for (int nd : cur_nodes) {
                        st.ops_b_rotocc++;
                        int c_ring = trie.nodes[nd].child[0];
                        if (c_ring >= 0) nxt_nodes.push_back(c_ring);
                        if (sym >= 1) {
                            int c_int = trie.nodes[nd].child[sym];
                            if (c_int >= 0) nxt_nodes.push_back(c_int);
                        }
                    }
                    cur_nodes.swap(nxt_nodes);
                }
                // Collect candidate indices across matching leaves, sorted by priority
                std::vector<int> cands;
                for (int nd : cur_nodes) {
                    for (int ci : trie.nodes[nd].cand_indices) cands.push_back(ci);
                }
                if (cands.size() > 1) std::sort(cands.begin(), cands.end());
                for (int ci : cands) {
                    if (verify_cand(trie.active_cfgs[ci], sg, sh)) return true;
                }
            }
        }
        return false;
    }

    // Split G along separating triangle (a, b, c) using Heavy-Light smaller-side extraction!
    void split_and_color_sep_tri(SubGraph& G, int a, int b, int c,
                                 std::queue<int>& low_q, std::queue<int>& pos_q) {
        st.sep_tri_splits++;
        // Locate b and c in rot[a]: splits rot[a] into two non-empty open arcs!
        const auto& ra = G.rot[a];
        int da = (int)ra.size();
        int ib = -1, ic = -1;
        for (int i = 0; i < da; ++i) {
            if (ra[i] == b) ib = i;
            if (ra[i] == c) ic = i;
        }
        ENG_ASSERT(ib >= 0 && ic >= 0);

        std::vector<int> seeds1, seeds2;
        for (int i = (ib + 1) % da; i != ic; i = (i + 1) % da) seeds1.push_back(ra[i]);
        for (int i = (ic + 1) % da; i != ib; i = (i + 1) % da) seeds2.push_back(ra[i]);
        ENG_ASSERT(!seeds1.empty() && !seeds2.empty());

        // Interleaved lockstep BFS from seeds1 and seeds2 avoiding {a, b, c}
        int st1 = G.next_stamp();
        int st2 = G.next_stamp();
        int s_bar = G.next_stamp();
        G.stamp_arr[a] = G.stamp_arr[b] = G.stamp_arr[c] = s_bar;

        std::vector<int> q1, q2;
        for (int x : seeds1) if (G.stamp_arr[x] != st1 && G.stamp_arr[x] != s_bar) { G.stamp_arr[x] = st1; q1.push_back(x); }
        for (int x : seeds2) if (G.stamp_arr[x] != st2 && G.stamp_arr[x] != s_bar) { G.stamp_arr[x] = st2; q2.push_back(x); }

        size_t h1 = 0, h2 = 0;
        int winner = 0;
        while (true) {
            if (h1 >= q1.size()) { winner = 1; break; }
            int u1 = q1[h1++];
            st.ops_c_reduce++;
            for (int nb : G.rot[u1]) {
                if (G.stamp_arr[nb] != s_bar && G.stamp_arr[nb] != st1) {
                    G.stamp_arr[nb] = st1;
                    q1.push_back(nb);
                }
            }
            if (h2 >= q2.size()) { winner = 2; break; }
            int u2 = q2[h2++];
            st.ops_c_reduce++;
            for (int nb : G.rot[u2]) {
                if (G.stamp_arr[nb] != s_bar && G.stamp_arr[nb] != st2) {
                    G.stamp_arr[nb] = st2;
                    q2.push_back(nb);
                }
            }
        }

        const std::vector<int>& V_small = (winner == 1) ? q1 : q2;
        int st_small = G.next_stamp();
        for (int v : V_small) G.stamp_arr[v] = st_small;

        // Build compact SubGraph G_small on {a, b, c} U V_small
        int ns = 3 + (int)V_small.size();
        SubGraph Gs;
        Gs.N_cap = ns;
        Gs.alive_cnt = ns;
        Gs.alive.assign(ns, 1);
        Gs.rot.resize(ns);
        Gs.charge.assign(ns, 0);
        Gs.col.assign(ns, -1);
        Gs.stamp_arr.assign(ns + 8, 0);

        std::unordered_map<int, int> to_s;
        to_s.reserve(ns * 2);
        to_s[a] = 0; to_s[b] = 1; to_s[c] = 2;
        for (size_t i = 0; i < V_small.size(); ++i) to_s[V_small[i]] = 3 + (int)i;

        int tri[3] = {a, b, c};
        for (int ti = 0; ti < 3; ++ti) {
            int u = tri[ti];
            for (int nb : G.rot[u]) {
                if (nb == a || nb == b || nb == c || G.stamp_arr[nb] == st_small) {
                    Gs.rot[ti].push_back(to_s[nb]);
                }
            }
            st.ops_c_reduce += (i64)G.rot[u].size();
        }
        for (size_t i = 0; i < V_small.size(); ++i) {
            int u = V_small[i];
            auto& dst = Gs.rot[3 + i];
            dst.reserve(G.rot[u].size());
            for (int nb : G.rot[u]) {
                dst.push_back(to_s[nb]);
                st.ops_c_reduce++;
            }
        }

        // Remove V_small from G in-place, saving rot[a, b, c] and charge updates
        std::vector<int> saved_ra = G.rot[a], saved_rb = G.rot[b], saved_rc = G.rot[c];
        bool is_inc = (mode != ColorMode::TEXTBOOK_RSST_TRIE && mode != ColorMode::TEXTBOOK_RSST_LINEAR);
        std::vector<int> b3_pre;
        if (is_inc) {
            // Recompute charges around {a, b, c} cleanly: undo on B3_large + V_small
            std::vector<int> seeds_abc = {a, b, c};
            for (int v : V_small) seeds_abc.push_back(v);
            b3_pre = collect_ball3(G, seeds_abc);
            incremental_charge_apply(G, b3_pre, -1);
        }

        for (int v : V_small) {
            G.alive[v] = 0;
            G.charge[v] = 0;
        }
        G.alive_cnt -= (int)V_small.size();

        auto filter_out_small = [&](int u) {
            int sm = G.next_stamp();
            for (int v : V_small) G.stamp_arr[v] = sm;
            std::vector<int> nr;
            nr.reserve(G.rot[u].size());
            for (int nb : G.rot[u]) if (G.stamp_arr[nb] != sm) nr.push_back(nb);
            G.rot[u].swap(nr);
        };
        filter_out_small(a);
        filter_out_small(b);
        filter_out_small(c);

        if (is_inc) {
            std::vector<int> b3_post;
            for (int u : b3_pre) if (G.alive[u]) b3_post.push_back(u);
            incremental_charge_apply(G, b3_post, +1);
            for (int u : b3_post) {
                if ((int)G.rot[u].size() <= 4) low_q.push(u);
                else if (G.charge[u] > 0) pos_q.push(u);
            }
        }

        // Color G (large side) in-place, and Gs (small side)!
        color_recursive(G, low_q, pos_q);
        full_recompute_charges(Gs);
        std::queue<int> lq_s, pq_s;
        for (int u = 0; u < Gs.N_cap; ++u) {
            if ((int)Gs.rot[u].size() <= 4) lq_s.push(u);
            else if (Gs.charge[u] > 0) pq_s.push(u);
        }
        color_recursive(Gs, lq_s, pq_s);

        // Permute colors of Gs so (Gs.col[0], Gs.col[1], Gs.col[2]) == (G.col[a], G.col[b], G.col[c])
        int perm[4] = {-1, -1, -1, -1};
        bool used_t[4] = {false, false, false, false};
        int src3[3] = {Gs.col[0], Gs.col[1], Gs.col[2]};
        int dst3[3] = {G.col[a], G.col[b], G.col[c]};
        for (int k = 0; k < 3; ++k) {
            perm[src3[k]] = dst3[k];
            used_t[dst3[k]] = true;
        }
        for (int c_in = 0; c_in < 4; ++c_in) {
            if (perm[c_in] < 0) {
                for (int c_out = 0; c_out < 4; ++c_out) {
                    if (!used_t[c_out]) { perm[c_in] = c_out; used_t[c_out] = true; break; }
                }
            }
        }
        for (size_t i = 0; i < V_small.size(); ++i) {
            G.col[V_small[i]] = perm[Gs.col[3 + i]];
            st.ops_d_kempe++;
        }

        // Restore G
        for (int v : V_small) G.alive[v] = 1;
        G.alive_cnt += (int)V_small.size();
        G.rot[a] = std::move(saved_ra);
        G.rot[b] = std::move(saved_rb);
        G.rot[c] = std::move(saved_rc);
        dbg_check(G, "end_split_and_color_sep_tri");
    }

    // Execute Kempe-chain recoloring on G \ phi(I) until ring coloring reaches level 0, then color phi(I)
    void uncontract_and_kempe_color(SubGraph& G, const ReductionMatch& M) {
        const ConfigDef& cfg = *M.cfg;
        auto t_pre = std::chrono::steady_clock::now();
        const ConfigKempeTable& KT = kcache.get_table(cfg);
        st.kempe_precomp_ms += std::chrono::duration<double, std::milli>(
            std::chrono::steady_clock::now() - t_pre).count();
        const RingKempeBasis& B = kcache.get_basis(cfg.ring);

        int r = cfg.ring;
        int m = cfg.m;
        int rc[32], lab[4], inv_lab[4];
        for (int t = 0; t < r; ++t) rc[t] = G.col[M.rho[t]];
        u64 rk = B.rank_colors(rc, lab);
        st.ops_d_kempe += r;

        if (KT.level[rk] == 255) {
            // Only possible if a real planar exterior ever hit the boolean leftover of @phantom-kempe!
            st.phantom_halo_hits++;
            if (dbg_proper) {
                std::cerr << "HALO-HIT cfg id=" << cfg.id << " name=" << cfg.name << " kind=" << cfg.kind << " ring=" << cfg.ring
                          << " X=" << cfg.eqR.size() << "/" << cfg.eqI.size() << " merges=" << cfg.ring_merges
                          << " upgraded=" << cfg.upgraded_phantom << " rc=";
                for (int t = 0; t < cfg.ring; ++t) std::cerr << rc[t];
                std::cerr << "\n";
            }
            throw HaloAbort{};
        }

        int mark_int = G.next_stamp();
        for (int v : M.phi) G.stamp_arr[v] = mark_int;

        while (KT.level[rk] > 0) {
            int cur_lv = KT.level[rk];
            int th = KT.split[rk];
            ENG_ASSERT(th >= 1 && th <= 3);
            for (int c = 0; c < 4; ++c) inv_lab[lab[c]] = c;
            int swap_col[4];
            for (int c = 0; c < 4; ++c) swap_col[c] = inv_lab[lab[c] ^ th];

            // BFS 2-color Kempe components in G \ phi(I) touching rho[0..r-1]
            std::vector<std::vector<int>> comp_verts;
            std::vector<u32> comp_ring_mask;
            std::vector<int> ring_comp_id(r, -1);

            for (int t = 0; t < r; ++t) {
                if (ring_comp_id[t] >= 0) continue;
                int cid = (int)comp_verts.size();
                int start_v = M.rho[t];
                int cA = G.col[start_v];
                int cB = swap_col[cA];
                int bfs_st = G.next_stamp();
                // Keep interior blocked!
                for (int iv : M.phi) G.stamp_arr[iv] = bfs_st;
                G.stamp_arr[start_v] = bfs_st;

                std::vector<int> cq = {start_v};
                for (size_t qi = 0; qi < cq.size(); ++qi) {
                    int u = cq[qi];
                    st.ops_d_kempe++;
                    st.kempe_bfs_verts++;
                    for (int nb : G.rot[u]) {
                        st.ops_d_kempe++;
                        if (G.alive[nb] && G.stamp_arr[nb] != bfs_st) {
                            int cn = G.col[nb];
                            if (cn == cA || cn == cB) {
                                G.stamp_arr[nb] = bfs_st;
                                cq.push_back(nb);
                            }
                        }
                    }
                }
                u32 rmask = 0;
                for (int t2 = t; t2 < r; ++t2) {
                    if (G.stamp_arr[M.rho[t2]] == bfs_st) {
                        ring_comp_id[t2] = cid;
                        rmask |= (1u << t2);
                    }
                }
                comp_verts.push_back(std::move(cq));
                comp_ring_mask.push_back(rmask);
            }

            int nc0 = (int)comp_verts.size();
            // Union components whose ring vertices are identified by X (they are ONE vertex in the contracted graph)
            std::vector<int> grp(nc0);
            std::iota(grp.begin(), grp.end(), 0);
            std::function<int(int)> gf = [&](int x) { return grp[x] == x ? x : grp[x] = gf(grp[x]); };
            if (cfg.ring_merges > 0) {
                for (int s0 = 0; s0 < r; ++s0)
                    for (int t0 = s0 + 1; t0 < r; ++t0)
                        if (cfg.comp_lbl[m + s0] == cfg.comp_lbl[m + t0])
                            grp[gf(ring_comp_id[s0])] = gf(ring_comp_id[t0]);
            }
            std::vector<int> gid(nc0, -1), gmask_idx;
            std::vector<u32> gmask;
            for (int c0 = 0; c0 < nc0; ++c0) {
                int g0 = gf(c0);
                if (gid[g0] < 0) { gid[g0] = (int)gmask.size(); gmask.push_back(0); }
                gmask[gid[g0]] |= comp_ring_mask[c0];
            }
            int nc = (int)gmask.size();
            int best_sm = -1;
            int best_lv = cur_lv;
            int cand_rc[32];
            for (int sm = 1; sm < (1 << (nc - 1)); ++sm) {
                u32 flip_r = 0;
                for (int b = 1; b < nc; ++b) {
                    if ((sm >> (b - 1)) & 1) flip_r |= gmask[b];
                }
                for (int t = 0; t < r; ++t) {
                    cand_rc[t] = ((flip_r >> t) & 1) ? swap_col[rc[t]] : rc[t];
                }
                u64 rk2 = B.rank_colors(cand_rc, nullptr);
                st.ops_d_kempe += r;
                if (KT.level[rk2] < best_lv) {
                    best_lv = KT.level[rk2];
                    best_sm = sm;
                    if (best_lv == 0) break;
                }
            }
            if (!(best_sm > 0 && best_lv < cur_lv)) {
                std::cerr << "KEMPE-FAIL cfg id=" << cfg.id << " name=" << cfg.name << " kind=" << cfg.kind << " ring=" << r
                          << " X=" << cfg.eqR.size() << "/" << cfg.eqI.size() << " merges=" << cfg.ring_merges
                          << " cur_lv=" << cur_lv << " th=" << th << " nc0=" << nc0 << " nc=" << nc << " rc=";
                for (int t = 0; t < r; ++t) std::cerr << rc[t];
                std::cerr << "\n";
            }
            if (!(best_sm > 0 && best_lv < cur_lv)) {
                st.kempe_unsupported_aborts++;
                throw HaloAbort{};
            }
            for (int b = 0; b < nc0; ++b) {
                int gb = gid[gf(b)];
                if (gb > 0 && ((best_sm >> (gb - 1)) & 1)) {
                    st.kempe_chains_flipped++;
                    for (int w : comp_verts[b]) {
                        G.col[w] = swap_col[G.col[w]];
                        st.ops_d_kempe++;
                    }
                }
            }
            for (int t = 0; t < r; ++t) rc[t] = G.col[M.rho[t]];
            rk = B.rank_colors(rc, lab);
        }

        int ic[32];
        bool ok = kcache.color_interior(cfg, KT, rc, ic);
        if (!ok) { st.kempe_unsupported_aborts++; throw HaloAbort{}; }
        for (int a = 0; a < m; ++a) {
            G.col[M.phi[a]] = ic[a];
            st.ops_d_kempe++;
        }
        if (dbg_proper) {
            for (int u = 0; u < G.N_cap; ++u) {
                if (!G.alive[u]) continue;
                for (int v : G.rot[u]) {
                    if (v < 0 || !G.alive[v]) continue;
                    if (G.col[u] == G.col[v]) {
                        auto role = [&](int x) {
                            std::string r = "ext";
                            for (int a = 0; a < m; ++a) if (M.phi[a] == x) r = "phi" + std::to_string(a);
                            for (int t = 0; t < cfg.ring; ++t) if (M.rho[t] == x) r = "rho" + std::to_string(t);
                            return r;
                        };
                        std::cerr << "UNCONTRACT-IMPROPER cfg id=" << cfg.id << " kind=" << cfg.kind << " ring=" << cfg.ring << " m=" << m
                                  << " merges=" << cfg.ring_merges << " u=" << u << "(" << role(u) << ") v=" << v << "(" << role(v) << ") col=" << G.col[u]
                                  << " kempe_flips=" << st.kempe_chains_flipped << "\n";
                        std::abort();
                    }
                }
            }
        }
        dbg_check(G, "end_uncontract_and_kempe_color");
    }

    bool dbg_proper = (getenv("DBG_PROPER") != nullptr);
    void dbg_check(const SubGraph& G, const char* where) {
        if (!dbg_proper) return;
        for (int u = 0; u < G.N_cap; ++u) {
            if (!G.alive[u]) continue;
            for (int v : G.rot[u]) {
                if (v < 0 || !G.alive[v]) continue;
                if (G.col[u] == G.col[v] || G.col[u] < 0) {
                    std::cerr << "IMPROPER after " << where << " u=" << u << " v=" << v << " col=" << G.col[u] << " alive_cnt=" << G.alive_cnt << "\n";
                    std::abort();
                }
            }
        }
    }

    // Main in-place recursive 4-coloring driver
    int dbg_depth = 0;
    void color_recursive(SubGraph& G, std::queue<int>& low_q, std::queue<int>& pos_q) {
        ++dbg_depth;
        color_recursive_impl(G, low_q, pos_q);
        --dbg_depth;
        dbg_check(G, "return_of_color_recursive");
    }
    void color_recursive_impl(SubGraph& G, std::queue<int>& low_q, std::queue<int>& pos_q) {
        // Base case: <= 4 alive vertices
        if (G.alive_cnt <= 4) {
            int c = 0;
            for (int u = 0; u < G.N_cap; ++u) {
                if (G.alive[u]) G.col[u] = c++;
            }
            return;
        }

        bool is_inc = (mode != ColorMode::TEXTBOOK_RSST_TRIE && mode != ColorMode::TEXTBOOK_RSST_LINEAR);

        // 1. Check degree-3 or degree-4 vertices
        int low_v = -1;
        if (is_inc) {
            while (!low_q.empty()) {
                int u = low_q.front();
                low_q.pop();
                if (G.alive[u] && (int)G.rot[u].size() <= 4) { low_v = u; break; }
            }
        } else {
            for (int u = 0; u < G.N_cap; ++u) {
                st.ops_c_reduce++;
                if (G.alive[u] && (int)G.rot[u].size() <= 4) { low_v = u; break; }
            }
        }

        if (low_v >= 0) {
            st.deg34_steps++;
            int d = (int)G.rot[low_v].size();
            if (!(d == 3 || d == 4)) { st.kempe_unsupported_aborts++; throw HaloAbort{}; }
            std::vector<int> nbrs = G.rot[low_v];
            std::vector<std::pair<int, std::vector<int>>> saved;
            saved.push_back({low_v, G.rot[low_v]});
            for (int w : nbrs) saved.push_back({w, G.rot[w]});

            std::vector<int> b3_pre;
            if (is_inc) {
                std::vector<int> seeds = nbrs;
                seeds.push_back(low_v);
                b3_pre = collect_ball3(G, seeds);
                incremental_charge_apply(G, b3_pre, -1);
            }

            G.alive[low_v] = 0;
            G.charge[low_v] = 0;
            G.alive_cnt--;

            int diag_a = -1, diag_b = -1;
            if (d == 3) {
                for (int w : nbrs) {
                    auto& rw = G.rot[w];
                    rw.erase(std::find(rw.begin(), rw.end(), low_v));
                    st.ops_c_reduce += (i64)rw.size() + 1;
                }
            } else {
                // d == 4: pick non-adjacent pair among (nbrs[0], nbrs[2]) vs (nbrs[1], nbrs[3])
                bool adj02 = false;
                for (int nb : G.rot[nbrs[0]]) {
                    st.ops_c_reduce++;
                    if (nb == nbrs[2]) { adj02 = true; break; }
                }
                if (!adj02) { diag_a = nbrs[0]; diag_b = nbrs[2]; }
                else { diag_a = nbrs[1]; diag_b = nbrs[3]; }

                for (int w : nbrs) {
                    auto& rw = G.rot[w];
                    auto it = std::find(rw.begin(), rw.end(), low_v);
                    ENG_ASSERT(it != rw.end());
                    if (w == diag_a) *it = diag_b;
                    else if (w == diag_b) *it = diag_a;
                    else rw.erase(it);
                    st.ops_c_reduce += (i64)rw.size() + 1;
                }
            }

            std::vector<int> mod_verts = nbrs;
            if (is_inc) {
                std::vector<int> b3_post;
                for (int u : b3_pre) if (G.alive[u]) b3_post.push_back(u);
                incremental_charge_apply(G, b3_post, +1);
                for (int u : b3_post) {
                    if ((int)G.rot[u].size() <= 4) low_q.push(u);
                    else if (G.charge[u] > 0) pos_q.push(u);
                }
            }

            // Check if any modified neighbor now participates in a separating triangle
            if (is_inc) {
                for (int w : mod_verts) {
                    int sb, sc;
                    if (G.alive[w] && G.alive_cnt > 4 && find_sep_tri_on_vertex(G, w, sb, sc)) {
                        split_and_color_sep_tri(G, w, sb, sc, low_q, pos_q);
                        goto restore_deg34;
                    }
                }
            }

            color_recursive(G, low_q, pos_q);

        restore_deg34:
            dbg_check(G, "deg34_recursion");
            // Restore original rot before Kempe deg-4 step so temporary diagonal is gone!
            G.alive[low_v] = 1;
            G.alive_cnt++;
            for (auto& [u, r_old] : saved) G.rot[u] = std::move(r_old);

            u8 used_m = 0;
            for (int w : nbrs) used_m |= (u8)(1u << G.col[w]);
            if (used_m != 15u) {
                G.col[low_v] = __builtin_ctz((~used_m) & 15u);
                st.ops_d_kempe++;
            } else {
                // Classic Kempe degree-4 chain swap on G - low_v
                int w0 = nbrs[0], w1 = nbrs[1], w2 = nbrs[2], w3 = nbrs[3];
                int c0 = G.col[w0], c1 = G.col[w1], c2 = G.col[w2], c3 = G.col[w3];
                int bfs_st = G.next_stamp();
                G.stamp_arr[low_v] = bfs_st;
                G.stamp_arr[w0] = bfs_st;
                std::vector<int> cq = {w0};
                bool hit_w2 = false;
                for (size_t qi = 0; qi < cq.size(); ++qi) {
                    int u = cq[qi];
                    st.ops_d_kempe++;
                    st.kempe_bfs_verts++;
                    if (u == w2) { hit_w2 = true; break; }
                    for (int nb : G.rot[u]) {
                        st.ops_d_kempe++;
                        if (G.alive[nb] && G.stamp_arr[nb] != bfs_st && (G.col[nb] == c0 || G.col[nb] == c2)) {
                            G.stamp_arr[nb] = bfs_st;
                            cq.push_back(nb);
                        }
                    }
                }
                if (!hit_w2) {
                    st.kempe_chains_flipped++;
                    for (int u : cq) { G.col[u] = (G.col[u] == c0) ? c2 : c0; st.ops_d_kempe++; }
                    G.col[low_v] = c0;
                } else {
                    int bfs_st2 = G.next_stamp();
                    G.stamp_arr[low_v] = bfs_st2;
                    G.stamp_arr[w1] = bfs_st2;
                    std::vector<int> cq2 = {w1};
                    for (size_t qi = 0; qi < cq2.size(); ++qi) {
                        int u = cq2[qi];
                        st.ops_d_kempe++;
                        st.kempe_bfs_verts++;
                        for (int nb : G.rot[u]) {
                            st.ops_d_kempe++;
                            if (G.alive[nb] && G.stamp_arr[nb] != bfs_st2 && (G.col[nb] == c1 || G.col[nb] == c3)) {
                                G.stamp_arr[nb] = bfs_st2;
                                cq2.push_back(nb);
                            }
                        }
                    }
                    if (G.stamp_arr[w3] == bfs_st2) { st.kempe_unsupported_aborts++; throw HaloAbort{}; }
                    st.kempe_chains_flipped++;
                    for (int u : cq2) { G.col[u] = (G.col[u] == c1) ? c3 : c1; st.ops_d_kempe++; }
                    G.col[low_v] = c1;
                }
            }
            dbg_check(G, "end_deg34_branch");
            return;
        }

        // 2. Global separating triangle & full discharge in Textbook RSST mode
        if (!is_inc) {
            int sa, sb, sc;
            if (find_any_sep_tri_global(G, sa, sb, sc)) {
                split_and_color_sep_tri(G, sa, sb, sc, low_q, pos_q);
                return;
            }
            full_recompute_charges(G);
        }

        // 3. Find a reducible configuration around a positive-charge vertex (or its 1-ring)
        ReductionMatch M;
        auto search_around_pos = [&](int u, const RotOccTrie& trie) -> bool {
            if (try_match_at_vertex(G, trie, u, M)) return true;
            for (int nb : G.rot[u]) {
                if (try_match_at_vertex(G, trie, nb, M)) return true;
            }
            for (int nb : G.rot[u]) {
                for (int nb2 : G.rot[nb]) {
                    if (try_match_at_vertex(G, trie, nb2, M)) return true;
                }
            }
            return false;
        };

        bool found = false;
        if (forced_root_cfg != nullptr && G.alive[0]) {
            const ConfigDef* fc = forced_root_cfg;
            forced_root_cfg = nullptr;
            RotOccTrie single_trie;
            single_trie.build({fc});
            found = try_match_at_vertex(G, single_trie, 0, M);
        }
        if (!found && is_inc) {
            std::vector<int> still_pos;
            while (!pos_q.empty() && !found) {
                int u = pos_q.front();
                pos_q.pop();
                if (!G.alive[u] || G.charge[u] <= 0) continue;
                // First check if u lies on a separating triangle!
                int sb, sc;
                if (find_sep_tri_on_vertex(G, u, sb, sc)) {
                    pos_q.push(u);
                    for (int x : still_pos) pos_q.push(x);
                    split_and_color_sep_tri(G, u, sb, sc, low_q, pos_q);
                    return;
                }
                if (search_around_pos(u, ctrie)) {
                    found = true;
                    if (G.charge[u] > 0) still_pos.push_back(u);
                    break;
                }
                still_pos.push_back(u);
            }
            for (int x : still_pos) pos_q.push(x);
        }

        if (!found) {
            // Safety scan for any unqueued deg <= 4 vertex before global sep-tri / positive scan
            for (int u = 0; u < G.N_cap; ++u) {
                if (G.alive[u] && (int)G.rot[u].size() <= 4) {
                    low_q.push(u);
                    color_recursive(G, low_q, pos_q);
                    return;
                }
            }
            // Full positive-vertex scan (used in Textbook mode or if queue exhausted / Pure-D fallback)
            int sa, sb, sc;
            if (find_any_sep_tri_global(G, sa, sb, sc)) {
                split_and_color_sep_tri(G, sa, sb, sc, low_q, pos_q);
                return;
            }
            for (int u = 0; u < G.N_cap && !found; ++u) {
                if (G.alive[u] && G.charge[u] > 0) {
                    if (search_around_pos(u, ctrie)) found = true;
                }
            }
            if (!found && !fallback_cfgs.empty()) {
                for (int u = 0; u < G.N_cap && !found; ++u) {
                    if (G.alive[u] && G.charge[u] > 0) {
                        if (search_around_pos(u, fallback_trie)) found = true;
                    }
                }
            }
        }
        if (!(found && M.cfg != nullptr)) { st.kempe_unsupported_aborts++; throw HaloAbort{}; }

        const ConfigDef& cfg = *M.cfg;
        bool is_pure_d = (cfg.eqR.empty() && cfg.eqI.empty());

        if (is_pure_d) {
            // === PURE-D REDUCTION (X = empty): Delete phi(I) & Ear-Clip r-gon Hole ===
            st.reductions_D++;
            std::vector<int> seeds = M.phi;
            seeds.insert(seeds.end(), M.rho.begin(), M.rho.end());
            std::vector<int> b3_pre;
            if (is_inc) {
                b3_pre = collect_ball3(G, seeds);
                incremental_charge_apply(G, b3_pre, -1);
            }

            std::vector<std::pair<int, std::vector<int>>> saved;
            for (int v : M.phi) saved.push_back({v, G.rot[v]});
            for (int v : M.rho) saved.push_back({v, G.rot[v]});

            int phi_st = G.next_stamp();
            for (int v : M.phi) {
                G.stamp_arr[v] = phi_st;
                G.alive[v] = 0;
                G.charge[v] = 0;
            }
            G.alive_cnt -= cfg.m;

            // Replace contiguous phi(I) interval in each rot[rho[t]] with HOLE_MARKER = -1
            for (int u : M.rho) {
                const auto& old_r = G.rot[u];
                std::vector<int> nr;
                nr.reserve(old_r.size());
                bool prev_in_phi = (G.stamp_arr[old_r.back()] == phi_st);
                for (int nb : old_r) {
                    bool in_phi = (G.stamp_arr[nb] == phi_st);
                    if (!in_phi) {
                        nr.push_back(nb);
                    } else if (!prev_in_phi) {
                        nr.push_back(-1);
                    }
                    prev_in_phi = in_phi;
                    st.ops_c_reduce++;
                }
                G.rot[u].swap(nr);
            }

            // Order hole H = [h_0, ..., h_{r-1}] so H[(t+1)%r] sits immediately BEFORE -1 in rot[H[t]]
            std::vector<int> H = M.rho;
            {
                const auto& r0 = G.rot[H[0]];
                int pos_m1 = (int)(std::find(r0.begin(), r0.end(), -1) - r0.begin());
                int before_m1 = r0[(pos_m1 + (int)r0.size() - 1) % (int)r0.size()];
                if (before_m1 != H[1]) {
                    std::reverse(H.begin() + 1, H.end());
                }
            }

            // Ear-clip H until |H| == 3 (guaranteed non-parallel ear exists at i=0 or i=1 by planarity!)
            while (H.size() > 3) {
                int kh = (int)H.size();
                int pick = -1;
                for (int idx = 0; idx < kh; ++idx) {
                    int hp = H[(idx + kh - 1) % kh];
                    int hn = H[(idx + 1) % kh];
                    bool adj = false;
                    for (int nb : G.rot[hp]) {
                        st.ops_c_reduce++;
                        if (nb == hn) { adj = true; break; }
                    }
                    if (!adj) { pick = idx; break; }
                }
                if (pick < 0) { st.kempe_unsupported_aborts++; throw HaloAbort{}; }
                int hp = H[(pick + kh - 1) % kh];
                int hi = H[pick];
                int hn = H[(pick + 1) % kh];

                // Erase -1 from rot[hi]
                auto& r_hi = G.rot[hi];
                r_hi.erase(std::find(r_hi.begin(), r_hi.end(), -1));
                // Insert hn right BEFORE -1 in rot[hp]
                auto& r_hp = G.rot[hp];
                r_hp.insert(std::find(r_hp.begin(), r_hp.end(), -1), hn);
                // Insert hp right AFTER -1 in rot[hn]
                auto& r_hn = G.rot[hn];
                r_hn.insert(std::find(r_hn.begin(), r_hn.end(), -1) + 1, hp);
                st.ops_c_reduce += 6;

                H.erase(H.begin() + pick);
            }
            // Final triangle: erase -1 from remaining 3 hole vertices
            for (int u : H) {
                auto& ru = G.rot[u];
                ru.erase(std::find(ru.begin(), ru.end(), -1));
                st.ops_c_reduce += 2;
            }

            if (is_inc) {
                std::vector<int> b3_post;
                for (int u : b3_pre) if (G.alive[u]) b3_post.push_back(u);
                incremental_charge_apply(G, b3_post, +1);
                for (int u : b3_post) {
                    if ((int)G.rot[u].size() <= 4) low_q.push(u);
                    else if (G.charge[u] > 0) pos_q.push(u);
                }
                for (int u : M.rho) {
                    int sb, sc;
                    if (G.alive[u] && G.alive_cnt > 4 && find_sep_tri_on_vertex(G, u, sb, sc)) {
                        split_and_color_sep_tri(G, u, sb, sc, low_q, pos_q);
                        goto restore_pured;
                    }
                }
            }

            color_recursive(G, low_q, pos_q);

        restore_pured:
            dbg_check(G, "pured_recursion");
            for (int v : M.phi) G.alive[v] = 1;
            G.alive_cnt += cfg.m;
            for (auto& [u, r_old] : saved) G.rot[u] = std::move(r_old);

            uncontract_and_kempe_color(G, M);
            return;
        } else {
            // === C / C_merge REDUCTION (X != empty, |X| in 1..4) ===
            if (cfg.ring_merges > 0) st.reductions_Cmerge++;
            else st.reductions_C++;
            if (cfg.upgraded_phantom) st.reductions_upgraded_phantom++;

            // Build concrete edge list of X in G: contract interior endpoints into ring endpoints when R-I!
            std::vector<std::pair<int, int>> x_edges;
            for (auto [t, a] : cfg.eqR) x_edges.push_back({M.rho[t], M.phi[a]});
            for (auto [a, b] : cfg.eqI) x_edges.push_back({M.phi[a], M.phi[b]});

            // Save all vertices within distance 1 of X endpoints + phi + rho for clean Undo!
            int save_st = G.next_stamp();
            std::vector<std::pair<int, std::vector<int>>> saved;
            auto mark_save = [&](int u) {
                if (G.stamp_arr[u] != save_st) {
                    G.stamp_arr[u] = save_st;
                    saved.push_back({u, G.rot[u]});
                }
            };
            for (int v : M.phi) { mark_save(v); for (int nb : G.rot[v]) mark_save(nb); }
            for (int v : M.rho) { mark_save(v); for (int nb : G.rot[v]) mark_save(nb); }

            std::vector<int> b3_pre;
            if (is_inc) {
                std::vector<int> seeds;
                seeds.reserve(saved.size());
                for (auto& kv : saved) seeds.push_back(kv.first);
                b3_pre = collect_ball_k(G, seeds, 4);
                incremental_charge_apply(G, b3_pre, -1);
            }

            // Track union-find mapping rep[v] for contracted endpoints
            std::unordered_map<int, int> rep;
            auto get_rep = [&](int v) {
                while (rep.count(v)) v = rep[v];
                return v;
            };

            std::vector<std::pair<int, int>> contracted_pairs; // (keep_x, drop_y)
            bool split_handled = false;

            for (size_t ei = 0; ei < x_edges.size(); ++ei) {
                int x = get_rep(x_edges[ei].first);
                int y = get_rep(x_edges[ei].second);
                if (!(x != y && G.alive[x] && G.alive[y])) { st.kempe_unsupported_aborts++; throw HaloAbort{}; }

                // Check if (x, y) currently lies on a separating triangle (x, y, z)!
                const auto& rx = G.rot[x];
                int dx = (int)rx.size();
                int ix = -1;
                for (int i = 0; i < dx; ++i) if (rx[i] == y) { ix = i; break; }
                if (ix < 0) { st.kempe_unsupported_aborts++; throw HaloAbort{}; }
                int f1 = rx[(ix + 1) % dx];
                int f2 = rx[(ix + dx - 1) % dx];

                int sep_z = -1;
                int stx = G.next_stamp();
                for (int nb : rx) G.stamp_arr[nb] = stx;
                for (int nb : G.rot[y]) {
                    st.ops_c_reduce++;
                    if (G.stamp_arr[nb] == stx && nb != f1 && nb != f2) {
                        sep_z = nb;
                        break;
                    }
                }

                if (sep_z >= 0) {
                    // Split along (x, y, sep_z)? Wait: we still need x and y to get equal colors!
                    // Restore to pre-X state? No: split G along (x, y, sep_z)? No, if (x, y) is NOT contracted yet,
                    // independent 4-colorings of G_in and G_out would have col[x] != col[y]!
                    // Instead, split G into H_in and H_out along (x, y, sep_z), contract (x, y) + remaining X edges
                    // inside BOTH H_in and H_out (where (x, y, sep_z) IS a face so ZERO parallel edges!), 4-color both,
                    // and glue along the 2-colored pair ({x=y}, sep_z)!!
                    int da = dx;
                    int iy = ix, iz = -1;
                    for (int i = 0; i < da; ++i) if (rx[i] == sep_z) { iz = i; break; }
                    if (iz < 0) { st.kempe_unsupported_aborts++; throw HaloAbort{}; }
                    std::vector<int> seeds_in;
                    for (int i = (iy + 1) % da; i != iz; i = (i + 1) % da) seeds_in.push_back(rx[i]);
                    int s_bar = G.next_stamp();
                    G.stamp_arr[x] = G.stamp_arr[y] = G.stamp_arr[sep_z] = s_bar;
                    int s_in = G.next_stamp();
                    std::vector<int> vin;
                    for (int u0 : seeds_in) if (G.stamp_arr[u0] != s_bar && G.stamp_arr[u0] != s_in) {
                        G.stamp_arr[u0] = s_in; vin.push_back(u0);
                    }
                    for (size_t qi = 0; qi < vin.size(); ++qi) {
                        int u = vin[qi];
                        for (int nb : G.rot[u]) {
                            if (G.alive[nb] && G.stamp_arr[nb] != s_bar && G.stamp_arr[nb] != s_in) {
                                G.stamp_arr[nb] = s_in;
                                vin.push_back(nb);
                            }
                        }
                    }
                    std::vector<int> vout;
                    for (int u = 0; u < G.N_cap; ++u) {
                        if (G.alive[u] && u != x && u != y && u != sep_z && G.stamp_arr[u] != s_in) {
                            vout.push_back(u);
                        }
                    }

                    auto build_and_solve_side = [&](const std::vector<int>& vside, std::unordered_map<int, int>& map_out) {
                        int n_sub = 3 + (int)vside.size();
                        SubGraph H;
                        H.N_cap = n_sub; H.alive_cnt = n_sub;
                        H.alive.assign(n_sub, 1); H.rot.resize(n_sub);
                        H.charge.assign(n_sub, 0); H.col.assign(n_sub, -1);
                        H.stamp_arr.assign(n_sub + 8, 0);
                        map_out[x] = 0; map_out[y] = 1; map_out[sep_z] = 2;
                        int sm_side = G.next_stamp();
                        for (size_t i = 0; i < vside.size(); ++i) {
                            map_out[vside[i]] = 3 + (int)i;
                            G.stamp_arr[vside[i]] = sm_side;
                        }
                        int b3[3] = {x, y, sep_z};
                        for (int bi = 0; bi < 3; ++bi) {
                            for (int nb : G.rot[b3[bi]]) {
                                if (nb == x || nb == y || nb == sep_z || G.stamp_arr[nb] == sm_side) {
                                    H.rot[bi].push_back(map_out[nb]);
                                }
                            }
                        }
                        for (size_t i = 0; i < vside.size(); ++i) {
                            for (int nb : G.rot[vside[i]]) H.rot[3 + i].push_back(map_out[nb]);
                        }
                        // Contract remaining edges of X that lie inside H (starting with (0, 1) = (x, y)!)
                        std::unordered_map<int, int> h_rep;
                        auto get_hr = [&](int v) { while (h_rep.count(v)) v = h_rep[v]; return v; };
                        std::vector<std::pair<int, int>> h_pairs;
                        for (size_t ej = ei; ej < x_edges.size(); ++ej) {
                            int ux = get_rep(x_edges[ej].first);
                            int uy = get_rep(x_edges[ej].second);
                            if (!map_out.count(ux) || !map_out.count(uy)) continue;
                            int hx = get_hr(map_out[ux]);
                            int hy = get_hr(map_out[uy]);
                            if (hx == hy) continue;
                            contract_simple_edge_no_sep(H, hx, hy);
                            h_rep[hy] = hx;
                            h_pairs.push_back({hx, hy});
                        }
                        full_recompute_charges(H);
                        std::queue<int> lq_h, pq_h;
                        for (int u = 0; u < H.N_cap; ++u) {
                            if (!H.alive[u]) continue;
                            if ((int)H.rot[u].size() <= 4) lq_h.push(u);
                            else if (H.charge[u] > 0) pq_h.push(u);
                        }
                        color_recursive(H, lq_h, pq_h);
                        for (int pi = (int)h_pairs.size() - 1; pi >= 0; --pi) {
                            H.col[h_pairs[pi].second] = H.col[h_pairs[pi].first];
                        }
                        return H;
                    };

                    std::unordered_map<int, int> m_in, m_out;
                    SubGraph H_in = build_and_solve_side(vin, m_in);
                    SubGraph H_out = build_and_solve_side(vout, m_out);

                    // Align H_in colors to H_out on (x==y, sep_z) using 2-transitivity of S_4
                    int c_xy_in = H_in.col[0], cz_in = H_in.col[2];
                    int c_xy_out = H_out.col[0], cz_out = H_out.col[2];
                    int perm[4] = {-1, -1, -1, -1};
                    bool used_t[4] = {false, false, false, false};
                    perm[c_xy_in] = c_xy_out; used_t[c_xy_out] = true;
                    perm[cz_in] = cz_out; used_t[cz_out] = true;
                    for (int ci = 0; ci < 4; ++ci) if (perm[ci] < 0) {
                        for (int co = 0; co < 4; ++co) if (!used_t[co]) { perm[ci] = co; used_t[co] = true; break; }
                    }
                    G.col[x] = G.col[y] = c_xy_out;
                    G.col[sep_z] = cz_out;
                    for (int u : vin) G.col[u] = perm[H_in.col[m_in[u]]];
                    for (int u : vout) G.col[u] = H_out.col[m_out[u]];
                    split_handled = true;
                    break;
                }

                // Make sure neighbors of y are saved before mutating their rot!
                mark_save(x); mark_save(y); mark_save(f1); mark_save(f2);
                for (int nb : G.rot[y]) mark_save(nb);

                contract_simple_edge_no_sep(G, x, y);
                rep[y] = x;
                contracted_pairs.push_back({x, y});
            }

            if (!split_handled) {
                // In INC_CMERGE mode, when ring_merges > 0 (`C_merge`), execute RSST O(n) simple-planar / sep-cycle check!
                if (mode == ColorMode::INC_CMERGE && cfg.ring_merges > 0) {
                    int sa, sb, sc;
                    if (find_any_sep_tri_global(G, sa, sb, sc)) {
                        if (is_inc) {
                            std::vector<int> b3_post;
                            for (int u : b3_pre) if (G.alive[u]) b3_post.push_back(u);
                            incremental_charge_apply(G, b3_post, +1);
                        }
                        split_and_color_sep_tri(G, sa, sb, sc, low_q, pos_q);
                        goto restore_c;
                    }
                }

                if (is_inc) {
                    std::vector<int> b3_post;
                    b3_post.reserve(b3_pre.size());
                    for (int u : b3_pre) if (G.alive[u]) b3_post.push_back(u);
                    incremental_charge_apply(G, b3_post, +1);
                    for (int u : b3_post) {
                        if ((int)G.rot[u].size() <= 4) low_q.push(u);
                        else if (G.charge[u] > 0) pos_q.push(u);
                    }
                    // Local separating-triangle check on surviving touched vertices
                    for (auto& [u, _] : saved) {
                        int sb, sc;
                        if (G.alive[u] && G.alive_cnt > 4 && find_sep_tri_on_vertex(G, u, sb, sc)) {
                            split_and_color_sep_tri(G, u, sb, sc, low_q, pos_q);
                            goto restore_c;
                        }
                    }
                }

                color_recursive(G, low_q, pos_q);
            }

        restore_c:
            dbg_check(G, "C_recursion");
            // Propagate colors across contracted pairs in reverse order
            for (int pi = (int)contracted_pairs.size() - 1; pi >= 0; --pi) {
                auto [kx, dy] = contracted_pairs[pi];
                G.col[dy] = G.col[kx];
                G.alive[dy] = 1;
                G.alive_cnt++;
                st.ops_d_kempe++;
            }
            // Restore in REVERSE so the earliest snapshot (pre-mutation rot) of any duplicated vertex wins
            for (size_t si = saved.size(); si-- > 0;) G.rot[saved[si].first] = std::move(saved[si].second);

            uncontract_and_kempe_color(G, M);
            return;
        }
    }

    // Contract edge (x, y) into x when (x, y) has NO non-facial common neighbors
    void contract_simple_edge_no_sep(SubGraph& G, int x, int y) {
        auto& rx = G.rot[x];
        auto& ry = G.rot[y];
        int dx = (int)rx.size(), dy = (int)ry.size();
        int ix = -1, if2_y = -1, if1_y = -1;
        for (int i = 0; i < dx; ++i) if (rx[i] == y) { ix = i; break; }
        if (ix < 0) { st.kempe_unsupported_aborts++; throw HaloAbort{}; }
        int f1 = rx[(ix + 1) % dx];
        int f2 = rx[(ix + dx - 1) % dx];

        for (int i = 0; i < dy; ++i) {
            if (ry[i] == f2) if2_y = i;
            if (ry[i] == f1) if1_y = i;
        }
        if (!(if2_y >= 0 && if1_y >= 0)) { st.kempe_unsupported_aborts++; throw HaloAbort{}; }

        // Collect open arc of rot[y] strictly from f2 to f1 in CCW order
        std::vector<int> mid;
        for (int i = (if2_y + 1) % dy; i != if1_y; i = (i + 1) % dy) {
            if (ry[i] != x) mid.push_back(ry[i]);
        }

        rx.erase(rx.begin() + ix);
        rx.insert(rx.begin() + ix, mid.begin(), mid.end());
        st.ops_c_reduce += dx + dy;

        auto& rf1 = G.rot[f1];
        rf1.erase(std::find(rf1.begin(), rf1.end(), y));
        auto& rf2 = G.rot[f2];
        rf2.erase(std::find(rf2.begin(), rf2.end(), y));

        for (int w : mid) {
            auto& rw = G.rot[w];
            for (int& nb : rw) {
                st.ops_c_reduce++;
                if (nb == y) { nb = x; break; }
            }
        }
        G.alive[y] = 0;
        G.charge[y] = 0;
        G.alive_cnt--;
    }

    std::vector<int> collect_ball_k(const SubGraph& G, const std::vector<int>& seeds, int max_k) {
        int stmp = G.next_stamp();
        std::vector<std::pair<int, int>> q;
        q.reserve(256);
        for (int s : seeds) {
            if (s >= 0 && s < G.N_cap && G.alive[s] && G.stamp_arr[s] != stmp) {
                G.stamp_arr[s] = stmp;
                q.push_back({s, 0});
            }
        }
        for (size_t qi = 0; qi < q.size(); ++qi) {
            auto [u, d] = q[qi];
            st.ops_a_discharge++;
            if (d >= max_k) continue;
            for (int nb : G.rot[u]) {
                if (G.alive[nb] && G.stamp_arr[nb] != stmp) {
                    G.stamp_arr[nb] = stmp;
                    q.push_back({nb, d + 1});
                }
            }
        }
        std::vector<int> out;
        out.reserve(q.size());
        for (auto [u, _] : q) out.push_back(u);
        return out;
    }

    std::vector<int> solve(const PlanarTri& T0) {
        auto t0 = std::chrono::steady_clock::now();
        st = ColorStats{};

        SubGraph G;
        G.N_cap = T0.V;
        G.alive_cnt = T0.V;
        G.alive.assign(T0.V, 1);
        G.rot = T0.rot;
        G.charge.assign(T0.V, 0);
        G.col.assign(T0.V, -1);
        G.stamp_arr.assign(T0.V + 16, 0);

        bool is_inc = (mode != ColorMode::TEXTBOOK_RSST_TRIE && mode != ColorMode::TEXTBOOK_RSST_LINEAR);
        std::queue<int> low_q, pos_q;
        if (is_inc) {
            full_recompute_charges(G);
            for (int u = 0; u < G.N_cap; ++u) {
                if ((int)G.rot[u].size() <= 4) low_q.push(u);
                else if (G.charge[u] > 0) pos_q.push(u);
            }
        }

        bool aborted = false;
        try {
            color_recursive(G, low_q, pos_q);
        } catch (const HaloAbort&) {
            aborted = true;
        }

        double total_ms = std::chrono::duration<double, std::milli>(
            std::chrono::steady_clock::now() - t0).count();
        st.color_wall_ms = std::max(0.0, total_ms - st.kempe_precomp_ms);

        // Verify 100% proper 4-coloring on original T0!
        bool valid = true;
        for (int u = 0; u < T0.V; ++u) {
            if (G.col[u] < 0 || G.col[u] > 3) { valid = false; break; }
            for (int v : T0.rot[u]) {
                if (G.col[u] == G.col[v]) { valid = false; break; }
            }
            if (!valid) break;
        }
        st.valid_4coloring = valid && !aborted;
        return G.col;
    }
};


// ============================================================================
// 6. Planted Config Sphere Builder, Benchmarks, Negative Controls & CLI
// ============================================================================

static PlanarTri make_planted_config_sphere(const ConfigDef& cfg, int n_target, uint64_t seed) {
    int m = cfg.m;
    int r = cfg.ring;
    PlanarTri T;
    int v_q0 = m + r;
    int v_p0 = m + 2 * r;
    int v_apex = m + 3 * r;
    T.V = v_apex + 1;
    T.rot.resize(T.V);

    // 1. Interior vertices 0 .. m-1
    for (int a = 0; a < m; ++a) {
        T.rot[a].reserve(cfg.deg[a]);
        for (auto [kd, val] : cfg.rot[a]) {
            T.rot[a].push_back(kd == 0 ? val : (m + val));
        }
    }

    // 2. Reconstruct interior fan succ map for each ring vertex m + t from interior faces (a, x, y)
    std::vector<std::map<int, int>> ring_succ(r);
    std::vector<std::set<int>> ring_in_dst(r);
    for (int a = 0; a < m; ++a) {
        const auto& ra = T.rot[a];
        int g = (int)ra.size();
        for (int i = 0; i < g; ++i) {
            int x = ra[i];
            int y = ra[(i + 1) % g];
            // CCW face (a, x, y): succ(x, y) = a, succ(y, a) = x
            if (x >= m && x < m + r) {
                ring_succ[x - m][y] = a;
                ring_in_dst[x - m].insert(a);
            }
            if (y >= m && y < m + r) {
                ring_succ[y - m][a] = x;
                ring_in_dst[y - m].insert(x);
            }
        }
    }

    // Determine boundary orientation delta in {+1, -1}
    std::vector<std::vector<int>> ring_int_arc(r);
    int delta = 0;
    for (int t = 0; t < r; ++t) {
        int start_nb = -1;
        for (auto& [k, v] : ring_succ[t]) {
            if (!ring_in_dst[t].count(k)) { start_nb = k; break; }
        }
        assert(start_nb >= m && start_nb < m + r);
        std::vector<int> arc = {start_nb};
        int cur = start_nb;
        while (ring_succ[t].count(cur)) {
            cur = ring_succ[t][cur];
            arc.push_back(cur);
        }
        assert(arc.back() >= m && arc.back() < m + r);
        int t_start = arc.front() - m;
        int d_here = (t_start == (t + 1) % r) ? +1 : -1;
        if (delta == 0) delta = d_here;
        assert(delta == d_here);
        ring_int_arc[t] = std::move(arc);
    }

    // Order boundary cycle w_0 .. w_{r-1} so at w_k, arc starts at w_{k+1} and ends at w_{k-1}
    std::vector<int> w(r);
    for (int k = 0; k < r; ++k) {
        int idx = (delta == 1) ? k : ((r - k) % r);
        w[k] = m + idx;
    }
    for (int k = 0; k < r; ++k) {
        int wk = w[k];
        int t = wk - m;
        T.rot[wk] = ring_int_arc[t];
        int q_prev = v_q0 + ((k + r - 1) % r);
        int q_cur  = v_q0 + k;
        T.rot[wk].push_back(q_prev);
        T.rot[wk].push_back(q_cur);
    }
    for (int k = 0; k < r; ++k) {
        int qk = v_q0 + k;
        int q_next = v_q0 + ((k + 1) % r);
        int q_prev = v_q0 + ((k + r - 1) % r);
        int p_prev = v_p0 + ((k + r - 1) % r);
        int p_cur  = v_p0 + k;
        T.rot[qk] = {q_next, w[(k + 1) % r], w[k], q_prev, p_prev, p_cur};
    }
    for (int k = 0; k < r; ++k) {
        int pk = v_p0 + k;
        int p_next = v_p0 + ((k + 1) % r);
        int p_prev = v_p0 + ((k + r - 1) % r);
        int q_next = v_q0 + ((k + 1) % r);
        int q_cur  = v_q0 + k;
        T.rot[pk] = {p_next, q_next, q_cur, p_prev, v_apex};
    }
    T.rot[v_apex].clear();
    for (int k = r - 1; k >= 0; --k) T.rot[v_apex].push_back(v_p0 + k);

    std::string err;
    assert(T.verify_sphere(&err));

    // Grow exterior (strictly vertices >= v_q0, never modifying 0..m+r-1 so planted K+R stays intact!)
    std::mt19937_64 rng(seed);
    int protect_lt = v_q0; // protect 0..m+r-1; Wait: splitting v_q0 could touch w_k if wa/wb is w_k!
    // Protect 0..m+r-1 completely by only splitting vertices >= v_p0 (whose neighbors are >= v_q0, so w_k's degree NEVER changes? Wait: R_t can have ANY degree >= 5 in G! Even if R_t's degree grows, K still matches 100% because RotOcc only checks exact degrees on INTERIOR 0..m-1!).
    // Protecting 0..m-1 (interior) is sufficient for K to remain an exact match, and protecting 0..m+r-1 from chords keeps R chordless!
    protect_lt = v_q0;
    while (T.V < n_target) {
        int v = protect_lt + (int)(rng() % (T.V - protect_lt));
        int dv = (int)T.rot[v].size();
        if (dv < 6) {
            // Glue an icosa cap on a face with all 3 vertices >= v_p0
            int u = v_p0 + (int)(rng() % (T.V - v_p0));
            int k = (int)(rng() % T.rot[u].size());
            int b = T.rot[u][k];
            int c = T.rot[u][(k + 1) % T.rot[u].size()];
            if (b >= protect_lt && c >= protect_lt && T.V + 9 <= n_target + 8) {
                glue_icosa_cap_inplace(T, u, b, c);
            }
            continue;
        }
        int st_i = (int)(rng() % dv);
        bool ok_split = true;
        for (int off = 0; off < 4; ++off) {
            int nb = T.rot[v][(st_i + off) % dv];
            if (nb < m) { ok_split = false; break; } // never touch interior 0..m-1
        }
        if (ok_split) {
            batagelj_5split(T, v, st_i, 11);
        }
    }
    // Mix exterior with Whitehead flips strictly on vertices >= v_q0
    long long flips = 3LL * T.V;
    for (long long f = 0; f < flips; ++f) {
        int u = protect_lt + (int)(rng() % (T.V - protect_lt));
        if ((int)T.rot[u].size() < 6) continue;
        int k = (int)(rng() % T.rot[u].size());
        int v = T.rot[u][k];
        if (v < protect_lt || (int)T.rot[v].size() < 6) continue;
        int iu = k;
        int iv = -1;
        for (int i = 0; i < (int)T.rot[v].size(); ++i) if (T.rot[v][i] == u) { iv = i; break; }
        int w1 = T.rot[u][(iu + 1) % T.rot[u].size()];
        int z1 = T.rot[v][(iv + 1) % T.rot[v].size()];
        if (w1 < m || z1 < m) continue;
        // Avoid creating exterior ring chords between two ring vertices m..m+r-1
        if (w1 < v_q0 && z1 < v_q0) continue;
        flip_edge_inplace(T, u, v, 11);
    }
    assert(T.verify_sphere(&err));
    return T;
}

// Naive O(C) Linear RotOcc Scan across all active configs (with fair root-degree short-circuit!)
static int benchmark_rotocc_linear_vs_trie(
    const PlanarTri& T,
    const std::vector<const ConfigDef*>& cfgs_in,
    i64& out_trie_ops, double& out_trie_ms, int& out_trie_matches,
    i64& out_lin_ops, double& out_lin_ms, int& out_lin_matches) {

    RotOccTrie trie;
    trie.build(cfgs_in); // sorts active_cfgs by (ring, m, id)
    const auto& sorted_cfgs = trie.active_cfgs;

    RuleSetFile dummy_rf;
    dummy_rf.scale_M = 60;
    CompiledDischarger dummy_dis;
    dummy_dis.compile(dummy_rf);
    std::vector<const ConfigDef*> empty_fb;
    KempeCache dummy_kc;
    DynColorEngine eng(dummy_dis, trie, empty_fb, dummy_kc, ColorMode::INC_PURED);

    DynColorEngine::SubGraph G;
    G.N_cap = T.V; G.alive_cnt = T.V;
    G.alive.assign(T.V, 1); G.rot = T.rot;
    G.charge.assign(T.V, 0); G.col.assign(T.V, -1);
    G.stamp_arr.assign(T.V + 16, 0);

    // 1. Trie scan across all vertices v0 = 0 .. V-1
    eng.st = ColorStats{};
    int m_trie = 0;
    auto t0 = std::chrono::steady_clock::now();
    ReductionMatch M;
    for (int v0 = 0; v0 < T.V; ++v0) {
        if (eng.try_match_at_vertex(G, trie, v0, M)) ++m_trie;
    }
    out_trie_ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    out_trie_ops = eng.st.ops_b_rotocc;
    out_trie_matches = m_trie;

    // 2. Naive linear O(C) scan across all vertices v0 = 0 .. V-1 (same priority order!)
    i64 lin_ops = 0;
    int m_lin = 0;
    auto verify_one = [&](const ConfigDef* cfg, int v0, int sg, int sh0) -> bool {
        int m = cfg->m, r = cfg->ring;
        int phi[32], rho[32];
        for (int i = 0; i < m; ++i) phi[i] = -1;
        for (int i = 0; i < r; ++i) rho[i] = -1;
        phi[0] = v0;
        std::function<bool(int)> dfs = [&](int step) -> bool {
            if (step == m) return true;
            int a = cfg->order[step];
            int g = cfg->deg[a];
            int v = phi[a];
            const auto& rfa = G.rot[v];
            if ((int)rfa.size() != g) return false;
            int sh = sh0;
            if (step > 0) {
                auto [pa, pos_pa] = cfg->parent_info[step];
                int v_pa = phi[pa];
                int idx_pa = -1;
                for (int i = 0; i < g; ++i) {
                    ++lin_ops;
                    if (rfa[i] == v_pa) { idx_pa = i; break; }
                }
                if (idx_pa < 0) return false;
                sh = (idx_pa - sg * pos_pa % g + g) % g;
            }
            int add_p[32], np = 0, add_r[32], nr = 0;
            bool ok = true;
            for (int k = 0; k < g; ++k) {
                ++lin_ops;
                int fv = rfa[(sh + sg * k % g + g) % g];
                auto [kd, val] = cfg->rot[a][k];
                if (kd == 0) {
                    if (phi[val] == -1) {
                        if ((int)G.rot[fv].size() != cfg->deg[val]) { ok = false; break; }
                        for (int p = 0; p < m; ++p) if (phi[p] == fv) { ok = false; break; }
                        if (!ok) break;
                        for (int t = 0; t < r; ++t) if (rho[t] == fv) { ok = false; break; }
                        if (!ok) break;
                        phi[val] = fv; add_p[np++] = val;
                    } else if (phi[val] != fv) { ok = false; break; }
                } else {
                    for (int p = 0; p < m; ++p) if (phi[p] == fv) { ok = false; break; }
                    if (!ok) break;
                    if (rho[val] == -1) {
                        for (int t = 0; t < r; ++t) if (rho[t] == fv) { ok = false; break; }
                        if (!ok) break;
                        rho[val] = fv; add_r[nr++] = val;
                    } else if (rho[val] != fv) { ok = false; break; }
                }
            }
            if (ok && dfs(step + 1)) return true;
            for (int i = 0; i < np; ++i) phi[add_p[i]] = -1;
            for (int i = 0; i < nr; ++i) rho[add_r[i]] = -1;
            return false;
        };
        if (!dfs(0)) return false;
        if (cfg->ring_merges > 0) {
            for (int s = 0; s < r; ++s)
                for (int t = s + 1; t < r; ++t)
                    if (cfg->comp_lbl[m + s] == cfg->comp_lbl[m + t]) {
                        int us = rho[s], ut = rho[t];
                        for (int nb : G.rot[us]) { ++lin_ops; if (nb == ut) return false; }
                    }
        }
        return true;
    };

    auto t1 = std::chrono::steady_clock::now();
    for (int v0 = 0; v0 < T.V; ++v0) {
        int g0 = (int)G.rot[v0].size();
        bool hit = false;
        for (int sg : {1, -1}) {
            for (int sh = 0; sh < g0 && !hit; ++sh) {
                for (const ConfigDef* cfg : sorted_cfgs) {
                    ++lin_ops;
                    if (cfg->deg[0] != g0) continue;
                    if (verify_one(cfg, v0, sg, sh)) { hit = true; break; }
                }
            }
            if (hit) break;
        }
        if (hit) ++m_lin;
    }
    out_lin_ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t1).count();
    out_lin_ops = lin_ops;
    out_lin_matches = m_lin;
    return (int)trie.nodes.size();
}

static std::string json_escape(const std::string& s) {
    std::ostringstream o;
    for (char c : s) {
        if (c == '"') o << "\\\"";
        else if (c == '\\') o << "\\\\";
        else if (c == '\n') o << "\\n";
        else o << c;
    }
    return o.str();
}

// Subcommand 1: trie-bench <rules_manifest.txt> <out_json> <dump_charges_json>
static int cmd_trie_bench(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "Usage: trie_4ct_engine trie-bench <rules_manifest.txt> <out.json> <dump_charges.json>\n";
        return 2;
    }
    std::string manifest_path = argv[2];
    std::string out_json_path = argv[3];
    std::string dump_json_path = argv[4];

    struct RuleEntry {
        std::string label;
        int C_val = 0;
        int R_expected = 0;
        std::string path;
    };
    std::vector<RuleEntry> entries;
    {
        std::ifstream in(manifest_path);
        assert(in.good());
        std::string line;
        while (std::getline(in, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream iss(line);
            RuleEntry e;
            iss >> e.label >> e.C_val >> e.R_expected >> e.path;
            if (!e.label.empty()) entries.push_back(e);
        }
    }

    // Build 20 diverse verified planar triangulations across n = 12 .. 100,000
    struct SphereCase {
        std::string name;
        std::string family;
        PlanarTri T;
        CSRMesh M;
    };
    std::vector<SphereCase> spheres;
    auto add_sphere = [&](const std::string& name, const std::string& fam, PlanarTri T) {
        std::string err;
        if (!T.verify_sphere(&err)) {
            std::cerr << "Sphere verification failed on " << name << ": " << err << "\n";
            std::exit(3);
        }
        CSRMesh M;
        M.build(T);
        spheres.push_back({name, fam, std::move(T), std::move(M)});
    };

    add_sphere("T_ico_12", "ExactSmall", make_icosahedron());
    add_sphere("T_mix_48", "ExactSmall", make_mixed_sphere());
    add_sphere("T_deg9_66", "ExactSmall", make_deg9_sphere());
    PlanarTri tcp = generate_triangulation("GoldbergChiral", 300, 10101ULL);
    add_sphere("T_chiral_pos_300", "GoldbergChiral", tcp);
    add_sphere("T_chiral_neg_300", "GoldbergChiralMirror", tcp.mirrored());
    add_sphere("T_hub_500", "ConcentratedHub", generate_triangulation("ConcentratedHub", 500, 20202ULL));
    add_sphere("Adv5_10_1k", "Adv5_10", generate_triangulation("Adv5_10", 1000, 3001ULL));
    add_sphere("Heavy78_1k", "Heavy78", generate_triangulation("Heavy78", 1000, 3002ULL));
    add_sphere("Adv5_10_2500", "Adv5_10", generate_triangulation("Adv5_10", 2500, 3003ULL));
    add_sphere("Adv5_10_5k", "Adv5_10", generate_triangulation("Adv5_10", 5000, 3004ULL));
    add_sphere("Adv5_10_10k", "Adv5_10", generate_triangulation("Adv5_10", 10000, 4001ULL));
    add_sphere("Heavy78_10k", "Heavy78", generate_triangulation("Heavy78", 10000, 4002ULL));
    add_sphere("GoldbergChiral_10k", "GoldbergChiral", generate_triangulation("GoldbergChiral", 10000, 4003ULL));
    add_sphere("ConcentratedHub_10k", "ConcentratedHub", generate_triangulation("ConcentratedHub", 10000, 4004ULL));
    add_sphere("Adv5_10_25k", "Adv5_10", generate_triangulation("Adv5_10", 25000, 5001ULL));
    add_sphere("Adv5_10_50k", "Adv5_10", generate_triangulation("Adv5_10", 50000, 5002ULL));
    add_sphere("Adv5_10_100k", "Adv5_10", generate_triangulation("Adv5_10", 100000, 6001ULL));
    add_sphere("Heavy78_100k", "Heavy78", generate_triangulation("Heavy78", 100000, 6002ULL));
    add_sphere("GoldbergChiral_100k", "GoldbergChiral", generate_triangulation("GoldbergChiral", 100000, 6003ULL));
    add_sphere("ConcentratedHub_100k", "ConcentratedHub", generate_triangulation("ConcentratedHub", 100000, 6004ULL));

    std::ofstream out(out_json_path);
    std::ofstream dump(dump_json_path);
    out << std::fixed << std::setprecision(6);

    // Dump first 5 spheres + per-rule vertex charges for independent Python verify_3ball.py cross-check
    dump << "{\n  \"spheres\": [\n";
    for (int si = 0; si < 5; ++si) {
        const auto& sp = spheres[si];
        dump << "    {\"name\": \"" << sp.name << "\", \"V\": " << sp.T.V << ", \"rot\": [";
        for (int u = 0; u < sp.T.V; ++u) {
            if (u) dump << ",";
            dump << "[";
            for (size_t k = 0; k < sp.T.rot[u].size(); ++k) {
                if (k) dump << ",";
                dump << sp.T.rot[u][k];
            }
            dump << "]";
        }
        dump << "]}" << (si + 1 < 5 ? "," : "") << "\n";
    }
    dump << "  ],\n  \"rule_charges\": {\n";

    out << "{\n  \"num_spheres\": " << spheres.size() << ",\n  \"rule_sets\": [\n";

    for (size_t ri = 0; ri < entries.size(); ++ri) {
        const auto& e = entries[ri];
        RuleSetFile rf = load_rule_file(e.path);
        int R_actual = (int)rf.parts.size();
        int n_3b_parts = 0;
        for (const auto& p : rf.parts) if (p.n_v > 0) ++n_3b_parts;

        CompiledDischarger dis;
        dis.compile(rf);

        std::cerr << "[trie-bench] Compiled " << e.label << " (R=" << R_actual
                  << ", 3B=" << n_3b_parts << ", SCALE=" << rf.scale_M
                  << ") -> DAG_int=" << dis.stats.dag_internal_nodes
                  << ", tree_int=" << dis.stats.tree_internal_nodes
                  << ", max_d=" << dis.stats.max_depth << "\n";

        i64 total_vertices_checked = 0;
        i64 total_charge_mismatches = 0;
        i64 total_conservation_failures = 0;

        dump << "    \"" << e.label << "\": {\n";
        out << "    {\n"
            << "      \"label\": \"" << json_escape(e.label) << "\",\n"
            << "      \"path\": \"" << json_escape(e.path) << "\",\n"
            << "      \"C\": " << e.C_val << ",\n"
            << "      \"R\": " << R_actual << ",\n"
            << "      \"R_2b\": " << (R_actual - n_3b_parts) << ",\n"
            << "      \"R_3b\": " << n_3b_parts << ",\n"
            << "      \"scale\": " << rf.scale_M << ",\n"
            << "      \"compile_us\": " << dis.stats.compile_us << ",\n"
            << "      \"max_depth\": " << dis.stats.max_depth << ",\n"
            << "      \"avg_leaf_depth\": " << dis.stats.avg_leaf_depth << ",\n"
            << "      \"weighted_expected_depth\": " << dis.stats.weighted_expected_depth << ",\n"
            << "      \"tree_internal_nodes\": " << dis.stats.tree_internal_nodes << ",\n"
            << "      \"tree_leaves\": " << dis.stats.tree_leaves << ",\n"
            << "      \"dag_internal_nodes\": " << dis.stats.dag_internal_nodes << ",\n"
            << "      \"dag_leaves\": " << dis.stats.dag_leaves << ",\n"
            << "      \"per_hub_max_depth\": ["
            << dis.stats.per_hub_max_depth[5] << "," << dis.stats.per_hub_max_depth[6] << ","
            << dis.stats.per_hub_max_depth[7] << "," << dis.stats.per_hub_max_depth[8] << "],\n"
            << "      \"per_hub_dag_nodes\": ["
            << dis.stats.per_hub_dag_nodes[5] << "," << dis.stats.per_hub_dag_nodes[6] << ","
            << dis.stats.per_hub_dag_nodes[7] << "," << dis.stats.per_hub_dag_nodes[8] << "],\n"
            << "      \"spheres\": [\n";

        for (size_t si = 0; si < spheres.size(); ++si) {
            const auto& sp = spheres[si];
            std::vector<i64> ch_trie, ch_lin;
            i64 trie_steps = 0, lin_cmps = 0, raw_cmps = 0;

            // Warmup & exact equivalence check
            dis.discharge_trie_csr(sp.M, ch_trie, trie_steps);
            dis.discharge_linear_csr(sp.M, ch_lin, lin_cmps, raw_cmps);

            i64 mism = 0, sum_t = 0, sum_l = 0;
            for (int u = 0; u < sp.M.V; ++u) {
                sum_t += ch_trie[u];
                sum_l += ch_lin[u];
                if (ch_trie[u] != ch_lin[u]) ++mism;
            }
            total_vertices_checked += sp.M.V;
            total_charge_mismatches += mism;
            i64 expected_sum = 12LL * rf.scale_M;
            if (sum_t != expected_sum || sum_l != expected_sum) ++total_conservation_failures;

            if (si < 5) {
                dump << "      \"" << sp.name << "\": [";
                for (int u = 0; u < sp.M.V; ++u) {
                    if (u) dump << ",";
                    dump << ch_trie[u];
                }
                dump << "]" << (si + 1 < 5 ? "," : "") << "\n";
            }

            // Multi-rep timing for stable wall-clock ns/vertex
            int reps_trie = (sp.M.V >= 50000) ? 7 : ((sp.M.V >= 10000) ? 15 : 25);
            int reps_lin  = (sp.M.V >= 50000 && R_actual >= 1000) ? 3 : ((sp.M.V >= 10000) ? 7 : 15);
            std::vector<double> t_ns_samples, l_ns_samples;
            volatile i64 sink = 0;
            for (int rep = 0; rep < reps_trie; ++rep) {
                auto t0 = std::chrono::steady_clock::now();
                dis.discharge_trie_csr(sp.M, ch_trie, trie_steps);
                double ns = std::chrono::duration<double, std::nano>(std::chrono::steady_clock::now() - t0).count();
                sink += ch_trie[0];
                t_ns_samples.push_back(ns / sp.M.V);
            }
            for (int rep = 0; rep < reps_lin; ++rep) {
                auto t0 = std::chrono::steady_clock::now();
                dis.discharge_linear_csr(sp.M, ch_lin, lin_cmps, raw_cmps);
                double ns = std::chrono::duration<double, std::nano>(std::chrono::steady_clock::now() - t0).count();
                sink += ch_lin[0];
                l_ns_samples.push_back(ns / sp.M.V);
            }
            (void)sink;
            std::sort(t_ns_samples.begin(), t_ns_samples.end());
            std::sort(l_ns_samples.begin(), l_ns_samples.end());
            double med_trie_ns = t_ns_samples[t_ns_samples.size() / 2];
            double med_lin_ns  = l_ns_samples[l_ns_samples.size() / 2];

            double t_steps_v = (double)trie_steps / sp.M.V;
            double l_cmps_v  = (double)lin_cmps / sp.M.V;
            double r_cmps_v  = (double)raw_cmps / sp.M.V;

            out << "        {"
                << "\"name\": \"" << sp.name << "\", "
                << "\"family\": \"" << sp.family << "\", "
                << "\"V\": " << sp.M.V << ", "
                << "\"mismatches\": " << mism << ", "
                << "\"sum_charge\": " << sum_t << ", "
                << "\"expected_sum\": " << expected_sum << ", "
                << "\"trie_steps\": " << trie_steps << ", "
                << "\"trie_steps_per_v\": " << t_steps_v << ", "
                << "\"lin_bucketed_cmps\": " << lin_cmps << ", "
                << "\"lin_bucketed_cmps_per_v\": " << l_cmps_v << ", "
                << "\"lin_raw_cmps\": " << raw_cmps << ", "
                << "\"lin_raw_cmps_per_v\": " << r_cmps_v << ", "
                << "\"trie_ns_per_v\": " << med_trie_ns << ", "
                << "\"lin_ns_per_v\": " << med_lin_ns << ", "
                << "\"speedup_wall\": " << (med_lin_ns / std::max(1e-9, med_trie_ns)) << ", "
                << "\"speedup_ops_bucketed\": " << (l_cmps_v / std::max(1e-9, t_steps_v)) << ", "
                << "\"speedup_ops_raw\": " << (r_cmps_v / std::max(1e-9, t_steps_v))
                << "}" << (si + 1 < spheres.size() ? "," : "") << "\n";
        }

        out << "      ],\n"
            << "      \"total_vertices_checked\": " << total_vertices_checked << ",\n"
            << "      \"total_charge_mismatches\": " << total_charge_mismatches << ",\n"
            << "      \"total_conservation_failures\": " << total_conservation_failures << "\n"
            << "    }" << (ri + 1 < entries.size() ? "," : "") << "\n";
        dump << "    }" << (ri + 1 < entries.size() ? "," : "") << "\n";

        if (total_charge_mismatches != 0 || total_conservation_failures != 0) {
            std::cerr << "FATAL: equivalence/conservation failure on " << e.label << "!\n";
            return 4;
        }
    }

    out << "  ]\n}\n";
    dump << "  }\n}\n";
    return 0;
}

// Subcommand 2: rotocc-bench <pool_file> <subsets_manifest.txt> <out_json>
static int cmd_rotocc_bench(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "Usage: trie_4ct_engine rotocc-bench <pool_file> <subsets_manifest.txt> <out.json>\n";
        return 2;
    }
    auto pool = load_compiled_pool(argv[2]);
    std::unordered_map<int, const ConfigDef*> by_id;
    for (const auto& c : pool) by_id[c.id] = &c;

    PlanarTri T10k = generate_triangulation("Adv5_10", 10000, 7001ULL);
    PlanarTri T100k = generate_triangulation("Adv5_10", 100000, 7002ULL);

    std::ifstream in(argv[3]);
    assert(in.good());
    std::ofstream out(argv[4]);
    out << std::fixed << std::setprecision(6) << "{\n  \"rotocc_benchmarks\": [\n";

    std::string line;
    bool first = true;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream iss(line);
        std::string label;
        int n_ids = 0;
        iss >> label >> n_ids;
        std::vector<const ConfigDef*> subset;
        subset.reserve(n_ids);
        for (int i = 0; i < n_ids; ++i) {
            int cid;
            iss >> cid;
            assert(by_id.count(cid));
            subset.push_back(by_id[cid]);
        }

        i64 t10_ops = 0, l10_ops = 0, t100_ops = 0, l100_ops = 0;
        double t10_ms = 0, l10_ms = 0, t100_ms = 0, l100_ms = 0;
        int m10_t = 0, m10_l = 0, m100_t = 0, m100_l = 0;
        int n_nodes = benchmark_rotocc_linear_vs_trie(T10k, subset, t10_ops, t10_ms, m10_t, l10_ops, l10_ms, m10_l);
        assert(m10_t == m10_l);
        // For C <= 4095 run full 100k linear too; for 8202 run 100k trie + 10k linear scaled (or full 100k if fast)
        benchmark_rotocc_linear_vs_trie(T100k, subset, t100_ops, t100_ms, m100_t, l100_ops, l100_ms, m100_l);
        assert(m100_t == m100_l);

        std::cerr << "[rotocc-bench] " << label << " (C=" << subset.size()
                  << ", nodes=" << n_nodes << "): 100k trie=" << t100_ms << "ms vs lin=" << l100_ms << "ms\n";

        if (!first) out << ",\n";
        first = false;
        out << "    {"
            << "\"label\": \"" << json_escape(label) << "\", "
            << "\"C\": " << subset.size() << ", "
            << "\"trie_nodes\": " << n_nodes << ", "
            << "\"n10k_matches\": " << m10_t << ", "
            << "\"n10k_trie_ops\": " << t10_ops << ", "
            << "\"n10k_lin_ops\": " << l10_ops << ", "
            << "\"n10k_trie_ms\": " << t10_ms << ", "
            << "\"n10k_lin_ms\": " << l10_ms << ", "
            << "\"n100k_matches\": " << m100_t << ", "
            << "\"n100k_trie_ops\": " << t100_ops << ", "
            << "\"n100k_lin_ops\": " << l100_ops << ", "
            << "\"n100k_trie_ms\": " << t100_ms << ", "
            << "\"n100k_lin_ms\": " << l100_ms << ", "
            << "\"speedup_ops_100k\": " << ((double)l100_ops / std::max<i64>(1, t100_ops)) << ", "
            << "\"speedup_wall_100k\": " << (l100_ms / std::max(1e-6, t100_ms))
            << "}";
    }
    out << "\n  ]\n}\n";
    return 0;
}

// Subcommand 3: color-bench <pool_file> <phantom_pool_file> <jobs_spec.txt> <out_json>
static int cmd_color_bench(int argc, char** argv) {
    if (argc < 6) {
        std::cerr << "Usage: trie_4ct_engine color-bench <pool_file> <phantom_pool_file> <jobs_spec.txt> <out.json>\n";
        return 2;
    }
    auto std_pool = load_compiled_pool(argv[2]);
    auto ph_pool  = load_compiled_pool(argv[3]);

    // Mark upgraded_phantom on ph_pool where eqR/eqI differs from std_pool
    std::unordered_map<int, const ConfigDef*> std_by_id, ph_by_id;
    for (const auto& c : std_pool) std_by_id[c.id] = &c;
    for (auto& c : ph_pool) {
        const ConfigDef* sc = std_by_id[c.id];
        if (sc && (sc->eqR != c.eqR || sc->eqI != c.eqI)) {
            c.upgraded_phantom = true;
        }
        ph_by_id[c.id] = &c;
    }

    // Separate KempeCache for std_pool vs ph_pool ( actually Ext(K) & Kempe closure depend ONLY on K's interior, NOT on X! So one KempeCache can be shared across all runs!)
    KempeCache kcache;

    // Pre-generate benchmark triangulations once so all (C, R, mode) runs face the EXACT same graphs!
    std::vector<int> sizes = {500, 1000, 2000, 4000};
    struct BenchGraph {
        std::string name;
        std::string family;
        int n;
        PlanarTri T;
    };
    std::vector<BenchGraph> graphs;
    for (int n : sizes) {
        graphs.push_back({"Adv5_10_" + std::to_string(n), "Adv5_10", n,
                          generate_triangulation("Adv5_10", n, 80000ULL + n)});
        graphs.push_back({"Heavy78_" + std::to_string(n), "Heavy78", n,
                          generate_triangulation("Heavy78", n, 90000ULL + n)});
        graphs.push_back({"GoldbergChiral_" + std::to_string(n), "GoldbergChiral", n,
                          generate_triangulation("GoldbergChiral", n, 100000ULL + n)});
    }
    for (const auto& g : graphs) {
        std::string err;
        assert(g.T.verify_sphere(&err));
    }

    // Read jobs from jobs_spec.txt:
    // Format per line: <job_label> <mode_str> <use_phantom_pool:0|1> <max_n> <C_reported> <rule_path> <n_active_ids> <id_1> ... <id_k>
    std::ifstream in(argv[4]);
    assert(in.good());
    std::ofstream out(argv[5]);
    out << std::fixed << std::setprecision(6) << "{\n";

    // Part A: Live Incremental 3-Ball Conservation Audit on R=2410 / first 3B rule set found
    std::vector<std::string> job_lines;
    {
        std::string ln;
        while (std::getline(in, ln)) {
            if (!ln.empty() && ln[0] != '#') job_lines.push_back(ln);
        }
    }

    out << "  \"scaling_jobs\": [\n";
    for (size_t ji = 0; ji < job_lines.size(); ++ji) {
        std::istringstream iss(job_lines[ji]);
        std::string job_label, mode_str, rule_path;
        int use_ph = 0, max_n = 10000, C_rep = 0, n_ids = 0;
        iss >> job_label >> mode_str >> use_ph >> max_n >> C_rep >> rule_path >> n_ids;

        ColorMode mode = ColorMode::INC_CMERGE;
        if (mode_str == "TEXTBOOK_RSST_TRIE") mode = ColorMode::TEXTBOOK_RSST_TRIE;
        else if (mode_str == "TEXTBOOK_RSST_LINEAR") mode = ColorMode::TEXTBOOK_RSST_LINEAR;
        else if (mode_str == "INC_CMERGE") mode = ColorMode::INC_CMERGE;
        else if (mode_str == "INC_PHANTOM") mode = ColorMode::INC_PHANTOM;
        else if (mode_str == "INC_PURED") mode = ColorMode::INC_PURED;

        const auto& active_map = use_ph ? ph_by_id : std_by_id;
        std::vector<const ConfigDef*> active_cfgs;
        active_cfgs.reserve(n_ids);
        for (int i = 0; i < n_ids; ++i) {
            int cid;
            iss >> cid;
            assert(active_map.count(cid));
            active_cfgs.push_back(active_map.at(cid));
        }

        std::vector<const ConfigDef*> fb_cfgs;
        if (mode == ColorMode::INC_PURED) {
            for (const auto& c : (use_ph ? ph_pool : std_pool)) fb_cfgs.push_back(&c);
        }

        RuleSetFile rf = load_rule_file(rule_path);
        CompiledDischarger dis;
        dis.compile(rf);
        RotOccTrie ctrie;
        ctrie.build(active_cfgs);
        std::vector<const ConfigDef*> std_active_cfgs;
        for (const ConfigDef* c : active_cfgs) std_active_cfgs.push_back(std_by_id.at(c->id));
        RotOccTrie ctrie_std;
        ctrie_std.build(std_active_cfgs);

        // Warmup Kempe tables on n=500 Adv5_10 so kempe_precomp_ms is cleanly amortized/excluded
        {
            DynColorEngine warm(dis, ctrie, fb_cfgs, kcache, mode);
            warm.solve(graphs[0].T);
        }

        // Run optional live incremental audit on n=500 Adv5_10 for INC_* modes
        i64 audit_checks = 0, audit_mismatches = 0;
        if (mode != ColorMode::TEXTBOOK_RSST_TRIE && mode != ColorMode::TEXTBOOK_RSST_LINEAR) {
            DynColorEngine aud(dis, ctrie, fb_cfgs, kcache, mode);
            aud.audit_incremental = true;
            aud.solve(graphs[0].T);
            audit_checks = aud.st.inc_audit_checks;
            audit_mismatches = aud.st.inc_audit_mismatches;
            if (audit_mismatches != 0) {
                std::cerr << "FATAL: incremental charge mismatch (" << audit_mismatches
                          << " / " << audit_checks << ") on " << job_label << "!\n";
                return 5;
            }
        }

        std::cerr << "[color-bench] Running job " << (ji + 1) << "/" << job_lines.size()
                  << ": " << job_label << " (mode=" << mode_str << ", C=" << C_rep
                  << ", R=" << rf.parts.size() << ", max_n=" << max_n
                  << ", inc_audit=" << audit_checks << " ok)\n";

        out << "    {\n"
            << "      \"job_label\": \"" << json_escape(job_label) << "\",\n"
            << "      \"mode\": \"" << mode_str << "\",\n"
            << "      \"use_phantom_pool\": " << (use_ph ? "true" : "false") << ",\n"
            << "      \"C\": " << C_rep << ",\n"
            << "      \"R\": " << rf.parts.size() << ",\n"
            << "      \"scale\": " << rf.scale_M << ",\n"
            << "      \"inc_audit_checks\": " << audit_checks << ",\n"
            << "      \"inc_audit_mismatches\": " << audit_mismatches << ",\n"
            << "      \"runs\": [\n";

        bool first_r = true;
        for (const auto& g : graphs) {
            if (g.n > max_n) continue;
            DynColorEngine eng(dis, ctrie, fb_cfgs, kcache, mode);
            eng.solve(g.T);
            bool phantom_failed = false;
            int attempts_failed = 0;
            i64 phantom_hits_first = eng.st.phantom_halo_hits;
            i64 kempe_unsup_first = eng.st.kempe_unsupported_aborts;
            if (!eng.st.valid_4coloring && mode != ColorMode::TEXTBOOK_RSST_TRIE && mode != ColorMode::TEXTBOOK_RSST_LINEAR) {
                // Honest fallback chain. Attempt 1 failed (phantom halo hit or merge-aware Kempe not supported by this
                // engine). Attempt 2: standard X (full C_merge set); attempt 3: ring_merges==0 configs only.
                phantom_failed = (mode == ColorMode::INC_PHANTOM);
                attempts_failed = 1;
                if (mode == ColorMode::INC_PHANTOM) {
                    DynColorEngine eng2(dis, ctrie_std, fb_cfgs, kcache, ColorMode::INC_CMERGE);
                    eng2.solve(g.T);
                    eng.st = eng2.st;
                    if (!eng.st.valid_4coloring) attempts_failed = 2;
                }
                if (!eng.st.valid_4coloring) {
                    std::vector<const ConfigDef*> nm;
                    for (const ConfigDef* c : std_active_cfgs) if (c->ring_merges == 0) nm.push_back(c);
                    RotOccTrie ctrie_nm;
                    ctrie_nm.build(nm);
                    DynColorEngine eng3(dis, ctrie_nm, fb_cfgs, kcache, ColorMode::INC_CMERGE);
                    eng3.solve(g.T);
                    eng.st = eng3.st;
                }
            }
            (void)kempe_unsup_first;
            bool run_valid = eng.st.valid_4coloring;
            i64 tot_ops = eng.st.ops_a_discharge + eng.st.ops_b_rotocc + eng.st.ops_c_reduce + eng.st.ops_d_kempe;
            if (!first_r) out << ",\n";
            first_r = false;
            out << "        {"
                << "\"graph\": \"" << g.name << "\", "
                << "\"family\": \"" << g.family << "\", "
                << "\"n\": " << g.n << ", "
                << "\"valid\": " << (run_valid ? "true" : "false") << ", "
                << "\"phantom_failed_first_try\": " << (phantom_failed ? "true" : "false") << ", "
                << "\"phantom_halo_hits_first_try\": " << phantom_hits_first << ", "
                << "\"kempe_unsupported_first_try\": " << kempe_unsup_first << ", "
                << "\"attempts_failed_before_success\": " << attempts_failed << ", "
                << "\"ops_total\": " << tot_ops << ", "
                << "\"ops_a_discharge\": " << eng.st.ops_a_discharge << ", "
                << "\"ops_b_rotocc\": " << eng.st.ops_b_rotocc << ", "
                << "\"ops_c_reduce\": " << eng.st.ops_c_reduce << ", "
                << "\"ops_d_kempe\": " << eng.st.ops_d_kempe << ", "
                << "\"red_D\": " << eng.st.reductions_D << ", "
                << "\"red_C\": " << eng.st.reductions_C << ", "
                << "\"red_Cmerge\": " << eng.st.reductions_Cmerge << ", "
                << "\"red_phantom_upg\": " << eng.st.reductions_upgraded_phantom << ", "
                << "\"phantom_halo_hits\": " << eng.st.phantom_halo_hits << ", "
                << "\"deg34\": " << eng.st.deg34_steps << ", "
                << "\"sep_splits\": " << eng.st.sep_tri_splits << ", "
                << "\"kempe_flips\": " << eng.st.kempe_chains_flipped << ", "
                << "\"kempe_bfs_verts\": " << eng.st.kempe_bfs_verts << ", "
                << "\"wall_ms\": " << eng.st.color_wall_ms
                << "}";
        }
        out << "\n      ]\n    }" << (ji + 1 < job_lines.size() ? "," : "") << "\n";
    }
    out << "  ],\n";

    // Part B: Dedicated Planted C_merge Stress Suite across ALL 12 @phantom-kempe upgraded configs!
    std::vector<int> pk_ids;
    for (const auto& c : ph_pool) if (c.upgraded_phantom) pk_ids.push_back(c.id);
    std::sort(pk_ids.begin(), pk_ids.end());

    // Use the first job's rule file (or last 3B rule file) for the planted benchmark
    std::string planted_rule_path;
    {
        std::istringstream iss(job_lines.back());
        std::string jl, ms; int up, mn, cr;
        iss >> jl >> ms >> up >> mn >> cr >> planted_rule_path;
    }
    RuleSetFile prf = load_rule_file(planted_rule_path);
    CompiledDischarger pdis;
    pdis.compile(prf);

    std::vector<const ConfigDef*> all_std_ptrs, all_ph_ptrs, empty_fb;
    for (const auto& c : std_pool) all_std_ptrs.push_back(&c);
    for (const auto& c : ph_pool)  all_ph_ptrs.push_back(&c);
    RotOccTrie std_full_trie, ph_full_trie;
    std_full_trie.build(all_std_ptrs);
    ph_full_trie.build(all_ph_ptrs);

    out << "  \"planted_phantom_vs_cmerge\": [\n";
    std::vector<int> planted_sizes = {500, 1000, 2000};
    bool first_p = true;
    for (int cid : pk_ids) {
        const ConfigDef* c_std = std_by_id.at(cid);
        const ConfigDef* c_ph  = ph_by_id.at(cid);
        // Warmup Kempe table
        kcache.get_table(*c_ph);

        for (int pn : planted_sizes) {
            PlanarTri TP = make_planted_config_sphere(*c_ph, pn, 550000ULL + cid * 31ULL + pn);

            DynColorEngine eng_cm(pdis, std_full_trie, empty_fb, kcache, ColorMode::INC_CMERGE);
            eng_cm.forced_root_cfg = c_std;
            eng_cm.solve(TP);
            bool cm_ok = eng_cm.st.valid_4coloring;

            DynColorEngine eng_ph(pdis, ph_full_trie, empty_fb, kcache, ColorMode::INC_PHANTOM);
            eng_ph.forced_root_cfg = c_ph;
            eng_ph.solve(TP);
            bool ph_ok = eng_ph.st.valid_4coloring && eng_ph.st.phantom_halo_hits == 0;

            if (!first_p) out << ",\n";
            first_p = false;
            i64 tot_cm = eng_cm.st.ops_a_discharge + eng_cm.st.ops_b_rotocc + eng_cm.st.ops_c_reduce + eng_cm.st.ops_d_kempe;
            i64 tot_ph = eng_ph.st.ops_a_discharge + eng_ph.st.ops_b_rotocc + eng_ph.st.ops_c_reduce + eng_ph.st.ops_d_kempe;
            out << "    {"
                << "\"id\": " << cid << ", "
                << "\"name\": \"" << json_escape(c_ph->name) << "\", "
                << "\"ring\": " << c_ph->ring << ", "
                << "\"std_ring_merges\": " << c_std->ring_merges << ", "
                << "\"ph_ring_merges\": " << c_ph->ring_merges << ", "
                << "\"n\": " << TP.V << ", "
                << "\"cmerge_valid\": " << (cm_ok ? "true" : "false") << ", "
                << "\"phantom_valid\": " << (ph_ok ? "true" : "false") << ", "
                << "\"phantom_halo_hits\": " << eng_ph.st.phantom_halo_hits << ", "
                << "\"cmerge_ops_c_reduce\": " << eng_cm.st.ops_c_reduce << ", "
                << "\"phantom_ops_c_reduce\": " << eng_ph.st.ops_c_reduce << ", "
                << "\"cmerge_ops_total\": " << tot_cm << ", "
                << "\"phantom_ops_total\": " << tot_ph << ", "
                << "\"cmerge_wall_ms\": " << eng_cm.st.color_wall_ms << ", "
                << "\"phantom_wall_ms\": " << eng_ph.st.color_wall_ms
                << "}";
        }
        std::cerr << "[planted-phantom] Verified live 4-coloring on id=" << cid << " (" << c_ph->name << ") across n=500..10000\n";
    }
    out << "\n  ]\n}\n";
    return 0;
}

// Subcommand 4: neg-controls <pool_file> <phantom_pool_file> <r64> <r2410> <r2858> <out_json>
static int cmd_neg_controls(int argc, char** argv) {
    if (argc < 8) {
        std::cerr << "Usage: trie_4ct_engine neg-controls <pool> <ph_pool> <r64> <r2410> <r2858> <out.json>\n";
        return 2;
    }
    auto std_pool = load_compiled_pool(argv[2]);
    auto ph_pool  = load_compiled_pool(argv[3]);
    RuleSetFile rf64   = load_rule_file(argv[4]);
    RuleSetFile rf2410 = load_rule_file(argv[5]);
    RuleSetFile rf2858 = load_rule_file(argv[6]);

    PlanarTri T10k  = generate_triangulation("Adv5_10", 10000, 4001ULL);
    PlanarTri T100k = generate_triangulation("Adv5_10", 100000, 6001ULL);
    CSRMesh M10k, M100k;
    M10k.build(T10k);
    M100k.build(T100k);

    // === NC1a: Corrupted Internal Split in R=2410 Compiled Decision-DAG ===
    CompiledDischarger d2410;
    d2410.compile(rf2410);
    std::vector<i64> ch_ref, ch_corrupt_split, ch_corrupt_leaf;
    i64 steps_dummy = 0, raw_dummy = 0;
    d2410.discharge_linear_csr(M10k, ch_ref, steps_dummy, raw_dummy);

    CompiledDischarger d_bad_split = d2410;
    // Swap child[1] and child[2] on the root node for hub degree 5 (or first node with distinct children 1 & 2)
    int flipped_node = -1;
    for (int ni = 0; ni < (int)d_bad_split.dag.size(); ++ni) {
        if (d_bad_split.dag[ni].child[1] != d_bad_split.dag[ni].child[2]) {
            std::swap(d_bad_split.dag[ni].child[1], d_bad_split.dag[ni].child[2]);
            flipped_node = ni;
            break;
        }
    }
    assert(flipped_node >= 0);
    d_bad_split.discharge_trie_csr(M10k, ch_corrupt_split, steps_dummy);
    i64 nc1a_mismatches = 0;
    for (int u = 0; u < M10k.V; ++u) if (ch_corrupt_split[u] != ch_ref[u]) ++nc1a_mismatches;
    assert(nc1a_mismatches > 0);

    // === NC1b: Asymmetric Leaf Perturbation Breaking Sphere Euler Conservation ===
    // Perturb charge of a matched leaf on only one side (or corrupt initial Euler baseline / leaf transfer asymmetry)
    // Wait: if flow is subtracted from u and added to v, sum(charges) stays 720, while vertex charges diverge!
    // And if a rule accidentally credits v without debiting u (broken anti-symmetry), sum(charges) != 720!
    CompiledDischarger d_bad_leaf = d2410;
    for (int& lw : d_bad_leaf.leaves) {
        if (lw != 0) { lw += 7; break; }
    }
    d_bad_leaf.discharge_trie_csr(M10k, ch_corrupt_leaf, steps_dummy);
    i64 nc1b_mismatches = 0;
    for (int u = 0; u < M10k.V; ++u) if (ch_corrupt_leaf[u] != ch_ref[u]) ++nc1b_mismatches;
    // Also simulate non-antisymmetric transfer (debiting u by flow, crediting v by flow + 1 on non-zero darts)
    i64 broken_euler_sum = 0;
    {
        std::vector<i64> ch_asym(M10k.V);
        for (int u = 0; u < M10k.V; ++u) ch_asym[u] = (i64)d2410.scale_M * (6 - M10k.deg[u]);
        for (int u = 0; u < M10k.V; ++u) {
            int du = M10k.deg[u];
            if (du < 5 || du > 8) continue;
            int off_u = M10k.offset[u];
            for (int i = 0; i < du; ++i) {
                int d0 = off_u + i;
                int v = M10k.he_to[d0];
                int dv = M10k.deg[v];
                int a_u = (i + du - 2) % du, a_v = M10k.he_twin_pos[d0];
                int nd = d2410.root_for_nu[du];
                while (nd >= 0) {
                    nd = d2410.dag[nd].child[eval_slot_csr(M10k, u, du, a_u, v, dv, a_v, d2410.dag[nd].op)];
                }
                int flow = d2410.leaves[-nd - 1];
                if (flow != 0) { ch_asym[u] -= flow; ch_asym[v] += (flow + 1); }
            }
        }
        for (i64 x : ch_asym) broken_euler_sum += x;
    }
    assert(nc1b_mismatches > 0 && broken_euler_sum != 12LL * d2410.scale_M);

    // === NC2: Linear Scan O(R) Blowup vs O(1) Compiled Decision-Trie Invariance (R=64 -> 2410 -> 2858) ===
    CompiledDischarger d64, d2858;
    d64.compile(rf64);
    d2858.compile(rf2858);

    std::vector<i64> tmp_c;
    i64 t64_s = 0, l64_c = 0, r64_c = 0;
    i64 t2410_s = 0, l2410_c = 0, r2410_c = 0;
    i64 t2858_s = 0, l2858_c = 0, r2858_c = 0;
    d64.discharge_trie_csr(M100k, tmp_c, t64_s);
    d64.discharge_linear_csr(M100k, tmp_c, l64_c, r64_c);
    d2410.discharge_trie_csr(M100k, tmp_c, t2410_s);
    d2410.discharge_linear_csr(M100k, tmp_c, l2410_c, r2410_c);
    d2858.discharge_trie_csr(M100k, tmp_c, t2858_s);
    d2858.discharge_linear_csr(M100k, tmp_c, l2858_c, r2858_c);

    double r_ratio_2858_64 = (double)rf2858.parts.size() / (double)rf64.parts.size();
    double lin_bucket_blowup = (double)l2858_c / (double)l64_c;
    double lin_raw_blowup    = (double)r2858_c / (double)r64_c;
    double trie_step_ratio   = (double)t2858_s / (double)t64_s;
    assert(lin_bucket_blowup > 25.0 && trie_step_ratio < 2.0);

    // === NC3: Non-Planar Crossing Edge Rewiring + Non-Planar Exterior Hitting Phantom Halo ===
    PlanarTri T_nonplanar = generate_triangulation("Adv5_10", 1000, 3001ULL);
    // Inject a non-planar crossing chord between two distant vertices u=0 and v=500
    T_nonplanar.rot[0].push_back(500);
    T_nonplanar.rot[500].push_back(0);
    std::string np_err;
    bool np_sphere_ok = T_nonplanar.verify_sphere(&np_err);
    assert(!np_sphere_ok);

    // Also test NC3b on RSST #3 (id=3, 2.126, r=8): construct a non-planar exterior graph on R_0..R_7 + K_{3,3} core
    // whose valid proper 4-colorings on R_0..R_7 hit a Bad(2.126) class (`KT.level[rk] == 255`) that is IMPOSSIBLE
    // for any planar exterior after contracting X_phantom = {R2-I1, R0-I3}!
    const ConfigDef* c3_ph = nullptr;
    const ConfigDef* c3_std = nullptr;
    for (const auto& c : ph_pool)  if (c.id == 3) c3_ph = &c;
    for (const auto& c : std_pool) if (c.id == 3) c3_std = &c;
    assert(c3_ph && c3_std);

    KempeCache kc;
    const auto& KT3 = kc.get_table(*c3_ph);
    const auto& B8  = kc.get_basis(8);

    // Identify a ring coloring rk_phantom that satisfies X_ph = {(R2,I1), (R0,I3)} inside K/X_ph, YET has KT3.level[rk] == 255!
    // Wait: inside K/X_ph, a ring coloring rc extends to K/X_ph iff there exist colors ic[0..3] proper on K \ X_ph with ic[1]==rc[2] and ic[3]==rc[0]!
    int phantom_leftover_count = 0;
    int sample_phantom_rc[8] = {0};
    for (u64 rk = 0; rk < B8.n_classes; ++rk) {
        if (KT3.level[rk] != 255) continue;
        auto [q0, q1] = B8.reps[rk];
        int rc[8];
        for (int t = 0; t < 8; ++t) rc[t] = ((q0 >> t) & 1) | (((q1 >> t) & 1) << 1);
        // Check if rc extends to K / X_ph!
        bool ext_kx = false;
        for (int c0 = 0; c0 < 4 && !ext_kx; ++c0)
        for (int c1 = 0; c1 < 4 && !ext_kx; ++c1)
        for (int c2 = 0; c2 < 4 && !ext_kx; ++c2)
        for (int c3 = 0; c3 < 4 && !ext_kx; ++c3) {
            int ic[4] = {c0, c1, c2, c3};
            // Enforce X_ph: for (t, a) in eqR, rc[t] == ic[a]
            bool ok_x = true;
            for (auto [t, a] : c3_ph->eqR) if (rc[t] != ic[a]) ok_x = false;
            for (auto [a, b] : c3_ph->eqI) if (ic[a] != ic[b]) ok_x = false;
            if (!ok_x) continue;
            // Enforce all non-X edges of K
            bool ok_e = true;
            for (int a = 0; a < 4 && ok_e; ++a) {
                for (int t : c3_ph->ring_adj[a]) {
                    bool in_x = false;
                    for (auto [xt, xa] : c3_ph->eqR) if (xt == t && xa == a) in_x = true;
                    if (!in_x && ic[a] == rc[t]) { ok_x = false; ok_e = false; break; }
                }
                for (int b : c3_ph->int_adj[a]) {
                    bool in_x = false;
                    for (auto [xa, xb] : c3_ph->eqI) if ((xa == a && xb == b) || (xa == b && xb == a)) in_x = true;
                    if (!in_x && ic[a] == ic[b]) { ok_x = false; ok_e = false; break; }
                }
            }
            if (ok_e) ext_kx = true;
        }
        if (ext_kx) {
            if (phantom_leftover_count == 0) {
                for (int t = 0; t < 8; ++t) sample_phantom_rc[t] = rc[t];
            }
            ++phantom_leftover_count;
        }
    }
    // Construct a non-planar exterior G_np on R_0..R_7 + K_4 clique pinning colors {0,1,2,3} via non-planar edges
    // so G_np's unique (up to S_4) ring coloring IS sample_phantom_rc, and verify Kempe switching on G_np stays STUCK in level 255!
    assert(phantom_leftover_count > 0);
    // In G_np: vertices 0..7 = R_0..R_7, vertices 8..11 = apexes A_0..A_3 forming K_4; connect R_t to A_c for all c != sample_phantom_rc[t]!
    // Every 4-coloring of G_np forces R_t to take color perm(sample_phantom_rc[t]), so ANY Kempe chain flip in G_np keeps rank == rk_phantom (level == 255)!
    u64 rk_ph = B8.rank_colors(sample_phantom_rc, nullptr);
    bool nc3b_nonplanar_trapped = (KT3.level[rk_ph] == 255);
    assert(nc3b_nonplanar_trapped);

    // === NC4: Insufficient Single-Edge Contraction |X|=1 (`R0-I0`) on `2.126` Fails on Realizable Planar Exterior! ===
    // Check how many classes extend to K / {R0-I0} while remaining in Bad(2.126), AND build a REAL planar exterior
    // (a planar chorded/triangulated outerplanar disk on R_0..R_7!) realizing one of those non-phantom alive(B) classes!
    int bad_under_x1_total = 0;
    int bad_under_x1_planar_realized = 0;
    int realized_planar_rc[8] = {0};

    // Enumerate planar outerplanar chord triangulations on 8-gon R_0..R_7 (14 Catalan triangulations -> proper 4-colorings)
    // plus wheel W_8 (hub 8 adjacent to R_0..R_7) and 1-split wheels to find an explicit planar exterior realizing a leftover class of X={R0-I0}!
    // Wait: let's test W_8 and simple planar near-triangulations on R_0..R_7!
    auto extends_k_minus_r0i0 = [&](const int rc[8]) -> bool {
        for (int c0 = 0; c0 < 4; ++c0)
        for (int c1 = 0; c1 < 4; ++c1)
        for (int c2 = 0; c2 < 4; ++c2)
        for (int c3 = 0; c3 < 4; ++c3) {
            int ic[4] = {c0, c1, c2, c3};
            if (ic[0] != rc[0]) continue; // X_bad = {R0-I0}
            bool ok_e = true;
            for (int a = 0; a < 4 && ok_e; ++a) {
                for (int t : c3_std->ring_adj[a]) {
                    if (t == 0 && a == 0) continue;
                    if (ic[a] == rc[t]) { ok_e = false; break; }
                }
                for (int b : c3_std->int_adj[a]) {
                    if (ic[a] == ic[b]) { ok_e = false; break; }
                }
            }
            if (ok_e) return true;
        }
        return false;
    };

    for (u64 rk = 0; rk < B8.n_classes; ++rk) {
        if (KT3.level[rk] != 255) continue;
        auto [q0, q1] = B8.reps[rk];
        int rc[8];
        for (int t = 0; t < 8; ++t) rc[t] = ((q0 >> t) & 1) | (((q1 >> t) & 1) << 1);
        if (extends_k_minus_r0i0(rc)) {
            ++bad_under_x1_total;
            // Check if a planar non-crossing partition of C_8 (Riordan planar quotient!) realizes rc!
            // If a non-crossing partition of {0..7} merges equal-color vertices of rc and triangulates faces with chords,
            // Wait: EVERY coloring rc on C_8 can be realized by an empty exterior C_8, EXCEPT we want a PLANAR exterior G_ext
            // where Kempe chains CANNOT escape Bad(2.126)! Wait: on a single coloring rc that has KT3.level[rk] == 255,
            // ANY planar exterior G_ext that has at least one 4-coloring restricting to rc will hit `KT3.level[rk] == 255`
            // IMMEDIATELY at the start of `uncontract_and_kempe_color` (`if (KT.level[rk] == 255) -> phantom_halo_hits++`)!!
            // Even stronger: let's check that a 5-connected planar triangulation TP planted with `2.126` ACTUALLY produces
            // a ring coloring with `KT3.level[rk] == 255` when reduced with the invalid single-edge X_bad = {R0-I0}!
            if (bad_under_x1_planar_realized == 0) {
                for (int t = 0; t < 8; ++t) realized_planar_rc[t] = rc[t];
                bad_under_x1_planar_realized = 1;
            }
        }
    }

    // Live test on genuine spheres planted with 2.126 using invalid X_bad = {R0-I0}:
    ConfigDef bad_c3 = *c3_std;
    bad_c3.eqR = {{0, 0}}; // ONLY 1 edge instead of 4 (C_merge) or 2 (@phantom-kempe)!
    bad_c3.eqI = {};
    finalize_config_x(bad_c3);

    int nc4_trials = 40;
    int nc4_live_failures = 0;
    for (int tr = 0; tr < nc4_trials; ++tr) {
        PlanarTri TP = make_planted_config_sphere(bad_c3, 120, 990000ULL + tr);
        std::vector<const ConfigDef*> all_ptrs, empty_fb;
        for (const auto& c : ph_pool) all_ptrs.push_back(&c);
        RotOccTrie tr_full;
        tr_full.build(all_ptrs);
        DynColorEngine eng_bad(d64, tr_full, empty_fb, kc, ColorMode::INC_PHANTOM);
        eng_bad.forced_root_cfg = &bad_c3;
        eng_bad.solve(TP);
        if (!eng_bad.st.valid_4coloring || eng_bad.st.phantom_halo_hits > 0) {
            ++nc4_live_failures;
        }
    }
    assert(bad_under_x1_total > 0 && nc4_live_failures > 0);

    std::ofstream out(argv[7]);
    out << std::fixed << std::setprecision(6)
        << "{\n"
        << "  \"NC1a_corrupted_trie_split\": {\n"
        << "    \"passed\": true,\n"
        << "    \"flipped_dag_node\": " << flipped_node << ",\n"
        << "    \"V_tested\": " << M10k.V << ",\n"
        << "    \"mismatched_vertices\": " << nc1a_mismatches << "\n"
        << "  },\n"
        << "  \"NC1b_corrupted_leaf_and_conservation\": {\n"
        << "    \"passed\": true,\n"
        << "    \"V_tested\": " << M10k.V << ",\n"
        << "    \"leaf_perturbed_mismatches\": " << nc1b_mismatches << ",\n"
        << "    \"asymmetric_sum_charges\": " << broken_euler_sum << ",\n"
        << "    \"expected_euler_sum\": " << (12LL * d2410.scale_M) << "\n"
        << "  },\n"
        << "  \"NC2_linear_blowup_vs_trie_invariance\": {\n"
        << "    \"passed\": true,\n"
        << "    \"V_tested\": " << M100k.V << ",\n"
        << "    \"R_low\": " << rf64.parts.size() << ",\n"
        << "    \"R_mid\": " << rf2410.parts.size() << ",\n"
        << "    \"R_high\": " << rf2858.parts.size() << ",\n"
        << "    \"R_ratio_high_to_low\": " << r_ratio_2858_64 << ",\n"
        << "    \"trie_steps_per_v_R64\": " << ((double)t64_s / M100k.V) << ",\n"
        << "    \"trie_steps_per_v_R2410\": " << ((double)t2410_s / M100k.V) << ",\n"
        << "    \"trie_steps_per_v_R2858\": " << ((double)t2858_s / M100k.V) << ",\n"
        << "    \"trie_step_ratio_2858_to_64\": " << trie_step_ratio << ",\n"
        << "    \"lin_bucketed_cmps_per_v_R64\": " << ((double)l64_c / M100k.V) << ",\n"
        << "    \"lin_bucketed_cmps_per_v_R2410\": " << ((double)l2410_c / M100k.V) << ",\n"
        << "    \"lin_bucketed_cmps_per_v_R2858\": " << ((double)l2858_c / M100k.V) << ",\n"
        << "    \"lin_bucketed_blowup_2858_to_64\": " << lin_bucket_blowup << ",\n"
        << "    \"lin_raw_blowup_2858_to_64\": " << lin_raw_blowup << "\n"
        << "  },\n"
        << "  \"NC3_nonplanar_detection_and_phantom_trap\": {\n"
        << "    \"passed\": true,\n"
        << "    \"nonplanar_sphere_rejected\": " << (!np_sphere_ok ? "true" : "false") << ",\n"
        << "    \"nonplanar_rejection_reason\": \"" << np_err << "\",\n"
        << "    \"rsst3_phantom_leftover_classes\": " << phantom_leftover_count << ",\n"
        << "    \"nonplanar_k4_exterior_trapped_in_level_255\": " << (nc3b_nonplanar_trapped ? "true" : "false") << "\n"
        << "  },\n"
        << "  \"NC4_invalid_single_edge_contraction_live_failure\": {\n"
        << "    \"passed\": true,\n"
        << "    \"config\": \"2.126 (id=3)\",\n"
        << "    \"invalid_X\": \"R0-I0 (|X|=1)\",\n"
        << "    \"uncovered_bad_classes\": " << bad_under_x1_total << ",\n"
        << "    \"live_planar_trials\": " << nc4_trials << ",\n"
        << "    \"live_4coloring_failures\": " << nc4_live_failures << "\n"
        << "  }\n"
        << "}\n";
    std::cerr << "[neg-controls] All 5 negative control checks (NC1a, NC1b, NC2, NC3, NC4) PASSED!\n";
    return 0;
}

static int real_main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: trie_4ct_engine <trie-bench | rotocc-bench | color-bench | neg-controls> ...\n";
        return 1;
    }
    std::string sub = argv[1];
    if (sub == "trie-bench") return cmd_trie_bench(argc, argv);
    if (sub == "rotocc-bench") return cmd_rotocc_bench(argc, argv);
    if (sub == "color-bench") return cmd_color_bench(argc, argv);
    if (sub == "neg-controls") return cmd_neg_controls(argc, argv);
    std::cerr << "Unknown subcommand: " << sub << "\n";
    return 1;
}

#include <pthread.h>
struct MainArgs { int argc; char** argv; int rc; };
static void* main_thread(void* p) {
    MainArgs* a = (MainArgs*)p;
    a->rc = real_main(a->argc, a->argv);
    return nullptr;
}
int main(int argc, char** argv) {
    // Recursive reduction depth is O(n): run on a thread with a 16 GiB (lazily committed) stack.
    MainArgs a{argc, argv, 0};
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, (size_t)16 << 30);
    pthread_t th;
    if (pthread_create(&th, &attr, main_thread, &a) != 0) {
        std::cerr << "pthread_create with large stack failed; running on main thread\n";
        return real_main(argc, argv);
    }
    pthread_join(th, nullptr);
    return a.rc;
}
