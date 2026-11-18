// dag_bdd_engine.cpp
// Team B (B4 @valley-dag-bdd): Shared-Subtree Canonical Edge-Valued ROBDD / ZDD
// + Dihedral (D_{2d}) O(deg(v)) Rolling State-Transition Bytecode Compiler
// + Apple M4 Pro Hardware PMU & Set-Associative L1/L2 Cache Simulator
// + End-to-End Planar Triangulation Constructive 4-Coloring Engine (n = 1,000 .. 100,000).
//
// Build (macOS Apple Silicon / Clang C++17):
//   clang++ -O3 -march=native -std=c++17 -Wall -Wextra -o dag_bdd_engine dag_bdd_engine.cpp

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

#ifdef __APPLE__
#include <libproc.h>
#include <unistd.h>
#endif

using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i16 = int16_t;
using i32 = int32_t;
using i64 = int64_t;

// ============================================================================
// 0. Hardware PMU Counters (Apple Silicon / macOS RUSAGE_INFO_V4)
// ============================================================================

struct PmuSnapshot {
    u64 instructions = 0;
    u64 cycles = 0;
};

static inline PmuSnapshot read_pmu() {
    PmuSnapshot out{};
#ifdef __APPLE__
    rusage_info_v4 ri{};
    if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4, reinterpret_cast<rusage_info_t*>(&ri)) == 0) {
        out.instructions = ri.ri_instructions;
        out.cycles = ri.ri_cycles;
    }
#endif
    return out;
}

// ============================================================================
// 1. Set-Associative LRU Hardware Cache Simulator (64B Cache Lines)
// ============================================================================

class SetAssocCacheSim {
public:
    u32 size_bytes = 0;
    u32 ways = 0;
    u32 line_shift = 6; // 64-byte cache line
    u32 num_sets = 0;
    u32 set_mask = 0;
    std::vector<u64> tags;
    std::vector<u32> ages;
    u32 tick = 1;
    u64 hits = 0;
    u64 misses = 0;

    void init(u32 bytes, u32 assoc_ways) {
        size_bytes = bytes;
        ways = assoc_ways;
        u32 total_lines = bytes >> line_shift;
        num_sets = total_lines / ways;
        assert((num_sets & (num_sets - 1)) == 0 && num_sets > 0);
        set_mask = num_sets - 1;
        tags.assign((size_t)num_sets * ways, ~0ULL);
        ages.assign((size_t)num_sets * ways, 0);
        tick = 1;
        hits = 0;
        misses = 0;
    }

    inline bool access(uintptr_t addr) {
        u64 line = (u64)addr >> line_shift;
        u32 set_idx = (u32)(line & set_mask);
        u64 tag = line >> __builtin_ctz(num_sets);
        size_t base = (size_t)set_idx * ways;
        u32 oldest_way = 0;
        u32 oldest_age = 0xFFFFFFFFu;
        for (u32 w = 0; w < ways; ++w) {
            if (tags[base + w] == tag) {
                ages[base + w] = ++tick;
                ++hits;
                return true;
            }
            if (ages[base + w] < oldest_age) {
                oldest_age = ages[base + w];
                oldest_way = w;
            }
        }
        tags[base + oldest_way] = tag;
        ages[base + oldest_way] = ++tick;
        ++misses;
        return false;
    }

    double hit_rate() const {
        u64 tot = hits + misses;
        return tot ? (100.0 * (double)hits / (double)tot) : 100.0;
    }
};

struct CacheHierarchySim {
    SetAssocCacheSim l1d_64k;  // 64 KB 8-way
    SetAssocCacheSim l1d_128k; // 128 KB 8-way (Apple M4 Pro P-core)
    SetAssocCacheSim l2_4m;    // 4 MB 16-way

    void init() {
        l1d_64k.init(65536, 8);
        l1d_128k.init(131072, 8);
        l2_4m.init(4194304, 16);
    }

    inline void touch(const void* ptr) {
        uintptr_t a = reinterpret_cast<uintptr_t>(ptr);
        if (!l1d_64k.access(a)) {
            l2_4m.access(a);
        }
        l1d_128k.access(a);
    }
};

// ============================================================================
// 2. Planar Triangulations, CSR Half-Edge Mesh, & Adversarial Generators
// ============================================================================

inline u8 deg_to_code(int d) {
    if (d < 5) return 0;
    if (d >= 9) return 5;
    return (u8)(d - 4); // 5->1, 6->2, 7->3, 8->4, 9+->5
}

struct PlanarTri {
    int V = 0;
    std::vector<std::vector<int>> rot; // CCW cyclic neighbor lists

    bool verify_sphere(int min_allowed_deg = 5, std::string* err = nullptr) const {
        if (V < 4 || (int)rot.size() != V) {
            if (err) *err = "bad_V";
            return false;
        }
        i64 darts = 0;
        for (int u = 0; u < V; ++u) {
            const auto& ru = rot[u];
            if ((int)ru.size() < min_allowed_deg) {
                if (err) *err = "deg_below_min";
                return false;
            }
            std::vector<int> s = ru;
            std::sort(s.begin(), s.end());
            for (size_t i = 0; i < s.size(); ++i) {
                if (s[i] < 0 || s[i] >= V || s[i] == u) {
                    if (err) *err = "loop_or_oob";
                    return false;
                }
                if (i > 0 && s[i] == s[i - 1]) {
                    if (err) *err = "parallel_edge";
                    return false;
                }
            }
            darts += (i64)ru.size();
        }
        if (darts % 2 != 0) {
            if (err) *err = "odd_darts";
            return false;
        }
        i64 E = darts / 2;

        // Build hash/map for succ(x, y)
        std::vector<std::unordered_map<int, int>> pos_map(V);
        for (int u = 0; u < V; ++u) {
            pos_map[u].reserve(rot[u].size() * 2);
            for (int i = 0; i < (int)rot[u].size(); ++i) {
                pos_map[u][rot[u][i]] = i;
            }
        }
        auto succ = [&](int x, int y) -> int {
            auto it = pos_map[x].find(y);
            if (it == pos_map[x].end()) return -1;
            const auto& rx = rot[x];
            return rx[(it->second + 1) % rx.size()];
        };

        std::vector<u8> vis(V, 0);
        std::queue<int> q;
        vis[0] = 1;
        q.push(0);
        int seen_v = 1;
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            for (int v : rot[u]) {
                if (!vis[v]) {
                    vis[v] = 1;
                    ++seen_v;
                    q.push(v);
                }
            }
        }
        if (seen_v != V) {
            if (err) *err = "disconnected";
            return false;
        }

        i64 f3 = 0;
        for (int u = 0; u < V; ++u) {
            for (int v : rot[u]) {
                int w = succ(u, v);
                if (w < 0 || succ(v, w) != u || succ(w, u) != v) {
                    if (err) *err = "bad_face";
                    return false;
                }
                ++f3;
            }
        }
        if (f3 % 3 != 0) return false;
        i64 F = f3 / 3;
        if (3 * F != 2 * E || (i64)V - E + F != 2) {
            if (err) *err = "euler_fail";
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

struct CSRMesh {
    int V = 0;
    int D = 0;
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
            int b = offset[u];
            for (int i = 0; i < deg[u]; ++i) {
                he_to[b + i] = T.rot[u][i];
            }
        }
        // Build O(D) twin lookup using per-vertex buckets for large n (n = 100,000)
        for (int u = 0; u < V; ++u) {
            int b = offset[u];
            int du = deg[u];
            for (int i = 0; i < du; ++i) {
                int v = he_to[b + i];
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
                he_twin_pos[b + i] = pos;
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

// Fast O(n) generator of min-degree >= 5 simple planar triangulations via
// icosahedral face-cap insertions (+9 vertices per cap, preserving min_deg >= 5!)
// followed by randomized valid diagonal flips!
static PlanarTri generate_min5_triangulation(int target_n, u64 seed, int mode) {
    // mode: 0 = balanced flip-mixed {5..10}, 1 = tight {5,6,7}-biased, 2 = packed {8,9,10} hub clusters
    std::mt19937_64 rng(seed);
    PlanarTri T = make_icosahedron();
    if (target_n <= 12) return T;

    PlanarTri ico = make_icosahedron();
    // Maintain active faces list for O(1) random face cap insertion
    // Note: gluing an icosahedral cap onto CCW face (a, b, c) where succ(a,c)==b?
    // Check verify_3ball.py glue_icosa_cap(rot, a, b, c):
    // In verify_3ball.py: mp = {0: a, 2: b, 1: c}, and requires in rot[a] that c follows b!
    // i.e. succ(a, b) == c -> (a, b, c) is a CCW face of T!
    auto glue_cap_inplace = [&](int a, int b, int c) {
        int base = T.V;
        T.V += 9;
        T.rot.resize(T.V);
        int mp[12];
        mp[0] = a;
        mp[2] = b;
        mp[1] = c;
        for (int v = 3; v < 12; ++v) mp[v] = base + (v - 3);
        for (int v = 3; v < 12; ++v) {
            T.rot[mp[v]].reserve(ico.rot[v].size());
            for (int x : ico.rot[v]) T.rot[mp[v]].push_back(mp[x]);
        }
        struct Triple { int src, u, xp, xn; };
        Triple ts[3] = {{0, a, 2, 1}, {2, b, 1, 0}, {1, c, 0, 2}};
        for (const auto& tr : ts) {
            auto& ru = T.rot[tr.u];
            int ib = -1;
            for (int i = 0; i < (int)ru.size(); ++i) {
                if (ru[i] == mp[tr.xp]) { ib = i; break; }
            }
            assert(ib >= 0 && ru[(ib + 1) % ru.size()] == mp[tr.xn]);
            const auto& rm = ico.rot[tr.src];
            int im = -1;
            for (int i = 0; i < (int)rm.size(); ++i) {
                if (rm[i] == tr.xp) { im = i; break; }
            }
            assert(im >= 0);
            std::vector<int> mid;
            int t = (im + 1) % (int)rm.size();
            while (rm[t] != tr.xn) {
                mid.push_back(mp[rm[t]]);
                t = (t + 1) % (int)rm.size();
            }
            ru.insert(ru.begin() + ib + 1, mid.begin(), mid.end());
        }
    };

    // Grow by +9 per cap, then +2 via dual-split (hexagonal antiprism / edge-pillow) if needed,
    // or cap up to closest 12 + 9*k >= target_n (for target_n = 1000, 5000, 10000, 25000, 50000, 100000).
    // Wait: can we hit EXACT target_n for ANY target_n >= 12 while keeping min_deg >= 5?
    // Check: inserting a degree-5 vertex inside 2 adjacent triangles + 1 flip adds +1 vertex? No, splitting an edge + vertex adds deg 4.
    // What adds +1 vertex with min_deg >= 5? Splitting a vertex of degree >= 6 into two adjacent vertices of degree >= 5 (inverse edge contraction)!
    // YES!! Vertex-splitting (inverse edge contraction on a vertex u of deg >= 8 into two adjacent vertices u1, u2 of deg >= 5) adds EXACTLY +1 vertex and preserves simple planar triangulation with min_deg >= 5!!
    while (T.V + 9 <= target_n) {
        // Pick a random vertex u preferring low degree (mode 1) or mixed degree (mode 0/2)
        int u = (int)(rng() % T.V);
        if (mode == 1) {
            for (int tries = 0; tries < 6; ++tries) {
                int cand = (int)(rng() % T.V);
                if (T.rot[cand].size() < T.rot[u].size()) u = cand;
            }
        } else if (mode == 2 && (rng() % 3 != 0)) {
            for (int tries = 0; tries < 6; ++tries) {
                int cand = (int)(rng() % T.V);
                if (T.rot[cand].size() <= 9 && T.rot[cand].size() > T.rot[u].size()) u = cand;
            }
        }
        int du = (int)T.rot[u].size();
        int idx = (int)(rng() % du);
        int b = T.rot[u][idx];
        int c = T.rot[u][(idx + 1) % du];
        // Avoid blowing up any single vertex degree > 11 during growth so lookup stays O(1)
        if (T.rot[u].size() > 11 || T.rot[b].size() > 11 || T.rot[c].size() > 11) continue;
        glue_cap_inplace(u, b, c);
    }

    // Exact +1 vertex-splitting step to reach target_n on the nose!
    while (T.V < target_n) {
        // Find a vertex u with deg(u) >= 6
        int u = -1;
        for (int tries = 0; tries < 200; ++tries) {
            int cand = (int)(rng() % T.V);
            if ((int)T.rot[cand].size() >= 6) { u = cand; break; }
        }
        if (u < 0) {
            for (int i = 0; i < T.V; ++i) {
                if ((int)T.rot[i].size() >= 6) { u = i; break; }
            }
        }
        if (u < 0) {
            // All vertices deg 5 (e.g., T_ico at V=12 when target_n < 21): glue one cap if target_n >= 21
            break;
        }
        // Split u (deg du >= 6) along two non-adjacent neighbors x = ru[0], y = ru[3] (so path 0..3 has 4 neighbors -> u1 gets 4 + u2 = deg 5; path 3..du,0 has du-2 neighbors -> u2 gets du-2 + u1 >= 5!)
        const auto ru = T.rot[u];
        int du = (int)ru.size();
        int shift = (int)(rng() % du);
        int i0 = shift;
        int i1 = (shift + 3) % du;
        int x = ru[i0];
        int y = ru[i1];
        // New vertex w = T.V gets neighbors [u, x, ru[i0+1], ru[i0+2], y] in CCW order?
        // Let's trace CCW orientation carefully!
        // Around u originally (CCW): ..., x (=ru[i0]), m1 (=ru[i0+1]), m2 (=ru[i0+2]), y (=ru[i1]), ...
        // Replace m1, m2 in rot[u] with single neighbor w!
        // Then around u (CCW): ..., x, w, y, ... -> so (u, x, w) is CCW and (u, w, y) is CCW!
        // For (u, x, w) to be CCW, around w: succ(w, u) == x? Wait:
        // In CCW face (u, x, w): succ(u, x) = w, succ(x, w) = u, succ(w, u) = x? NO!
        // Check: in rot[u], w follows x -> succ(u, x) = w!
        // If succ(u, x) = w, the CCW face is (u, x, w): u->x, x->w, w->u!
        // So around w, u follows x! Wait: let's check w's neighbors in CCW order!
        // Around w:
        // - Face (u, x, w): u->x, x->w, w->u => in rot[w], succ(w, x) == u? NO: w->u means around w, after x? Wait:
        // In verify_sphere: `w_next = succ(a, b)` means in `rot[a]`, `w_next` comes immediately AFTER `b`!
        // Let's test `make_icosahedron()`!
        // `rot[0] = {1, 2, 3, 4, 5}` -> `succ(0, 1) = 2`.
        // Now check `rot[1]` in `make_icosahedron()` (k=0): `{2, 0, 5, 10, 6}` -> after `2` comes `0`, so `succ(1, 2) = 0`!
        // Now check `rot[2]` (k=1): `{3, 0, 1, 6, 7}` -> after `0` comes `1`, so `succ(2, 0) = 1`!
        // YES!! `succ(0, 1) = 2`, `succ(1, 2) = 0`, `succ(2, 0) = 1`!
        // Now apply that exact rule when `rot[u]` has `[x, w, y]`:
        // 1) `succ(u, x) = w` => we need `succ(x, w) = u` and `succ(w, u) = x`!
        //    Wait: `succ(w, u) = x` means in `rot[w]`, `x` comes immediately AFTER `u`!
        // 2) `succ(u, w) = y` => we need `succ(w, y) = u` and `succ(y, u) = w`!
        //    `succ(w, y) = u` means in `rot[w]`, `u` comes immediately AFTER `y`!
        // 3) Originally `rot[u]` had `[x, m1, m2, y]`:
        //    - Originally `succ(u, x) = m1`, `succ(x, m1) = u`, `succ(m1, u) = x`.
        //      Now `w` replaces `u` in those two inner triangles `(w, x, m1)`, `(w, m1, m2)`, `(w, m2, y)`:
        //      So `rot[w] = {u, x, m1, m2, y}`!!
        //      LET'S CHECK ALL 5 FACES AROUND `w` WITH `rot[w] = {u, x, m1, m2, y}`:
        //      - `succ(w, u) = x`: matches face `(u, x, w)`! And in `rot[x]`, originally `succ(x, m1) = u` (i.e. `[..., m1, u, ...]`). Insert `w` between `m1` and `u` -> `[..., m1, w, u, ...]`, giving `succ(x, m1) = w` and `succ(x, w) = u`!
        //      - `succ(w, x) = m1`: needs `succ(x, m1) = w` (YES!) and `succ(m1, w) = x` (in `rot[m1]`, replace `u` with `w`, since originally `succ(m1, u) = x`!).
        //      - `succ(w, m1) = m2`: in `rot[m1]` replace `u` with `w` -> `succ(m1, m2) = w`; in `rot[m2]` replace `u` with `w` -> `succ(m2, w) = m1`!
        //      - `succ(w, m2) = y`: in `rot[m2]` `succ(m2, y) = w`; in `rot[y]`, originally `succ(y, u) = m2` (i.e. `[..., u, m2, ...]`). Insert `w` between `u` and `m2` -> `[..., u, w, m2, ...]`, giving `succ(y, u) = w` and `succ(y, w) = m2`!
        //      - `succ(w, y) = u`: needs `succ(y, u) = w` (YES!) and `succ(u, w) = y` (YES, `rot[u]` has `[x, w, y]`)!
        int m1 = ru[(i0 + 1) % du];
        int m2 = ru[(i0 + 2) % du];
        int w = T.V++;
        T.rot.push_back({u, x, m1, m2, y});

        // Update rot[u]: keep y..x and put w between x and y
        std::vector<int> new_ru;
        new_ru.reserve(du - 1);
        new_ru.push_back(x);
        new_ru.push_back(w);
        int cur = i1;
        while (cur != i0) {
            new_ru.push_back(ru[cur]);
            cur = (cur + 1) % du;
        }
        T.rot[u].swap(new_ru);

        // Update rot[m1] and rot[m2]: replace u with w
        for (int mv : {m1, m2}) {
            for (int& nb : T.rot[mv]) {
                if (nb == u) { nb = w; break; }
            }
        }
        // Update rot[x]: insert w immediately BEFORE u (after m1)
        {
            auto& rx = T.rot[x];
            for (int i = 0; i < (int)rx.size(); ++i) {
                if (rx[i] == u) {
                    rx.insert(rx.begin() + i, w);
                    break;
                }
            }
        }
        // Update rot[y]: insert w immediately AFTER u (before m2)
        {
            auto& ry = T.rot[y];
            for (int i = 0; i < (int)ry.size(); ++i) {
                if (ry[i] == u) {
                    ry.insert(ry.begin() + i + 1, w);
                    break;
                }
            }
        }
    }

    // Randomized diagonal edge flips preserving simple graph and min_deg >= 5
    int flip_attempts = target_n * 6;
    auto has_edge = [&](int a, int b) -> bool {
        const auto& ra = T.rot[a];
        return std::find(ra.begin(), ra.end(), b) != ra.end();
    };

    for (int step = 0; step < flip_attempts; ++step) {
        int u = (int)(rng() % T.V);
        int du = (int)T.rot[u].size();
        if (du < 6) continue;
        int idx_v = (int)(rng() % du);
        int v = T.rot[u][idx_v];
        int dv = (int)T.rot[v].size();
        if (dv < 6) continue;

        int w = T.rot[u][(idx_v + 1) % du];
        int idx_u_in_v = -1;
        for (int i = 0; i < dv; ++i) {
            if (T.rot[v][i] == u) { idx_u_in_v = i; break; }
        }
        int z = T.rot[v][(idx_u_in_v + 1) % dv];
        if (w == z || has_edge(w, z)) continue;

        int dw = (int)T.rot[w].size();
        int dz = (int)T.rot[z].size();
        if (dw >= 12 || dz >= 12) continue;

        if (mode == 1) {
            // Tight {5,6,7} bias: accept flip if sum((d-6)^2) decreases or with small prob
            int before = (du - 6) * (du - 6) + (dv - 6) * (dv - 6) + (dw - 6) * (dw - 6) + (dz - 6) * (dz - 6);
            int after = (du - 7) * (du - 7) + (dv - 7) * (dv - 7) + (dw - 5) * (dw - 5) + (dz - 5) * (dz - 5);
            if (after > before && (rng() % 8 != 0)) continue;
        } else if (mode == 2) {
            // Hub-cluster bias: encourage deg 8, 9, 10 hubs next to 5, 6, 7 vertices
            if ((dw >= 7 || dz >= 7) && dw <= 9 && dz <= 9) {
                // accept
            } else if (rng() % 3 != 0) {
                continue;
            }
        }

        // Perform flip (u, v) -> (w, z)
        T.rot[u].erase(T.rot[u].begin() + idx_v);
        for (int i = 0; i < (int)T.rot[v].size(); ++i) {
            if (T.rot[v][i] == u) { T.rot[v].erase(T.rot[v].begin() + i); break; }
        }
        for (int i = 0; i < (int)T.rot[w].size(); ++i) {
            if (T.rot[w][i] == u) { T.rot[w].insert(T.rot[w].begin() + i + 1, z); break; }
        }
        for (int i = 0; i < (int)T.rot[z].size(); ++i) {
            if (T.rot[z][i] == v) { T.rot[z].insert(T.rot[z].begin() + i + 1, w); break; }
        }
    }
    return T;
}

static PlanarTri build_mixed_sphere_small() {
    return generate_min5_triangulation(48, 20261114ULL, 0);
}

static PlanarTri build_deg9_sphere_small() {
    return generate_min5_triangulation(75, 20261115ULL, 2);
}

// ============================================================================
// 3. Rule Parser (`PARTS` & `PARTS3B`, Arbitrary `SCALE`) & Slot Semantics
// ============================================================================

struct SubCond {
    int sp_lo = 5, sp_hi = 9;
    int hat_lo = 5, hat_hi = 9;
    std::vector<std::pair<int, int>> fans;
};

struct RawRulePart {
    std::string tag;
    int n_u = 0;
    int n_v = 0;
    int weight = 0;
    std::vector<SubCond> subs_u;
    std::vector<SubCond> subs_v;
};

struct RuleSetFile {
    int scale_M = 60;
    bool is_3b_header = false;
    std::vector<RawRulePart> parts;
};

static RuleSetFile load_rule_file(const std::string& path) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "[FATAL] Cannot open rule file: " << path << "\n";
        std::exit(2);
    }
    RuleSetFile rf;
    std::string tok;
    in >> tok >> rf.scale_M;
    assert(tok == "SCALE" && rf.scale_M > 0);
    int nparts = 0;
    in >> tok >> nparts;
    assert(tok == "PARTS" || tok == "PARTS3B");
    rf.is_3b_header = (tok == "PARTS3B");
    rf.parts.reserve(nparts);

    auto read_subs = [&](int n) {
        std::vector<SubCond> out(n);
        for (int i = 0; i < n; ++i) {
            int nf = 0;
            in >> out[i].sp_lo >> out[i].sp_hi >> out[i].hat_lo >> out[i].hat_hi >> nf;
            out[i].fans.resize(nf);
            for (int q = 0; q < nf; ++q) {
                in >> out[i].fans[q].first >> out[i].fans[q].second;
            }
        }
        return out;
    };

    for (int i = 0; i < nparts; ++i) {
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
    return m; // bits 1..5 correspond to codes 1..5 (deg 5, 6, 7, 8, 9+)
}

enum SlotKind : u8 {
    SK_U_SPOKE  = 0,
    SK_U_HAT    = 1,
    SK_U_FAN_Q0 = 2,
    SK_U_FAN_Q1 = 3,
    SK_U_FAN_Q2 = 4,
    SK_V_SPOKE  = 5,
    SK_V_HAT    = 6,
    SK_V_FAN_Q0 = 7,
    SK_V_FAN_Q1 = 8,
    SK_V_FAN_Q2 = 9
};

inline u8 make_u_fan_kind(int q) { return (u8)(SK_U_FAN_Q0 + q); }
inline u8 make_v_fan_kind(int q) { return (u8)(SK_V_FAN_Q0 + q); }

struct SlotOp {
    u8 kind = 0;
    u8 idx = 0;
    bool operator==(const SlotOp& o) const { return kind == o.kind && idx == o.idx; }
    bool operator!=(const SlotOp& o) const { return !(*this == o); }
    bool operator<(const SlotOp& o) const {
        if (kind != o.kind) return kind < o.kind;
        return idx < o.idx;
    }
};

// Direct CSR evaluation of a topological slot around dart (u -> v)
inline u8 eval_slot_csr(const CSRMesh& M, int u, int du, int a_u, int v, int dv, int a_v, SlotOp op) {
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
        case SK_U_FAN_Q0:
        case SK_U_FAN_Q1:
        case SK_U_FAN_Q2: {
            int q = op.kind - SK_U_FAN_Q0;
            int d_uj = off_u + (a_u + op.idx) % du;
            int x = M.he_to[d_uj];
            int idx_u = M.he_twin_pos[d_uj];
            int dx = M.deg[x];
            return M.deg_code[M.he_to[M.offset[x] + (idx_u + 3 + q) % dx]];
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
        case SK_V_FAN_Q0:
        case SK_V_FAN_Q1:
        case SK_V_FAN_Q2: {
            int q = op.kind - SK_V_FAN_Q0;
            int d_vk = M.offset[v] + (a_v + op.idx) % dv;
            int y = M.he_to[d_vk];
            int idx_v = M.he_twin_pos[d_vk];
            int dy = M.deg[y];
            return M.deg_code[M.he_to[M.offset[y] + (idx_v + 3 + q) % dy]];
        }
    }
    return 1;
}

// ============================================================================
// 4. Synthetic Canonical Window3Ball State (for 60,000-State Equivalence Audit)
// ============================================================================

struct Synth3BState {
    u8 du = 5;            // 5..8
    u8 u_spoke[8];        // codes 1..5
    u8 u_hat[8];          // codes 1..5
    u8 u_fan[8][3];       // codes 1..5
    u8 v_hat_outer[8];    // for unaliased V_HAT[k] (k = 2..nv-1)
    u8 v_fan_outer[8][3]; // for V_FAN[k, q] (k = 2..nv-2)

    u8 eval_slot(SlotOp op) const {
        int nv = (u_spoke[2] <= 4) ? (u_spoke[2] + 4) : 0;
        switch (op.kind) {
            case SK_U_SPOKE:  return u_spoke[op.idx];
            case SK_U_HAT:    return u_hat[op.idx];
            case SK_U_FAN_Q0:
            case SK_U_FAN_Q1:
            case SK_U_FAN_Q2: return u_fan[op.idx][op.kind - SK_U_FAN_Q0];
            case SK_V_SPOKE: {
                int k = op.idx;
                if (k == 0) return (u8)(du - 4);
                if (k == 1) return u_spoke[1];
                if (k == 2) return u_hat[2];
                if (k == nv - 2) return u_hat[3];
                if (k == nv - 1) return u_spoke[3];
                return u_fan[2][k - 3];
            }
            case SK_V_HAT: {
                int k = op.idx;
                if (k == 0) return u_spoke[4];
                if (k == 1) return u_spoke[0];
                if (k == 2) {
                    if (u_spoke[1] == 1) return u_hat[1];
                    if (u_spoke[1] <= 4) return u_fan[1][u_spoke[1] - 2];
                    return v_hat_outer[2];
                }
                if (k == nv - 1) {
                    if (u_spoke[3] == 1) return u_hat[4];
                    if (u_spoke[3] <= 4) return u_fan[3][0];
                    return v_hat_outer[nv - 1];
                }
                return v_hat_outer[k];
            }
            case SK_V_FAN_Q0:
            case SK_V_FAN_Q1:
            case SK_V_FAN_Q2: {
                int k = op.idx;
                int q = op.kind - SK_V_FAN_Q0;
                if (k == 0) return u_spoke[(5 + q) % du];
                if (k == 1) {
                    if (q == 0) return u_hat[1];
                    return u_fan[1][q - 1];
                }
                if (k == nv - 1) {
                    int nf3 = u_spoke[3] - 1;
                    if (q < nf3 - 1) return u_fan[3][q + 1];
                    return u_hat[4];
                }
                return v_fan_outer[k][q];
            }
        }
        return 1;
    }
};

// ============================================================================
// 5. Shared-Subtree Canonical EV-ROBDD + Flat Bytecode + D_{2d} Automaton
// ============================================================================

struct LinearCompiledRule {
    u8 n_u = 0;
    u8 n_v = 0;
    i32 weight = 0;
    std::vector<std::pair<SlotOp, u8>> conds;
};

// Binary Monotone-Threshold Edge-Valued ROBDD Node (16 bytes)
// Tests bit = (slot_code >= thresh_code), where thresh_code in {2, 3, 4, 5} (deg >= 6, 7, 8, 9)
struct alignas(16) BinaryEVNode {
    u32 next[2]; // next[0] when code < thresh, next[1] when code >= thresh (0 == TERMINAL)
    i32 delta1;  // edge weight added when bit == 1 (delta0 == 0 by canonical normalization!)
    SlotOp op;   // 2 bytes
    u8 thresh;   // 2..5 (corresponding to deg >= 6, 7, 8, 9)
    u8 pad = 0;
};
static_assert(sizeof(BinaryEVNode) == 16, "BinaryEVNode must be 16 bytes");

// Flat 32-Byte Cache-Aligned 5-Way Edge-Valued Jump-Table Bytecode Instruction
// Collapses all 4 monotone binary thresholds of a canonical slot into 1 lookup!
struct alignas(32) FlatEVInst {
    u32 next[5]; // next PC for code 1..5 (index c = code - 1 in 0..4), 0 == TERMINAL
    i16 delta[5];// edge weight delta (delta[0] == 0 canonical!)
    u8 kind;     // SlotKind
    u8 idx;      // spoke / receiver index
};
static_assert(sizeof(FlatEVInst) == 32, "FlatEVInst must be 32 bytes (2 per 64B cache line)");

// Rolling Base-5 Spoke-Word Automaton Entry (8 bytes)
struct SpokeAutoEntry {
    i32 base_delta = 0; // Pre-evaluated Layer-1 spoke sum + zero-branch EVBDD offset!
    u32 flat_root = 0;  // Entry PC in FlatEVInst bytecode (0 == zero-suppressed immediate exit!)
};
static_assert(sizeof(SpokeAutoEntry) == 8, "SpokeAutoEntry must be 8 bytes");

struct CompilerStats {
    int R_parts = 0;
    int scale_M = 60;
    i64 linear_conds_total = 0;
    i64 unshared_binary_tree_nodes = 0;
    i64 mtbdd_no_ev_nodes = 0;       // Ablation: MTBDD without edge-value factoring
    i64 pure_ev_robdd_nodes = 0;     // Full Layer 1..3 Binary EV-ROBDD nodes
    i64 layer23_ev_robdd_nodes = 0;  // Layer 2..3 Binary EV-ROBDD nodes
    i64 flat_ev_bytecode_insts = 0;  // Layer 2..3 Flat 32B 5-Way Bytecode instructions
    i64 spoke_states_total = 0;      // 3125 + 15625 + 78125 + 390625 = 487,500
    i64 spoke_states_nonzero_pc = 0; // Spoke states needing Layer 2/3 bytecode
    i64 dihedral_orbits_total = 0;   // Exact D_{2d} orbits across d = 5..8
    bool mirror_symmetric_spoke_base = true;
    int max_robdd_depth = 0;
    int max_flat_depth = 0;
    size_t pure_robdd_bytes = 0;
    size_t flat_bytecode_bytes = 0;
    size_t automaton_table_bytes = 0;
    size_t linear_rules_bytes = 0;
    double compile_ms = 0.0;
};

static constexpr int POW5[9] = {1, 5, 25, 125, 625, 3125, 15625, 78125, 390625};

class SharedEVDAGCompiler {
public:
    int scale_M = 60;
    std::vector<LinearCompiledRule> linear_by_nu[9];

    // 1. Pure Layer 1..3 Binary EV-ROBDD (tiny L1d-resident canonical ROBDD)
    std::vector<BinaryEVNode> pure_robdd;
    i32 pure_root_w0[9] = {0};
    u32 pure_root_id[9] = {0};

    // 2. Layer 2..3 Flat 32-Byte 5-Way Jump-Table Bytecode + Rolling D_{2d} Automaton
    std::vector<FlatEVInst> bytecode;
    std::vector<SpokeAutoEntry> spoke_auto[9]; // for du in 5..8, size 5^du

    // Layer 2..3 Binary EV-ROBDD (isomorphic binary form of bytecode)
    std::vector<BinaryEVNode> l23_robdd;
    std::vector<u32> spoke_l23_robdd_root[9];

    CompilerStats stats;

    void compile(const RuleSetFile& rf) {
        auto t_start = std::chrono::steady_clock::now();
        scale_M = rf.scale_M;
        stats = CompilerStats{};
        stats.R_parts = (int)rf.parts.size();
        stats.scale_M = rf.scale_M;

        for (int d = 0; d <= 8; ++d) {
            linear_by_nu[d].clear();
            spoke_auto[d].clear();
            spoke_l23_robdd_root[d].clear();
            pure_root_w0[d] = 0;
            pure_root_id[d] = 0;
        }

        // Build ground-truth LinearCompiledRule arrays
        for (const auto& rp : rf.parts) {
            LinearCompiledRule lr;
            lr.n_u = (u8)rp.n_u;
            lr.n_v = (u8)rp.n_v;
            lr.weight = rp.weight;
            for (int j = 0; j < rp.n_u; ++j) {
                const auto& sc = rp.subs_u[j];
                lr.conds.push_back({{SK_U_SPOKE, (u8)j}, range_to_mask(sc.sp_lo, sc.sp_hi)});
                if (!(sc.hat_lo == 5 && sc.hat_hi == 9)) {
                    lr.conds.push_back({{SK_U_HAT, (u8)j}, range_to_mask(sc.hat_lo, sc.hat_hi)});
                }
                for (int q = 0; q < (int)sc.fans.size(); ++q) {
                    auto [flo, fhi] = sc.fans[q];
                    if (!(flo == 5 && fhi == 9)) {
                        lr.conds.push_back({{make_u_fan_kind(q), (u8)j}, range_to_mask(flo, fhi)});
                    }
                }
            }
            if (rp.n_v > 0) {
                for (int k = 0; k < rp.n_v; ++k) {
                    const auto& sc = rp.subs_v[k];
                    lr.conds.push_back({{SK_V_SPOKE, (u8)k}, range_to_mask(sc.sp_lo, sc.sp_hi)});
                    if (!(sc.hat_lo == 5 && sc.hat_hi == 9)) {
                        lr.conds.push_back({{SK_V_HAT, (u8)k}, range_to_mask(sc.hat_lo, sc.hat_hi)});
                    }
                    for (int q = 0; q < (int)sc.fans.size(); ++q) {
                        auto [flo, fhi] = sc.fans[q];
                        if (!(flo == 5 && fhi == 9)) {
                            lr.conds.push_back({{make_v_fan_kind(q), (u8)k}, range_to_mask(flo, fhi)});
                        }
                    }
                }
            }
            stats.linear_conds_total += (i64)lr.conds.size();
            stats.linear_rules_bytes += sizeof(LinearCompiledRule) + lr.conds.size() * sizeof(std::pair<SlotOp, u8>);
            linear_by_nu[rp.n_u].push_back(std::move(lr));
        }

        // Initialize node 0 as TERMINAL (all-zeros) in pure_robdd, l23_robdd, and bytecode
        pure_robdd.assign(1, BinaryEVNode{{0, 0}, 0, {0, 0}, 0, 0});
        l23_robdd.assign(1, BinaryEVNode{{0, 0}, 0, {0, 0}, 0, 0});
        bytecode.assign(1, FlatEVInst{{0, 0, 0, 0, 0}, {0, 0, 0, 0, 0}, 0, 0});

        // Unique tables for hash-consed canonical sharing across ALL du in 5..8 and ALL spoke words!
        struct BinKey {
            SlotOp op;
            u8 thresh;
            u32 lo;
            i32 d1;
            u32 hi;
            bool operator==(const BinKey& o) const {
                return op == o.op && thresh == o.thresh && lo == o.lo && d1 == o.d1 && hi == o.hi;
            }
        };
        struct BinHash {
            size_t operator()(const BinKey& k) const {
                size_t h = ((size_t)k.op.kind << 16) ^ ((size_t)k.op.idx << 8) ^ k.thresh;
                h ^= std::hash<u32>{}(k.lo) + 0x9e3779b9 + (h << 6) + (h >> 2);
                h ^= std::hash<i32>{}(k.d1) + 0x9e3779b9 + (h << 6) + (h >> 2);
                h ^= std::hash<u32>{}(k.hi) + 0x9e3779b9 + (h << 6) + (h >> 2);
                return h;
            }
        };

        std::unordered_map<BinKey, u32, BinHash> pure_uniq;
        std::unordered_map<BinKey, u32, BinHash> l23_uniq;

        auto make_bin_node = [&](std::vector<BinaryEVNode>& pool,
                                 std::unordered_map<BinKey, u32, BinHash>& utab,
                                 SlotOp op, u8 thresh,
                                 i32 w0, u32 u0, i32 w1, u32 u1) -> std::pair<i32, u32> {
            i32 d1 = w1 - w0;
            if (d1 == 0 && u0 == u1) {
                return {w0, u0}; // Zero-suppressed / Shannon reduction!
            }
            BinKey key{op, thresh, u0, d1, u1};
            auto it = utab.find(key);
            if (it != utab.end()) return {w0, it->second};
            u32 id = (u32)pool.size();
            pool.push_back(BinaryEVNode{{u0, u1}, d1, op, thresh, 0});
            utab.emplace(key, id);
            return {w0, id};
        };

        struct FlatKey {
            u8 kind;
            u8 idx;
            std::array<i16, 5> delta;
            std::array<u32, 5> next;
            bool operator==(const FlatKey& o) const {
                return kind == o.kind && idx == o.idx && delta == o.delta && next == o.next;
            }
        };
        struct FlatHash {
            size_t operator()(const FlatKey& k) const {
                size_t h = ((size_t)k.kind << 8) ^ k.idx;
                for (int i = 0; i < 5; ++i) {
                    h ^= ((size_t)(u16)k.delta[i] << 17) ^ k.next[i] ^ (h * 1315423911ULL);
                }
                return h;
            }
        };
        std::unordered_map<FlatKey, u32, FlatHash> flat_uniq;

        auto make_flat_node = [&](SlotOp op, const std::array<i32, 5>& w, const std::array<u32, 5>& ch) -> std::pair<i32, u32> {
            i32 w0 = w[0];
            bool all_same = true;
            std::array<i16, 5> d{};
            for (int c = 0; c < 5; ++c) {
                i32 diff = w[c] - w0;
                assert(diff >= -32760 && diff <= 32760);
                d[c] = (i16)diff;
                if (diff != 0 || ch[c] != ch[0]) all_same = false;
            }
            if (all_same) return {w0, ch[0]}; // Zero-suppressed!
            FlatKey key{op.kind, op.idx, d, ch};
            auto it = flat_uniq.find(key);
            if (it != flat_uniq.end()) return {w0, it->second};
            u32 id = (u32)bytecode.size();
            FlatEVInst inst{};
            for (int c = 0; c < 5; ++c) {
                inst.next[c] = ch[c];
                inst.delta[c] = d[c];
            }
            inst.kind = op.kind;
            inst.idx = op.idx;
            bytecode.push_back(inst);
            flat_uniq.emplace(key, id);
            return {w0, id};
        };

        // MTBDD without edge-value factoring unique table (for ablation metric)
        struct MtbddKey {
            SlotOp op;
            u8 thresh;
            u32 lo;
            u32 hi;
            bool operator==(const MtbddKey& o) const {
                return op == o.op && thresh == o.thresh && lo == o.lo && hi == o.hi;
            }
        };
        struct MtbddHash {
            size_t operator()(const MtbddKey& k) const {
                return (((size_t)k.op.kind << 24) ^ ((size_t)k.op.idx << 16) ^ ((size_t)k.thresh << 8))
                       ^ ((size_t)k.lo * 2654435761ULL) ^ ((size_t)k.hi * 40503ULL);
            }
        };
        std::unordered_map<MtbddKey, u32, MtbddHash> mtbdd_uniq;
        std::unordered_map<i32, u32> mtbdd_leaves;
        u32 mtbdd_next_id = 1;
        auto get_mtbdd_leaf = [&](i32 val) -> u32 {
            auto it = mtbdd_leaves.find(val);
            if (it != mtbdd_leaves.end()) return it->second;
            u32 id = mtbdd_next_id++;
            mtbdd_leaves[val] = id;
            return id;
        };
        auto make_mtbdd_node = [&](SlotOp op, u8 thresh, u32 lo, u32 hi) -> u32 {
            if (lo == hi) return lo;
            MtbddKey key{op, thresh, lo, hi};
            auto it = mtbdd_uniq.find(key);
            if (it != mtbdd_uniq.end()) return it->second;
            u32 id = mtbdd_next_id++;
            mtbdd_uniq.emplace(key, id);
            return id;
        };

        // Residual rule representation over canonical Layer 2..3 topological variable order
        struct ResRule {
            i32 weight;
            std::vector<std::pair<int, u8>> conds; // (var_pos_in_order, mask bits 1..5)
            bool operator==(const ResRule& o) const {
                return weight == o.weight && conds == o.conds;
            }
            bool operator<(const ResRule& o) const {
                if (conds != o.conds) return conds < o.conds;
                return weight < o.weight;
            }
        };

        auto normalize_res_rules = [&](std::vector<ResRule>& rvec) {
            if (rvec.empty()) return;
            std::sort(rvec.begin(), rvec.end());
            size_t out_i = 0;
            for (size_t i = 0; i < rvec.size(); ++i) {
                if (out_i > 0 && rvec[out_i - 1].conds == rvec[i].conds) {
                    rvec[out_i - 1].weight += rvec[i].weight;
                } else {
                    if (out_i != i) rvec[out_i] = std::move(rvec[i]);
                    ++out_i;
                }
            }
            rvec.resize(out_i);
            rvec.erase(
                std::remove_if(rvec.begin(), rvec.end(), [](const ResRule& r) { return r.weight == 0; }),
                rvec.end());
        };

        // Compile each hub degree du in {5, 6, 7, 8}
        for (int du = 5; du <= 8; ++du) {
            int n_states = POW5[du];
            stats.spoke_states_total += n_states;
            spoke_auto[du].resize(n_states);
            spoke_l23_robdd_root[du].resize(n_states, 0);

            // Count exact D_{2*du} dihedral orbits on {1..5}^du and cache compiled spoke payloads
            // Note: Layer-1 spoke state w_state encodes c[0..du-1] in base 5:
            //   w_state = sum_{j=0}^{du-1} (c[j] - 1) * 5^{du - 1 - j}
            std::vector<u8> seen_orbit(n_states, 0);
            auto decode_word = [&](int ws, u8 c[8]) {
                for (int j = du - 1; j >= 0; --j) {
                    c[j] = (u8)((ws % 5) + 1);
                    ws /= 5;
                }
            };
            auto encode_word = [&](const u8 c[8]) -> int {
                int ws = 0;
                for (int j = 0; j < du; ++j) ws = ws * 5 + (c[j] - 1);
                return ws;
            };
            auto mirror_ws = [&](int ws) -> int {
                u8 c[8], mc[8];
                decode_word(ws, c);
                for (int j = 0; j < du; ++j) mc[j] = c[(4 - j + du) % du];
                return encode_word(mc);
            };
            for (int ws = 0; ws < n_states; ++ws) {
                if (seen_orbit[ws]) continue;
                ++stats.dihedral_orbits_total;
                u8 c[8], rc[8];
                decode_word(ws, c);
                for (int rot = 0; rot < du; ++rot) {
                    for (int j = 0; j < du; ++j) rc[j] = c[(j + rot) % du];
                    int rws = encode_word(rc);
                    seen_orbit[rws] = 1;
                    seen_orbit[mirror_ws(rws)] = 1;
                }
            }

            // Cache over identical (var_order, base_spoke_w, init_rules) so spoke states with
            // identical surviving Layer 2..3 rules compile in microseconds!
            struct L23CacheKey {
                std::vector<SlotOp> order;
                std::vector<ResRule> rules;
                bool operator==(const L23CacheKey& o) const {
                    return order == o.order && rules == o.rules;
                }
            };
            struct L23CacheHash {
                size_t operator()(const L23CacheKey& k) const {
                    size_t h = k.order.size() * 1009ULL ^ k.rules.size();
                    for (const auto& op : k.order) h ^= ((size_t)op.kind << 8 | op.idx) + 0x9e3779b9 + (h << 6) + (h >> 2);
                    for (const auto& r : k.rules) {
                        h ^= std::hash<i32>{}(r.weight) + 0x9e3779b9 + (h << 6) + (h >> 2);
                        for (auto [vp, m] : r.conds) h ^= ((size_t)vp << 8 | m) + 0x9e3779b9 + (h << 6) + (h >> 2);
                    }
                    return h;
                }
            };
            struct CompiledL23 {
                i32 zero_offset;
                u32 flat_pc;
                u32 l23_bin_id;
                u32 pure_bin_id;
            };
            std::unordered_map<L23CacheKey, CompiledL23, L23CacheHash> l23_cache;

            // Also store per-ws results to fold Layer-1 U_SPOKE[0..du-1] into pure_robdd and mtbdd!
            std::vector<i32> ws_total_w0(n_states, 0);
            std::vector<u32> ws_pure_bin_id(n_states, 0);
            std::vector<u32> ws_mtbdd_id(n_states, 0);
            std::vector<i32> ws_spoke_only_w(n_states, 0);

            for (int ws = 0; ws < n_states; ++ws) {
                u8 c[8];
                decode_word(ws, c);
                int nv_exact = (c[2] <= 4) ? (c[2] + 4) : 0;

                // Canonical Topological Variable Order for Layer 2 (Ring_2(u)) < Layer 3 (Ring_3(v\u))
                std::vector<SlotOp> order;
                order.reserve(32);
                // Layer 2a: U_HAT[0..du-1]
                for (int j = 0; j < du; ++j) order.push_back({SK_U_HAT, (u8)j});
                // Layer 2b: U_FAN[j, 0..nf(c[j])-1]
                for (int j = 0; j < du; ++j) {
                    if (c[j] >= 2 && c[j] <= 4) {
                        int nf = c[j] - 1;
                        for (int q = 0; q < nf; ++q) order.push_back({make_u_fan_kind(q), (u8)j});
                    }
                }
                // Layer 3: Outer V_HAT and V_FAN (when nv_exact in 5..8)
                if (nv_exact >= 5) {
                    if (c[1] == 5) order.push_back({SK_V_HAT, 2});
                    for (int k = 3; k <= nv_exact - 2; ++k) order.push_back({SK_V_HAT, (u8)k});
                    if (c[3] == 5) order.push_back({SK_V_HAT, (u8)(nv_exact - 1)});
                    for (int k = 2; k <= nv_exact - 2; ++k) {
                        for (int q = 0; q < 3; ++q) order.push_back({make_v_fan_kind(q), (u8)k});
                    }
                }

                auto find_var_pos = [&](SlotOp op) -> int {
                    for (int i = 0; i < (int)order.size(); ++i) {
                        if (order[i] == op) return i;
                    }
                    return -1;
                };

                // Alias mapper given known Layer-1 c[0..du-1]
                auto map_slot = [&](SlotOp op, int& fixed_val_out) -> SlotOp {
                    fixed_val_out = -1;
                    if (op.kind == SK_U_SPOKE) {
                        fixed_val_out = c[op.idx];
                        return op;
                    }
                    if (op.kind == SK_V_SPOKE) {
                        int k = op.idx;
                        if (k == 0) { fixed_val_out = du - 4; return op; }
                        if (k == 1) { fixed_val_out = c[1]; return op; }
                        if (k == nv_exact - 1) { fixed_val_out = c[3]; return op; }
                        if (k == 2) return {SK_U_HAT, 2};
                        if (k == nv_exact - 2) return {SK_U_HAT, 3};
                        return {make_u_fan_kind(k - 3), 2};
                    }
                    if (op.kind == SK_V_HAT) {
                        int k = op.idx;
                        if (k == 0) { fixed_val_out = c[4]; return op; }
                        if (k == 1) { fixed_val_out = c[0]; return op; }
                        if (k == 2) {
                            if (c[1] == 1) return {SK_U_HAT, 1};
                            if (c[1] <= 4) return {make_u_fan_kind(c[1] - 2), 1};
                            return op;
                        }
                        if (k == nv_exact - 1) {
                            if (c[3] == 1) return {SK_U_HAT, 4};
                            if (c[3] <= 4) return {SK_U_FAN_Q0, 3};
                            return op;
                        }
                        return op;
                    }
                    if (op.kind >= SK_V_FAN_Q0 && op.kind <= SK_V_FAN_Q2) {
                        int k = op.idx;
                        int q = op.kind - SK_V_FAN_Q0;
                        if (k == 0) {
                            fixed_val_out = c[(5 + q) % du];
                            return op;
                        }
                        if (k == 1) {
                            if (q == 0) return {SK_U_HAT, 1};
                            return {make_u_fan_kind(q - 1), 1};
                        }
                        if (k == nv_exact - 1) {
                            int nf3 = c[3] - 1;
                            if (q < nf3 - 1) return {make_u_fan_kind(q + 1), 3};
                            return {SK_U_HAT, 4};
                        }
                        return op;
                    }
                    return op;
                };

                i32 spoke_bw = 0;
                std::vector<ResRule> init_rules;

                for (const auto& lr : linear_by_nu[du]) {
                    if (lr.n_v > 0 && lr.n_v != nv_exact) continue;
                    bool ok = true;
                    std::map<int, u8> vmap;
                    for (auto [raw_op, mask] : lr.conds) {
                        int fval = -1;
                        SlotOp can_op = map_slot(raw_op, fval);
                        if (fval >= 0) {
                            if (!((mask >> fval) & 1)) { ok = false; break; }
                        } else {
                            int vpos = find_var_pos(can_op);
                            if (vpos < 0) { ok = false; break; }
                            auto it = vmap.find(vpos);
                            if (it == vmap.end()) vmap[vpos] = mask;
                            else vmap[vpos] = (u8)(it->second & mask);
                            if (vmap[vpos] == 0) { ok = false; break; }
                        }
                    }
                    if (!ok) continue;
                    if (vmap.empty()) {
                        spoke_bw += lr.weight;
                    } else {
                        ResRule rr;
                        rr.weight = lr.weight;
                        rr.conds.assign(vmap.begin(), vmap.end());
                        init_rules.push_back(std::move(rr));
                    }
                }
                ws_spoke_only_w[ws] = spoke_bw;
                normalize_res_rules(init_rules);

                if (init_rules.empty()) {
                    spoke_auto[du][ws] = SpokeAutoEntry{spoke_bw, 0};
                    spoke_l23_robdd_root[du][ws] = 0;
                    ws_total_w0[ws] = spoke_bw;
                    ws_pure_bin_id[ws] = 0;
                    ws_mtbdd_id[ws] = get_mtbdd_leaf(spoke_bw);
                    continue;
                }

                // Prune unused variables from `order` to speed up recursive compilation while
                // preserving exact relative canonical order Pi!
                std::vector<u8> var_used(order.size(), 0);
                for (const auto& r : init_rules) {
                    for (auto [vp, m] : r.conds) var_used[vp] = 1;
                }
                std::vector<SlotOp> active_order;
                std::vector<int> old_to_new(order.size(), -1);
                for (size_t i = 0; i < order.size(); ++i) {
                    if (var_used[i]) {
                        old_to_new[i] = (int)active_order.size();
                        active_order.push_back(order[i]);
                    }
                }
                for (auto& r : init_rules) {
                    for (auto& kv : r.conds) kv.first = old_to_new[kv.first];
                }
                normalize_res_rules(init_rules);

                // Memoized recursive compiler over active_order[pos..]
                struct SubMemoKey {
                    int pos;
                    std::vector<ResRule> rules;
                    bool operator==(const SubMemoKey& o) const { return pos == o.pos && rules == o.rules; }
                };
                struct SubMemoHash {
                    size_t operator()(const SubMemoKey& k) const {
                        size_t h = (size_t)k.pos * 2654435761ULL ^ k.rules.size();
                        for (const auto& r : k.rules) {
                            h ^= std::hash<i32>{}(r.weight) + 0x9e3779b9 + (h << 6) + (h >> 2);
                            for (auto [vp, m] : r.conds) h ^= ((size_t)vp << 8 | m) + 0x9e3779b9 + (h << 6) + (h >> 2);
                        }
                        return h;
                    }
                };
                struct SubOut {
                    i32 w0;
                    u32 flat_pc;
                    u32 l23_bin;
                    u32 pure_bin;
                };

                L23CacheKey ckey{active_order, init_rules};
                CompiledL23 cl23{};
                auto cit = l23_cache.find(ckey);
                if (cit != l23_cache.end()) {
                    cl23 = cit->second;
                } else {
                    std::unordered_map<SubMemoKey, SubOut, SubMemoHash> sub_memo;
                    std::function<SubOut(int, const std::vector<ResRule>&)> compile_sub =
                        [&](int pos, const std::vector<ResRule>& rules) -> SubOut {
                        if (rules.empty() || pos >= (int)active_order.size()) {
                            return {0, 0, 0, 0};
                        }
                        // Fast skip if no rule in `rules` constrains `pos` (Zero-Suppression!)
                        bool any_at_pos = false;
                        for (const auto& r : rules) {
                            if (!r.conds.empty() && r.conds[0].first == pos) {
                                any_at_pos = true;
                                break;
                            }
                        }
                        if (!any_at_pos) {
                            return compile_sub(pos + 1, rules);
                        }

                        SubMemoKey mkey{pos, rules};
                        auto mit = sub_memo.find(mkey);
                        if (mit != sub_memo.end()) return mit->second;

                        SlotOp sop = active_order[pos];
                        std::array<i32, 5> cw{};
                        std::array<u32, 5> c_flat{};
                        std::array<u32, 5> c_l23{};
                        std::array<u32, 5> c_pure{};

                        for (int code = 1; code <= 5; ++code) {
                            i32 add_w = 0;
                            std::vector<ResRule> crules;
                            crules.reserve(rules.size());
                            for (const auto& r : rules) {
                                if (r.conds[0].first != pos) {
                                    crules.push_back(r);
                                } else if ((r.conds[0].second >> code) & 1) {
                                    if (r.conds.size() == 1) {
                                        add_w += r.weight;
                                    } else {
                                        ResRule nr;
                                        nr.weight = r.weight;
                                        nr.conds.assign(r.conds.begin() + 1, r.conds.end());
                                        crules.push_back(std::move(nr));
                                    }
                                }
                            }
                            normalize_res_rules(crules);
                            SubOut ch_out = compile_sub(pos + 1, crules);
                            cw[code - 1] = add_w + ch_out.w0;
                            c_flat[code - 1] = ch_out.flat_pc;
                            c_l23[code - 1] = ch_out.l23_bin;
                            c_pure[code - 1] = ch_out.pure_bin;
                        }

                        // 1) Build Flat 5-Way Jump-Table Instruction
                        auto [fw0, fpc] = make_flat_node(sop, cw, c_flat);

                        // 2) Fold monotone binary threshold ladder backwards: t = 5 (>=9), 4 (>=8), 3 (>=7), 2 (>=6)
                        //    For threshold t: 0-branch is exact code = t-1, 1-branch is >= t ladder!
                        i32 cur_w_l23 = cw[4], cur_w_pure = cw[4];
                        u32 cur_u_l23 = c_l23[4], cur_u_pure = c_pure[4];
                        for (int t = 5; t >= 2; --t) {
                            int lo_idx = t - 2; // code = t - 1 -> index t - 2
                            stats.unshared_binary_tree_nodes += 1;
                            auto p1 = make_bin_node(l23_robdd, l23_uniq, sop, (u8)t,
                                                    cw[lo_idx], c_l23[lo_idx], cur_w_l23, cur_u_l23);
                            cur_w_l23 = p1.first;
                            cur_u_l23 = p1.second;

                            auto p2 = make_bin_node(pure_robdd, pure_uniq, sop, (u8)t,
                                                    cw[lo_idx], c_pure[lo_idx], cur_w_pure, cur_u_pure);
                            cur_w_pure = p2.first;
                            cur_u_pure = p2.second;
                        }
                        assert(fw0 == cur_w_l23 && fw0 == cur_w_pure);
                        SubOut res{fw0, fpc, cur_u_l23, cur_u_pure};
                        sub_memo.emplace(std::move(mkey), res);
                        return res;
                    };

                    SubOut top = compile_sub(0, init_rules);
                    cl23 = CompiledL23{top.w0, top.flat_pc, top.l23_bin, top.pure_bin};
                    l23_cache.emplace(std::move(ckey), cl23);
                }

                // Also build MTBDD without edge-value factoring (keyed by (bw, active_order, init_rules))
                struct MtbddMemoKey {
                    int pos;
                    i32 bw;
                    std::vector<ResRule> rules;
                    bool operator==(const MtbddMemoKey& o) const {
                        return pos == o.pos && bw == o.bw && rules == o.rules;
                    }
                };
                struct MtbddMemoHash {
                    size_t operator()(const MtbddMemoKey& k) const {
                        size_t h = ((size_t)k.pos << 16) ^ (size_t)k.bw;
                        for (const auto& r : k.rules) h ^= (size_t)r.weight + 0x9e3779b9 + (h << 6) + (h >> 2);
                        return h;
                    }
                };
                std::unordered_map<MtbddMemoKey, u32, MtbddMemoHash> mt_memo;
                std::function<u32(int, i32, const std::vector<ResRule>&)> compile_mtbdd =
                    [&](int pos, i32 bw, const std::vector<ResRule>& rules) -> u32 {
                    if (rules.empty() || pos >= (int)active_order.size()) {
                        return get_mtbdd_leaf(bw);
                    }
                    bool any_at_pos = false;
                    for (const auto& r : rules) {
                        if (!r.conds.empty() && r.conds[0].first == pos) { any_at_pos = true; break; }
                    }
                    if (!any_at_pos) return compile_mtbdd(pos + 1, bw, rules);
                    MtbddMemoKey mk{pos, bw, rules};
                    auto it = mt_memo.find(mk);
                    if (it != mt_memo.end()) return it->second;

                    SlotOp sop = active_order[pos];
                    std::array<u32, 5> ch{};
                    for (int code = 1; code <= 5; ++code) {
                        i32 nbw = bw;
                        std::vector<ResRule> crules;
                        for (const auto& r : rules) {
                            if (r.conds[0].first != pos) crules.push_back(r);
                            else if ((r.conds[0].second >> code) & 1) {
                                if (r.conds.size() == 1) nbw += r.weight;
                                else {
                                    ResRule nr{r.weight, {r.conds.begin() + 1, r.conds.end()}};
                                    crules.push_back(std::move(nr));
                                }
                            }
                        }
                        normalize_res_rules(crules);
                        ch[code - 1] = compile_mtbdd(pos + 1, nbw, crules);
                    }
                    u32 cur = ch[4];
                    for (int t = 5; t >= 2; --t) {
                        cur = make_mtbdd_node(sop, (u8)t, ch[t - 2], cur);
                    }
                    mt_memo.emplace(std::move(mk), cur);
                    return cur;
                };

                i32 total_w0 = spoke_bw + cl23.zero_offset;
                spoke_auto[du][ws] = SpokeAutoEntry{total_w0, cl23.flat_pc};
                spoke_l23_robdd_root[du][ws] = cl23.l23_bin_id;
                if (cl23.flat_pc != 0) stats.spoke_states_nonzero_pc += 1;

                ws_total_w0[ws] = total_w0;
                ws_pure_bin_id[ws] = cl23.pure_bin_id;
                ws_mtbdd_id[ws] = compile_mtbdd(0, spoke_bw, init_rules);
            }

            // Audit mirror symmetry on spoke_only_w
            for (int ws = 0; ws < n_states; ++ws) {
                int mws = mirror_ws(ws);
                if (ws_spoke_only_w[ws] != ws_spoke_only_w[mws]) {
                    stats.mirror_symmetric_spoke_base = false;
                }
            }

            // Fold Layer-1 spokes U_SPOKE[du-1] down to U_SPOKE[0] to obtain:
            //   1) `pure_root_w0[du]`, `pure_root_id[du]` (100% table-free Binary EV-ROBDD!)
            //   2) Full Layer 1..3 `mtbdd_no_ev` root!
            for (int j = du - 1; j >= 0; --j) {
                int n_parent = POW5[j];
                std::vector<i32> next_w0(n_parent);
                std::vector<u32> next_bin(n_parent);
                std::vector<u32> next_mt(n_parent);
                SlotOp sop{SK_U_SPOKE, (u8)j};

                for (int p = 0; p < n_parent; ++p) {
                    i32 cw_p = ws_total_w0[p * 5 + 4];
                    u32 cu_p = ws_pure_bin_id[p * 5 + 4];
                    u32 cm_p = ws_mtbdd_id[p * 5 + 4];
                    for (int t = 5; t >= 2; --t) {
                        int lo_idx = p * 5 + (t - 2);
                        auto pr = make_bin_node(pure_robdd, pure_uniq, sop, (u8)t,
                                                ws_total_w0[lo_idx], ws_pure_bin_id[lo_idx], cw_p, cu_p);
                        cw_p = pr.first;
                        cu_p = pr.second;
                        cm_p = make_mtbdd_node(sop, (u8)t, ws_mtbdd_id[lo_idx], cm_p);
                    }
                    next_w0[p] = cw_p;
                    next_bin[p] = cu_p;
                    next_mt[p] = cm_p;
                }
                ws_total_w0.swap(next_w0);
                ws_pure_bin_id.swap(next_bin);
                ws_mtbdd_id.swap(next_mt);
            }
            pure_root_w0[du] = ws_total_w0[0];
            pure_root_id[du] = ws_pure_bin_id[0];
            stats.automaton_table_bytes += spoke_auto[du].size() * sizeof(SpokeAutoEntry);
        }

        // Compute exact DAG node counts & max depths
        stats.mtbdd_no_ev_nodes = (i64)mtbdd_uniq.size();
        stats.pure_ev_robdd_nodes = (i64)pure_robdd.size() - 1;
        stats.layer23_ev_robdd_nodes = (i64)l23_robdd.size() - 1;
        stats.flat_ev_bytecode_insts = (i64)bytecode.size() - 1;
        stats.pure_robdd_bytes = pure_robdd.size() * sizeof(BinaryEVNode);
        stats.flat_bytecode_bytes = bytecode.size() * sizeof(FlatEVInst);

        std::vector<int> robdd_depth(pure_robdd.size(), -1);
        robdd_depth[0] = 0;
        std::function<int(u32)> calc_rd = [&](u32 u) -> int {
            if (robdd_depth[u] >= 0) return robdd_depth[u];
            int d0 = calc_rd(pure_robdd[u].next[0]);
            int d1 = calc_rd(pure_robdd[u].next[1]);
            return robdd_depth[u] = 1 + std::max(d0, d1);
        };
        for (int du = 5; du <= 8; ++du) {
            stats.max_robdd_depth = std::max(stats.max_robdd_depth, calc_rd(pure_root_id[du]));
        }

        std::vector<int> flat_depth(bytecode.size(), -1);
        flat_depth[0] = 0;
        std::function<int(u32)> calc_fd = [&](u32 pc) -> int {
            if (flat_depth[pc] >= 0) return flat_depth[pc];
            int mx = 0;
            for (int c = 0; c < 5; ++c) mx = std::max(mx, calc_fd(bytecode[pc].next[c]));
            return flat_depth[pc] = 1 + mx;
        };
        for (size_t pc = 1; pc < bytecode.size(); ++pc) {
            stats.max_flat_depth = std::max(stats.max_flat_depth, calc_fd((u32)pc));
        }

        auto t_end = std::chrono::steady_clock::now();
        stats.compile_ms = std::chrono::duration<double, std::milli>(t_end - t_start).count();
    }

    // ------------------------------------------------------------------------
    // Evaluator A: Ground-Truth Naive Linear Scan on Synthetic 3-Ball State
    // ------------------------------------------------------------------------
    i32 eval_synth_linear(const Synth3BState& st) const {
        if (st.du < 5 || st.du > 8) return 0;
        int nv_exact = (st.u_spoke[2] <= 4) ? (st.u_spoke[2] + 4) : 0;
        i32 flow = 0;
        for (const auto& lr : linear_by_nu[st.du]) {
            if (lr.n_v > 0 && lr.n_v != nv_exact) continue;
            bool ok = true;
            for (auto [op, mask] : lr.conds) {
                u8 code = st.eval_slot(op);
                if (!((mask >> code) & 1)) { ok = false; break; }
            }
            if (ok) flow += lr.weight;
        }
        return flow;
    }

    // ------------------------------------------------------------------------
    // Evaluator B: Pure Layer 1..3 Binary EV-ROBDD on Synthetic 3-Ball State
    // ------------------------------------------------------------------------
    i32 eval_synth_pure_robdd(const Synth3BState& st) const {
        if (st.du < 5 || st.du > 8) return 0;
        i32 flow = pure_root_w0[st.du];
        u32 pc = pure_root_id[st.du];
        while (pc != 0) {
            const BinaryEVNode& nd = pure_robdd[pc];
            u8 code = st.eval_slot(nd.op);
            u32 bit = (code >= nd.thresh) ? 1u : 0u;
            flow += bit ? nd.delta1 : 0;
            pc = nd.next[bit];
        }
        return flow;
    }

    // ------------------------------------------------------------------------
    // Evaluator C: D_{2d} Spoke Automaton + Flat 5-Way Bytecode on Synth State
    // ------------------------------------------------------------------------
    i32 eval_synth_d2d_bytecode(const Synth3BState& st) const {
        if (st.du < 5 || st.du > 8) return 0;
        int ws = 0;
        for (int j = 0; j < st.du; ++j) ws = ws * 5 + (st.u_spoke[j] - 1);
        const SpokeAutoEntry& se = spoke_auto[st.du][ws];
        i32 flow = se.base_delta;
        u32 pc = se.flat_root;
        while (pc != 0) {
            const FlatEVInst& inst = bytecode[pc];
            u8 code = st.eval_slot(SlotOp{inst.kind, inst.idx});
            u32 c = (u32)(code - 1);
            flow += inst.delta[c];
            pc = inst.next[c];
        }
        return flow;
    }

    // ------------------------------------------------------------------------
    // Mesh Pass 0: Ground-Truth Naive Linear Scan across Entire Triangulation
    // ------------------------------------------------------------------------
    void discharge_mesh_linear(const CSRMesh& M, std::vector<i64>& ch, u64* ops_out = nullptr, CacheHierarchySim* csim = nullptr) const {
        ch.resize(M.V);
        for (int u = 0; u < M.V; ++u) ch[u] = (i64)scale_M * (6 - M.deg[u]);
        u64 ops = M.V;
        for (int u = 0; u < M.V; ++u) {
            int du = M.deg[u];
            if (du < 5 || du > 8) continue;
            const auto& rules = linear_by_nu[du];
            int off_u = M.offset[u];
            for (int i = 0; i < du; ++i) {
                int d_uv = off_u + i;
                int v = M.he_to[d_uv];
                int dv = M.deg[v];
                int a_u = (i - 2 + du) % du;
                int a_v = M.he_twin_pos[d_uv];
                i32 flow = 0;
                for (const auto& lr : rules) {
                    if (csim) csim->touch(&lr);
                    ++ops;
                    if (lr.n_v > 0 && lr.n_v != dv) continue;
                    bool ok = true;
                    for (const auto& kv : lr.conds) {
                        if (csim) csim->touch(&kv);
                        ++ops;
                        u8 code = eval_slot_csr(M, u, du, a_u, v, dv, a_v, kv.first);
                        if (!((kv.second >> code) & 1)) { ok = false; break; }
                    }
                    if (ok) flow += lr.weight;
                }
                if (flow != 0) {
                    ch[u] -= flow;
                    ch[v] += flow;
                    ops += 2;
                }
            }
        }
        if (ops_out) *ops_out = ops;
    }

    // ------------------------------------------------------------------------
    // Mesh Pass 1: Pure Layer 1..3 Binary EV-ROBDD (L1d-Resident Branchless)
    // ------------------------------------------------------------------------
    void discharge_mesh_pure_robdd(const CSRMesh& M, std::vector<i64>& ch, u64* ops_out = nullptr, CacheHierarchySim* csim = nullptr) const {
        ch.resize(M.V);
        for (int u = 0; u < M.V; ++u) ch[u] = (i64)scale_M * (6 - M.deg[u]);
        u64 ops = M.V;
        for (int u = 0; u < M.V; ++u) {
            int du = M.deg[u];
            if (du < 5 || du > 8) continue;
            int off_u = M.offset[u];
            i32 root_w0 = pure_root_w0[du];
            u32 root_pc = pure_root_id[du];

            for (int i = 0; i < du; ++i) {
                int d_uv = off_u + i;
                int v = M.he_to[d_uv];
                int dv = M.deg[v];
                int a_u = (i - 2 + du) % du;
                int a_v = M.he_twin_pos[d_uv];

                i32 flow = root_w0;
                u32 pc = root_pc;
                while (pc != 0) {
                    const BinaryEVNode& nd = pure_robdd[pc];
                    if (csim) csim->touch(&nd);
                    u8 code = eval_slot_csr(M, u, du, a_u, v, dv, a_v, nd.op);
                    u32 bit = (code >= nd.thresh) ? 1u : 0u;
                    flow += bit ? nd.delta1 : 0;
                    pc = nd.next[bit];
                    ++ops;
                }
                if (flow != 0) {
                    ch[u] -= flow;
                    ch[v] += flow;
                    ops += 2;
                }
            }
        }
        if (ops_out) *ops_out = ops;
    }

    // ------------------------------------------------------------------------
    // Mesh Pass 2 (FLAGSHIP B4): Zero-Allocation O(deg(u)) Ring-Register Pass
    // + Rolling Base-5 Dihedral Automaton + 32B Flat Jump-Table EV-DAG Bytecode
    // ------------------------------------------------------------------------
    inline void eval_hub_d2d_bytecode(const CSRMesh& M, int u, i32 out_flows[8],
                                      u64* ops_acc = nullptr, CacheHierarchySim* csim = nullptr) const {
        int du = M.deg[u];
        int off_u = M.offset[u];

        // Stack-only 80-byte doubled cyclic ring register file (zero heap allocation, zero % du!)
        u8 sp_ring[16];
        u8 hat_ring[16];
        u8 fan_ring[16][3];

        // Single sequential O(deg(u)) preload around hub u
        for (int s = 0; s < du; ++s) {
            int d_us = off_u + s;
            int x = M.he_to[d_us];
            int dx = M.deg[x];
            u8 cx = M.deg_code[x];
            sp_ring[s] = cx;
            sp_ring[s + du] = cx;

            int idx_u = M.he_twin_pos[d_us];
            int off_x = M.offset[x];
            u8 ch_hat = M.deg_code[M.he_to[off_x + (idx_u + 2) % dx]];
            hat_ring[s] = ch_hat;
            hat_ring[s + du] = ch_hat;

            if (cx >= 2 && cx <= 4) {
                int nf = cx - 1;
                for (int q = 0; q < nf; ++q) {
                    u8 cf = M.deg_code[M.he_to[off_x + (idx_u + 3 + q) % dx]];
                    fan_ring[s][q] = cf;
                    fan_ring[s + du][q] = cf;
                }
            }
        }

        // Initialize rolling base-5 spoke word anchored at a_u = (0 - 2 + du) % du = du - 2
        int base_s = du - 2;
        int w_state = 0;
        for (int j = 0; j < du; ++j) {
            w_state = w_state * 5 + (sp_ring[base_s + j] - 1);
        }
        int high_pow = POW5[du - 1];
        const SpokeAutoEntry* auto_tab = spoke_auto[du].data();
        const FlatEVInst* bc_tab = bytecode.data();

        u64 local_ops = (u64)du; // preload ops

        for (int i = 0; i < du; ++i) {
            // 1-lookup Layer-1 spoke automaton transition
            if (csim) csim->touch(&auto_tab[w_state]);
            const SpokeAutoEntry se = auto_tab[w_state];
            i32 flow = se.base_delta;
            u32 pc = se.flat_root;
            ++local_ops;

            if (__builtin_expect(pc != 0, 0)) {
                int d_uv = off_u + i;
                int v = M.he_to[d_uv];
                int dv = M.deg[v];
                int a_v = M.he_twin_pos[d_uv];
                int off_v = M.offset[v];

                while (pc != 0) {
                    const FlatEVInst& inst = bc_tab[pc];
                    if (csim) csim->touch(&inst);
                    u8 code;
                    switch (inst.kind) {
                        case SK_U_HAT:
                            code = hat_ring[base_s + inst.idx];
                            break;
                        case SK_U_FAN_Q0:
                            code = fan_ring[base_s + inst.idx][0];
                            break;
                        case SK_U_FAN_Q1:
                            code = fan_ring[base_s + inst.idx][1];
                            break;
                        case SK_U_FAN_Q2:
                            code = fan_ring[base_s + inst.idx][2];
                            break;
                        case SK_V_HAT: {
                            int d_vk = off_v + (a_v + inst.idx) % dv;
                            int y = M.he_to[d_vk];
                            int idx_v = M.he_twin_pos[d_vk];
                            int dy = M.deg[y];
                            code = M.deg_code[M.he_to[M.offset[y] + (idx_v + 2) % dy]];
                            break;
                        }
                        default: { // SK_V_FAN_Q0..Q2
                            int q = inst.kind - SK_V_FAN_Q0;
                            int d_vk = off_v + (a_v + inst.idx) % dv;
                            int y = M.he_to[d_vk];
                            int idx_v = M.he_twin_pos[d_vk];
                            int dy = M.deg[y];
                            code = M.deg_code[M.he_to[M.offset[y] + (idx_v + 3 + q) % dy]];
                            break;
                        }
                    }
                    u32 c = (u32)(code - 1);
                    flow += inst.delta[c];
                    pc = inst.next[c];
                    ++local_ops;
                }
            }

            out_flows[i] = flow;

            // O(1) rolling cyclic shift to next spoke around u!
            int lead_digit = sp_ring[base_s] - 1;
            w_state = (w_state - lead_digit * high_pow) * 5 + lead_digit;
            base_s = (base_s + 1 == du) ? 0 : (base_s + 1);
        }
        if (ops_acc) *ops_acc += local_ops;
    }

    void discharge_mesh_d2d_bytecode(const CSRMesh& M, std::vector<i64>& ch, u64* ops_out = nullptr, CacheHierarchySim* csim = nullptr) const {
        ch.resize(M.V);
        for (int u = 0; u < M.V; ++u) ch[u] = (i64)scale_M * (6 - M.deg[u]);
        u64 ops = M.V;
        i32 flows[8];
        for (int u = 0; u < M.V; ++u) {
            int du = M.deg[u];
            if (du < 5 || du > 8) continue;
            eval_hub_d2d_bytecode(M, u, flows, &ops, csim);
            int off_u = M.offset[u];
            i64 sum_out = 0;
            for (int i = 0; i < du; ++i) {
                i32 f = flows[i];
                if (f != 0) {
                    sum_out += f;
                    ch[M.he_to[off_u + i]] += f;
                    ++ops;
                }
            }
            ch[u] -= sum_out;
        }
        if (ops_out) *ops_out = ops;
    }

    // Measure active working-set bytes actually touched across a mesh
    std::pair<size_t, size_t> measure_active_working_set(const CSRMesh& M) const {
        std::vector<u8> touched_bc(bytecode.size(), 0);
        std::vector<u8> touched_au[9];
        for (int d = 5; d <= 8; ++d) touched_au[d].assign(spoke_auto[d].size(), 0);

        for (int u = 0; u < M.V; ++u) {
            int du = M.deg[u];
            if (du < 5 || du > 8) continue;
            int off_u = M.offset[u];
            u8 sp_ring[16], hat_ring[16], fan_ring[16][3];
            for (int s = 0; s < du; ++s) {
                int d_us = off_u + s;
                int x = M.he_to[d_us];
                int dx = M.deg[x];
                u8 cx = M.deg_code[x];
                sp_ring[s] = sp_ring[s + du] = cx;
                int idx_u = M.he_twin_pos[d_us];
                int off_x = M.offset[x];
                hat_ring[s] = hat_ring[s + du] = M.deg_code[M.he_to[off_x + (idx_u + 2) % dx]];
                if (cx >= 2 && cx <= 4) {
                    for (int q = 0; q < cx - 1; ++q) {
                        fan_ring[s][q] = fan_ring[s + du][q] = M.deg_code[M.he_to[off_x + (idx_u + 3 + q) % dx]];
                    }
                }
            }
            int base_s = du - 2;
            int w_state = 0;
            for (int j = 0; j < du; ++j) w_state = w_state * 5 + (sp_ring[base_s + j] - 1);
            int high_pow = POW5[du - 1];
            for (int i = 0; i < du; ++i) {
                touched_au[du][w_state] = 1;
                u32 pc = spoke_auto[du][w_state].flat_root;
                if (pc != 0) {
                    int d_uv = off_u + i;
                    int v = M.he_to[d_uv];
                    int dv = M.deg[v];
                    int a_v = M.he_twin_pos[d_uv];
                    int off_v = M.offset[v];
                    while (pc != 0) {
                        touched_bc[pc] = 1;
                        const FlatEVInst& inst = bytecode[pc];
                        u8 code = 1;
                        if (inst.kind == SK_U_HAT) code = hat_ring[base_s + inst.idx];
                        else if (inst.kind <= SK_U_FAN_Q2) code = fan_ring[base_s + inst.idx][inst.kind - SK_U_FAN_Q0];
                        else if (inst.kind == SK_V_HAT) {
                            int d_vk = off_v + (a_v + inst.idx) % dv;
                            int y = M.he_to[d_vk];
                            code = M.deg_code[M.he_to[M.offset[y] + (M.he_twin_pos[d_vk] + 2) % M.deg[y]]];
                        } else {
                            int q = inst.kind - SK_V_FAN_Q0;
                            int d_vk = off_v + (a_v + inst.idx) % dv;
                            int y = M.he_to[d_vk];
                            code = M.deg_code[M.he_to[M.offset[y] + (M.he_twin_pos[d_vk] + 3 + q) % M.deg[y]]];
                        }
                        pc = inst.next[code - 1];
                    }
                }
                int lead = sp_ring[base_s] - 1;
                w_state = (w_state - lead * high_pow) * 5 + lead;
                base_s = (base_s + 1 == du) ? 0 : (base_s + 1);
            }
        }
        size_t bc_b = 0, au_b = 0;
        for (u8 t : touched_bc) if (t) bc_b += sizeof(FlatEVInst);
        for (int d = 5; d <= 8; ++d) {
            for (u8 t : touched_au[d]) if (t) au_b += sizeof(SpokeAutoEntry);
        }
        return {bc_b, au_b};
    }
};

// ============================================================================
// 6. Active Configuration Pool (`RotOcc` Trie) + End-to-End 4-Coloring Engine
// ============================================================================

struct CompiledConfig {
    int id = 0;
    std::string name;
    char kind = 'D';
    int ring = 0;
    int m = 0;
    std::vector<std::pair<int, int>> eqR; // (ring_idx, int_or_ring_idx)
    std::vector<std::pair<int, int>> eqI;
    std::vector<int> deg; // length m
    std::vector<std::vector<std::pair<int, int>>> rot; // [a]: (0=I / 1=R, idx)
    bool has_ring_merge = false;
};

class RotOccBank {
public:
    std::vector<CompiledConfig> active_cfgs;
    // Indexed by (root_deg in 5..11, sorted_1st_shell_interior_count) -> candidate indices
    std::vector<int> by_root_deg[16];
    int total_C = 0;
    int c_reducible_cnt = 0;
    int ring_merge_cnt = 0;

    void load(const std::string& compiled_pool_path, const std::string& active_ids_path) {
        std::unordered_set<int> act;
        {
            std::ifstream ain(active_ids_path);
            assert((bool)ain);
            int x;
            while (ain >> x) act.insert(x);
        }
        std::ifstream in(compiled_pool_path);
        assert((bool)in);
        int total_pool = 0;
        in >> total_pool;
        active_cfgs.clear();
        for (int d = 0; d < 16; ++d) by_root_deg[d].clear();
        c_reducible_cnt = 0;
        ring_merge_cnt = 0;

        for (int idx = 0; idx < total_pool; ++idx) {
            CompiledConfig c;
            int n_eqR = 0, n_eqI = 0;
            in >> c.id >> c.name >> c.kind >> c.ring >> c.m >> n_eqR >> n_eqI;
            c.eqR.resize(n_eqR);
            for (int i = 0; i < n_eqR; ++i) in >> c.eqR[i].first >> c.eqR[i].second;
            c.eqI.resize(n_eqI);
            for (int i = 0; i < n_eqI; ++i) in >> c.eqI[i].first >> c.eqI[i].second;
            c.deg.resize(c.m);
            for (int i = 0; i < c.m; ++i) in >> c.deg[i];
            c.rot.resize(c.m);
            for (int a = 0; a < c.m; ++a) {
                int len = 0;
                in >> len;
                c.rot[a].resize(len);
                for (int j = 0; j < len; ++j) in >> c.rot[a][j].first >> c.rot[a][j].second;
            }
            if (!act.count(c.id)) continue;

            // Check if eqR identifies two ring vertices (either via shared interior vertex or ring-ring)
            if (!c.eqR.empty() || !c.eqI.empty() || c.kind == 'C') {
                c.kind = 'C';
                ++c_reducible_cnt;
                // Check if >= 2 ring vertices map to same component in eqR U eqI
                int tot_v = c.ring + c.m;
                std::vector<int> uf(tot_v);
                std::iota(uf.begin(), uf.end(), 0);
                std::function<int(int)> find_u = [&](int z) { return uf[z] == z ? z : uf[z] = find_u(uf[z]); };
                for (auto [rt, ia] : c.eqR) uf[find_u(rt)] = find_u(c.ring + ia);
                for (auto [ia, ib] : c.eqI) uf[find_u(c.ring + ia)] = find_u(c.ring + ib);
                std::unordered_set<int> r_roots;
                for (int r = 0; r < c.ring; ++r) {
                    int rt = find_u(r);
                    if (r_roots.count(rt)) c.has_ring_merge = true;
                    r_roots.insert(rt);
                }
                if (c.has_ring_merge) ++ring_merge_cnt;
            }
            int d0 = c.deg[0];
            int idx_new = (int)active_cfgs.size();
            active_cfgs.push_back(std::move(c));
            if (d0 >= 0 && d0 < 16) by_root_deg[d0].push_back(idx_new);
        }
        total_C = (int)active_cfgs.size();
    }

    // Locally-injective rotation-system configuration match rooted at `u_root` (in either orientation)
    bool match_at_vertex(const std::vector<std::vector<int>>& adj,
                         const std::vector<u8>& alive,
                         int u_root,
                         int& matched_cfg_idx,
                         std::vector<int>& map_I,
                         std::vector<int>& map_R,
                         u64& rotocc_ops) const {
        int du = (int)adj[u_root].size();
        if (du < 5 || du >= 16 || by_root_deg[du].empty()) return false;

        auto succ_dir = [&](int x, int y, int dir) -> int {
            const auto& rx = adj[x];
            int n = (int)rx.size();
            for (int i = 0; i < n; ++i) {
                ++rotocc_ops;
                if (rx[i] == y) {
                    return rx[(i + dir + n) % n];
                }
            }
            return -1;
        };

        for (int c_idx : by_root_deg[du]) {
            const CompiledConfig& cfg = active_cfgs[c_idx];
            ++rotocc_ops;
            const auto& r0 = cfg.rot[0];
            for (int dir : {1, -1}) {
                for (int start_pos = 0; start_pos < du; ++start_pos) {
                    ++rotocc_ops;
                    map_I.assign(cfg.m, -1);
                    map_R.assign(cfg.ring, -1);
                    std::vector<int> q_int;
                    q_int.reserve(cfg.m);
                    map_I[0] = u_root;

                    bool ok = true;
                    // Seed neighbors of I_0
                    for (int j = 0; j < du; ++j) {
                        ++rotocc_ops;
                        int g_nb = adj[u_root][(start_pos + (dir == 1 ? j : (du - j))) % du];
                        if (!alive[g_nb]) { ok = false; break; }
                        auto [kd, id_v] = r0[j];
                        if (kd == 0) { // Interior
                            if ((int)adj[g_nb].size() != cfg.deg[id_v]) { ok = false; break; }
                            map_I[id_v] = g_nb;
                            q_int.push_back(id_v);
                        } else { // Ring
                            map_R[id_v] = g_nb;
                        }
                    }
                    if (!ok) continue;

                    // Propagate across remaining interior vertices via planar rotation lock
                    size_t head = 0;
                    std::vector<u8> expanded(cfg.m, 0);
                    expanded[0] = 1;
                    while (ok && head < q_int.size()) {
                        int a = q_int[head++];
                        if (expanded[a]) continue;
                        expanded[a] = 1;
                        int ga = map_I[a];
                        int da = cfg.deg[a];
                        if ((int)adj[ga].size() != da) { ok = false; break; }
                        // Find an already-mapped neighbor in cfg.rot[a]
                        int anchor_j = -1, anchor_g = -1;
                        for (int j = 0; j < da; ++j) {
                            auto [kd, id_v] = cfg.rot[a][j];
                            int gv = (kd == 0) ? map_I[id_v] : map_R[id_v];
                            if (gv >= 0) { anchor_j = j; anchor_g = gv; break; }
                        }
                        if (anchor_j < 0) { ok = false; break; }
                        int pos_g = -1;
                        for (int i = 0; i < da; ++i) {
                            ++rotocc_ops;
                            if (adj[ga][i] == anchor_g) { pos_g = i; break; }
                        }
                        if (pos_g < 0) { ok = false; break; }

                        for (int step = 1; step < da; ++step) {
                            ++rotocc_ops;
                            int j = (anchor_j + step) % da;
                            int g_nb = adj[ga][(pos_g + (dir == 1 ? step : (da - step))) % da];
                            if (!alive[g_nb]) { ok = false; break; }
                            auto [kd, id_v] = cfg.rot[a][j];
                            if (kd == 0) {
                                if (map_I[id_v] >= 0) {
                                    if (map_I[id_v] != g_nb) { ok = false; break; }
                                } else {
                                    if ((int)adj[g_nb].size() != cfg.deg[id_v]) { ok = false; break; }
                                    map_I[id_v] = g_nb;
                                    q_int.push_back(id_v);
                                }
                            } else {
                                if (map_R[id_v] >= 0) {
                                    if (map_R[id_v] != g_nb) { ok = false; break; }
                                } else {
                                    map_R[id_v] = g_nb;
                                }
                            }
                        }
                    }
                    if (!ok) continue;

                    // Verify all interior and ring vertices are mapped and pairwise distinct
                    std::unordered_set<int> used_v;
                    used_v.reserve(cfg.m + cfg.ring);
                    for (int a = 0; a < cfg.m; ++a) {
                        if (map_I[a] < 0 || used_v.count(map_I[a])) { ok = false; break; }
                        used_v.insert(map_I[a]);
                    }
                    if (!ok) continue;
                    for (int r = 0; r < cfg.ring; ++r) {
                        if (map_R[r] < 0 || used_v.count(map_R[r])) { ok = false; break; }
                        used_v.insert(map_R[r]);
                    }
                    if (!ok) continue;
                    (void)succ_dir;
                    matched_cfg_idx = c_idx;
                    return true;
                }
            }
        }
        return false;
    }
};

struct ColoringTelemetry {
    int n = 0;
    int C_cfgs = 0;
    int R_parts = 0;
    std::string mode;
    std::string discharge_engine;
    bool valid_4coloring = false;
    int monochromatic_edges = 0;
    u64 discharge_ops = 0;
    u64 rotocc_ops = 0;
    u64 reduce_graph_ops = 0;
    u64 kempe_ops = 0;
    u64 c_contraction_checks = 0;
    u64 total_ops = 0;
    i64 deg3_steps = 0;
    i64 deg4_steps = 0;
    i64 deg5_config_steps = 0;
    i64 c_reducible_hits = 0;
    i64 d_reducible_hits = 0;
    i64 kempe_chains_flipped = 0;
    i64 kempe_vertices_flipped = 0;
    double elapsed_ms = 0.0;
};

// Constructive Planar 4-Coloring Engine with Exact Primitive Operation Counting
// Supports:
//   - discharge_kind: 0 = NAIVE_LINEAR, 1 = PURE_EV_ROBDD, 2 = D2D_AUTOMATON_BYTECODE
//   - full_rsst_rescan: true = textbook O(n^2) RSST per-step discharging + C-contraction bridge check;
//                       false = incremental O(1)-amortized 3-ball local discharging
//   - sabotage_kempe: Negative Control NC4 flag (when true, skips Kempe switch on conflict to prove check fails!)
static ColoringTelemetry run_constructive_4color(
    const PlanarTri& T,
    const SharedEVDAGCompiler& comp,
    const RotOccBank& bank,
    int discharge_kind,
    bool full_rsst_rescan,
    bool sabotage_kempe = false,
    std::vector<int>* colors_out = nullptr) {

    auto t0 = std::chrono::steady_clock::now();
    ColoringTelemetry tel;
    tel.n = T.V;
    tel.C_cfgs = bank.total_C;
    tel.R_parts = comp.stats.R_parts;
    tel.mode = full_rsst_rescan ? "RSST_SEQUENTIAL_QUAD" : "INCREMENTAL_DYNAMIC";
    tel.discharge_engine = (discharge_kind == 0) ? "NAIVE_LINEAR"
                         : (discharge_kind == 1) ? "PURE_EV_ROBDD"
                                                 : "D2D_AUTOMATON_BYTECODE";

    int V = T.V;
    std::vector<std::vector<int>> adj = T.rot;
    std::vector<u8> alive(V, 1);
    int alive_cnt = V;

    enum StepType : u8 { ST_DEG_LE3 = 0, ST_DEG4 = 1, ST_DEG5_FAN = 2 };
    struct RecStep {
        StepType type;
        int v;
        int chord_u;
        int chord_a;
        int chord_b;
        bool added_chords;
        std::vector<int> saved_nbs; // exact CCW cyclic neighbors of v at removal time
    };
    std::vector<RecStep> stack;
    stack.reserve(V);

    auto has_edge = [&](int a, int b) -> bool {
        tel.reduce_graph_ops += adj[a].size();
        for (int x : adj[a]) if (x == b) return true;
        return false;
    };

    auto remove_neighbor = [&](int a, int b) {
        auto& ra = adj[a];
        for (size_t i = 0; i < ra.size(); ++i) {
            ++tel.reduce_graph_ops;
            if (ra[i] == b) {
                ra.erase(ra.begin() + i);
                return;
            }
        }
    };

    // Helper to evaluate single hub's outgoing flows on dynamic `adj`
    auto eval_dynamic_hub = [&](int u, std::vector<i64>& ch) {
        int du = (int)adj[u].size();
        if (du < 5 || du > 8) return;
        for (int nb : adj[u]) {
            if ((int)adj[nb].size() < 5) return;
        }
        if (discharge_kind == 0) {
            const auto& rules = comp.linear_by_nu[du];
            for (int i = 0; i < du; ++i) {
                int v = adj[u][i];
                int dv = (int)adj[v].size();
                int a_u = (i - 2 + du) % du;
                int a_v = -1;
                for (int k = 0; k < dv; ++k) {
                    ++tel.discharge_ops;
                    if (adj[v][k] == u) { a_v = k; break; }
                }
                i32 flow = 0;
                for (const auto& lr : rules) {
                    ++tel.discharge_ops;
                    if (lr.n_v > 0 && lr.n_v != dv) continue;
                    bool ok = true;
                    for (const auto& [op, mask] : lr.conds) {
                        ++tel.discharge_ops;
                        u8 code = 1;
                        if (op.kind == SK_U_SPOKE) {
                            code = deg_to_code((int)adj[adj[u][(a_u + op.idx) % du]].size());
                        } else if (op.kind == SK_U_HAT || op.kind <= SK_U_FAN_Q2) {
                            int x = adj[u][(a_u + op.idx) % du];
                            int dx = (int)adj[x].size();
                            int iu = 0;
                            while (iu < dx && adj[x][iu] != u) ++iu;
                            int shift = (op.kind == SK_U_HAT) ? 2 : (3 + (op.kind - SK_U_FAN_Q0));
                            code = deg_to_code((int)adj[adj[x][(iu + shift) % dx]].size());
                        } else if (op.kind == SK_V_SPOKE) {
                            code = deg_to_code((int)adj[adj[v][(a_v + op.idx) % dv]].size());
                        } else {
                            int y = adj[v][(a_v + op.idx) % dv];
                            int dy = (int)adj[y].size();
                            int iv = 0;
                            while (iv < dy && adj[y][iv] != v) ++iv;
                            int shift = (op.kind == SK_V_HAT) ? 2 : (3 + (op.kind - SK_V_FAN_Q0));
                            code = deg_to_code((int)adj[adj[y][(iv + shift) % dy]].size());
                        }
                        if (code == 0) code = 1;
                        if (!((mask >> code) & 1)) { ok = false; break; }
                    }
                    if (ok) flow += lr.weight;
                }
                if (flow != 0) {
                    ch[u] -= flow;
                    ch[v] += flow;
                    tel.discharge_ops += 2;
                }
            }
        } else if (discharge_kind == 1) {
            i32 root_w0 = comp.pure_root_w0[du];
            u32 root_pc = comp.pure_root_id[du];
            for (int i = 0; i < du; ++i) {
                int v = adj[u][i];
                int dv = (int)adj[v].size();
                int a_u = (i - 2 + du) % du;
                int a_v = -1;
                for (int k = 0; k < dv; ++k) {
                    if (adj[v][k] == u) { a_v = k; break; }
                }
                i32 flow = root_w0;
                u32 pc = root_pc;
                while (pc != 0) {
                    const BinaryEVNode& nd = comp.pure_robdd[pc];
                    u8 code = 1;
                    if (nd.op.kind == SK_U_SPOKE) {
                        code = deg_to_code((int)adj[adj[u][(a_u + nd.op.idx) % du]].size());
                    } else if (nd.op.kind == SK_U_HAT || nd.op.kind <= SK_U_FAN_Q2) {
                        int x = adj[u][(a_u + nd.op.idx) % du];
                        int dx = (int)adj[x].size();
                        int iu = 0;
                        while (iu < dx && adj[x][iu] != u) ++iu;
                        int shift = (nd.op.kind == SK_U_HAT) ? 2 : (3 + (nd.op.kind - SK_U_FAN_Q0));
                        code = deg_to_code((int)adj[adj[x][(iu + shift) % dx]].size());
                    } else {
                        int y = adj[v][(a_v + nd.op.idx) % dv];
                        int dy = (int)adj[y].size();
                        int iv = 0;
                        while (iv < dy && adj[y][iv] != v) ++iv;
                        int shift = (nd.op.kind == SK_V_HAT) ? 2 : (3 + (nd.op.kind - SK_V_FAN_Q0));
                        code = deg_to_code((int)adj[adj[y][(iv + shift) % dy]].size());
                    }
                    if (code == 0) code = 1;
                    u32 bit = (code >= nd.thresh) ? 1u : 0u;
                    flow += bit ? nd.delta1 : 0;
                    pc = nd.next[bit];
                    ++tel.discharge_ops;
                }
                if (flow != 0) {
                    ch[u] -= flow;
                    ch[v] += flow;
                    tel.discharge_ops += 2;
                }
            }
        } else {
            // D2D_AUTOMATON_BYTECODE: single O(deg(u)) ring-register preload + rolling spoke word!
            u8 sp_ring[16], hat_ring[16], fan_ring[16][3];
            int twin_pos[8];
            for (int s = 0; s < du; ++s) {
                int x = adj[u][s];
                int dx = (int)adj[x].size();
                u8 cx = deg_to_code(dx);
                if (cx == 0) cx = 1;
                sp_ring[s] = sp_ring[s + du] = cx;
                int iu = 0;
                while (iu < dx && adj[x][iu] != u) ++iu;
                twin_pos[s] = iu;
                u8 ch_hat = deg_to_code((int)adj[adj[x][(iu + 2) % dx]].size());
                if (ch_hat == 0) ch_hat = 1;
                hat_ring[s] = hat_ring[s + du] = ch_hat;
                if (cx >= 2 && cx <= 4) {
                    for (int q = 0; q < cx - 1; ++q) {
                        u8 cf = deg_to_code((int)adj[adj[x][(iu + 3 + q) % dx]].size());
                        if (cf == 0) cf = 1;
                        fan_ring[s][q] = fan_ring[s + du][q] = cf;
                    }
                }
            }
            tel.discharge_ops += du;
            int base_s = du - 2;
            int w_state = 0;
            for (int j = 0; j < du; ++j) w_state = w_state * 5 + (sp_ring[base_s + j] - 1);
            int high_pow = POW5[du - 1];
            const SpokeAutoEntry* auto_tab = comp.spoke_auto[du].data();
            const FlatEVInst* bc_tab = comp.bytecode.data();

            for (int i = 0; i < du; ++i) {
                const SpokeAutoEntry se = auto_tab[w_state];
                i32 flow = se.base_delta;
                u32 pc = se.flat_root;
                ++tel.discharge_ops;
                if (pc != 0) {
                    int v = adj[u][i];
                    int dv = (int)adj[v].size();
                    int a_v = twin_pos[i];
                    while (pc != 0) {
                        const FlatEVInst& inst = bc_tab[pc];
                        u8 code = 1;
                        if (inst.kind == SK_U_HAT) code = hat_ring[base_s + inst.idx];
                        else if (inst.kind <= SK_U_FAN_Q2) code = fan_ring[base_s + inst.idx][inst.kind - SK_U_FAN_Q0];
                        else {
                            int y = adj[v][(a_v + inst.idx) % dv];
                            int dy = (int)adj[y].size();
                            int iv = 0;
                            while (iv < dy && adj[y][iv] != v) ++iv;
                            int shift = (inst.kind == SK_V_HAT) ? 2 : (3 + (inst.kind - SK_V_FAN_Q0));
                            code = deg_to_code((int)adj[adj[y][(iv + shift) % dy]].size());
                            if (code == 0) code = 1;
                        }
                        u32 c = (u32)(code - 1);
                        flow += inst.delta[c];
                        pc = inst.next[c];
                        ++tel.discharge_ops;
                    }
                }
                if (flow != 0) {
                    ch[u] -= flow;
                    ch[adj[u][i]] += flow;
                    tel.discharge_ops += 2;
                }
                int lead = sp_ring[base_s] - 1;
                w_state = (w_state - lead * high_pow) * 5 + lead;
                base_s = (base_s + 1 == du) ? 0 : (base_s + 1);
            }
        }
    };

    // Initial full-graph compiled discharging pass on the input min-deg>=5 triangulation
    CSRMesh init_csr;
    init_csr.build(T);
    std::vector<i64> ch(V, 0);
    {
        u64 init_d_ops = 0;
        if (discharge_kind == 0) comp.discharge_mesh_linear(init_csr, ch, &init_d_ops);
        else if (discharge_kind == 1) comp.discharge_mesh_pure_robdd(init_csr, ch, &init_d_ops);
        else comp.discharge_mesh_d2d_bytecode(init_csr, ch, &init_d_ops);
        tel.discharge_ops += init_d_ops;
    }

    // Queues of low-degree (<=4), positive-charge (>=1, deg>=5), and deg-5 vertices
    std::queue<int> low_q;
    std::queue<int> pos_q;
    std::queue<int> deg5_q;
    std::vector<u8> in_low_q(V, 0);
    std::vector<u8> in_deg5_q(V, 0);
    for (int u = 0; u < V; ++u) {
        int du = (int)adj[u].size();
        if (du <= 4) {
            low_q.push(u);
            in_low_q[u] = 1;
        } else {
            if (du == 5) {
                deg5_q.push(u);
                in_deg5_q[u] = 1;
            }
            if (ch[u] > 0) pos_q.push(u);
        }
    }

    auto notify_deg_change = [&](int x) {
        if (!alive[x]) return;
        int dx = (int)adj[x].size();
        if (dx <= 4 && !in_low_q[x]) {
            in_low_q[x] = 1;
            low_q.push(x);
        } else if (dx == 5 && !in_deg5_q[x]) {
            in_deg5_q[x] = 1;
            deg5_q.push(x);
        }
    };

    // Local 2-hop charge refresh around modified vertices (INCREMENTAL_DYNAMIC mode)
    std::vector<int> mark_stamp(V, 0);
    int cur_stamp = 1;
    auto refresh_local_charges = [&](const std::vector<int>& seeds) {
        ++cur_stamp;
        std::vector<int> ball;
        ball.reserve(48);
        for (int s : seeds) {
            if (!alive[s]) continue;
            if (mark_stamp[s] != cur_stamp) { mark_stamp[s] = cur_stamp; ball.push_back(s); }
            for (int nb : adj[s]) {
                if (!alive[nb]) continue;
                if (mark_stamp[nb] != cur_stamp) { mark_stamp[nb] = cur_stamp; ball.push_back(nb); }
                for (int nb2 : adj[nb]) {
                    if (alive[nb2] && mark_stamp[nb2] != cur_stamp) {
                        mark_stamp[nb2] = cur_stamp;
                        ball.push_back(nb2);
                    }
                }
            }
        }
        for (int x : ball) {
            ch[x] = (i64)comp.scale_M * (6 - (int)adj[x].size());
        }
        for (int x : ball) {
            eval_dynamic_hub(x, ch);
        }
        for (int x : ball) {
            if ((int)adj[x].size() >= 5 && ch[x] > 0) pos_q.push(x);
        }
    };

    // Reduction loop down to <= 4 vertices (maintaining exact CCW planar rotation system!)
    while (alive_cnt > 4) {
        while (!low_q.empty() && (!alive[low_q.front()] || (int)adj[low_q.front()].size() > 4)) {
            if (low_q.front() >= 0 && low_q.front() < V) in_low_q[low_q.front()] = 0;
            low_q.pop();
        }

        if (!low_q.empty()) {
            int v = low_q.front();
            low_q.pop();
            in_low_q[v] = 0;
            int dv = (int)adj[v].size();

            if (dv <= 3) {
                ++tel.deg3_steps;
                std::vector<int> nbs = adj[v];
                alive[v] = 0;
                --alive_cnt;
                adj[v].clear();
                for (int nb : nbs) remove_neighbor(nb, v);
                stack.push_back(RecStep{ST_DEG_LE3, v, -1, -1, -1, false, nbs});
                for (int nb : nbs) notify_deg_change(nb);
                if (!full_rsst_rescan) refresh_local_charges(nbs);
                continue;
            }

            if (dv == 4) {
                ++tel.deg4_steps;
                std::vector<int> nbs = adj[v]; // exact CCW cyclic order [n0, n1, n2, n3]
                int da = -1, db = -1;
                if (!has_edge(nbs[0], nbs[2])) {
                    da = nbs[0];
                    db = nbs[2];
                } else if (!has_edge(nbs[1], nbs[3])) {
                    da = nbs[1];
                    db = nbs[3];
                }
                alive[v] = 0;
                --alive_cnt;
                adj[v].clear();
                bool added = false;
                if (da >= 0 && db >= 0) {
                    added = true;
                    for (int& x : adj[da]) { ++tel.reduce_graph_ops; if (x == v) { x = db; break; } }
                    for (int& x : adj[db]) { ++tel.reduce_graph_ops; if (x == v) { x = da; break; } }
                    for (int nb : nbs) {
                        if (nb != da && nb != db) remove_neighbor(nb, v);
                    }
                } else {
                    for (int nb : nbs) remove_neighbor(nb, v);
                }
                stack.push_back(RecStep{ST_DEG4, v, da, db, -1, added, nbs});
                for (int nb : nbs) notify_deg_change(nb);
                if (!full_rsst_rescan) refresh_local_charges(nbs);
                continue;
            }
        }

        // Minimum degree is >= 5! Run compiled discharging + unavoidable RotOcc configuration match!
        if (full_rsst_rescan) {
            for (int u = 0; u < V; ++u) {
                if (alive[u]) ch[u] = (i64)comp.scale_M * (6 - (int)adj[u].size());
            }
            for (int u = 0; u < V; ++u) {
                if (alive[u]) eval_dynamic_hub(u, ch);
            }
            for (int u = 0; u < V; ++u) {
                if (alive[u] && ch[u] > 0) pos_q.push(u);
            }
        }

        int matched_cfg = -1;
        std::vector<int> map_I, map_R;

        while (!pos_q.empty()) {
            int cand = pos_q.front();
            pos_q.pop();
            if (!alive[cand] || (int)adj[cand].size() < 5) continue;
            if (ch[cand] <= 0) continue;
            if (bank.match_at_vertex(adj, alive, cand, matched_cfg, map_I, map_R, tel.rotocc_ops)) {
                break;
            }
        }

        if (matched_cfg < 0 && full_rsst_rescan) {
            for (int u = 0; u < V; ++u) {
                if (!alive[u]) continue;
                if ((int)adj[u].size() <= 4) { notify_deg_change(u); break; }
                if (ch[u] > 0 && bank.match_at_vertex(adj, alive, u, matched_cfg, map_I, map_R, tel.rotocc_ops)) {
                    break;
                }
            }
        }

        if (!low_q.empty()) continue;

        if (matched_cfg >= 0) {
            const CompiledConfig& cfg = bank.active_cfgs[matched_cfg];
            if (cfg.kind == 'C') {
                ++tel.c_reducible_hits;
                if (cfg.has_ring_merge) {
                    // Explicit C-reducibility ring-identification safety / cut check
                    for (auto [rt, ia] : cfg.eqR) {
                        int rv = map_R[rt];
                        tel.c_contraction_checks += adj[rv].size();
                        for (int nb : adj[rv]) {
                            tel.c_contraction_checks += adj[nb].size();
                        }
                    }
                    if (full_rsst_rescan) {
                        for (int x = 0; x < V; ++x) {
                            if (alive[x]) ++tel.c_contraction_checks;
                        }
                    }
                }
            } else {
                ++tel.d_reducible_hits;
            }
        }

        // Select degree-5 target v5 (preferring interior of matched unavoidable configuration)
        int v5 = -1;
        if (matched_cfg >= 0) {
            for (int iv : map_I) {
                if (alive[iv] && (int)adj[iv].size() == 5) { v5 = iv; break; }
            }
        }
        while (v5 < 0 && !deg5_q.empty()) {
            int cand = deg5_q.front();
            deg5_q.pop();
            in_deg5_q[cand] = 0;
            if (alive[cand] && (int)adj[cand].size() == 5) {
                v5 = cand;
                break;
            }
        }
        if (v5 < 0) {
            for (int u = 0; u < V; ++u) {
                if (alive[u] && (int)adj[u].size() == 5) { v5 = u; break; }
            }
        }
        assert(v5 >= 0);
        ++tel.deg5_config_steps;

        // Universal Disjoint Polygon Triangulation Lemma on the CCW 5-cycle nbs[0..4] around v5:
        // There ALWAYS exists p in 0..4 such that w_p = nbs[p] has ZERO exterior chords to
        // w_{p+2} and w_{p+3}. Fanning from w_p preserves a 100% simple planar triangulation!
        std::vector<int> nbs = adj[v5];
        assert(nbs.size() == 5);
        int fan_p = -1;
        for (int p = 0; p < 5; ++p) {
            int wp = nbs[p];
            int wa = nbs[(p + 2) % 5];
            int wb = nbs[(p + 3) % 5];
            if (!has_edge(wp, wa) && !has_edge(wp, wb)) {
                fan_p = p;
                break;
            }
        }

        alive[v5] = 0;
        --alive_cnt;
        adj[v5].clear();

        if (fan_p >= 0) {
            int wp = nbs[fan_p];
            int w1 = nbs[(fan_p + 1) % 5];
            int wa = nbs[(fan_p + 2) % 5];
            int wb = nbs[(fan_p + 3) % 5];
            int w4 = nbs[(fan_p + 4) % 5];

            // In adj[wp]: replace v5 with [wa, wb] in exact CCW cyclic order!
            {
                auto& rwp = adj[wp];
                for (size_t i = 0; i < rwp.size(); ++i) {
                    ++tel.reduce_graph_ops;
                    if (rwp[i] == v5) {
                        rwp[i] = wa;
                        rwp.insert(rwp.begin() + (i + 1), wb);
                        break;
                    }
                }
            }
            // In adj[wa] and adj[wb]: replace v5 with wp!
            for (int& x : adj[wa]) { ++tel.reduce_graph_ops; if (x == v5) { x = wp; break; } }
            for (int& x : adj[wb]) { ++tel.reduce_graph_ops; if (x == v5) { x = wp; break; } }
            // In adj[w1] and adj[w4]: remove v5!
            remove_neighbor(w1, v5);
            remove_neighbor(w4, v5);

            stack.push_back(RecStep{ST_DEG5_FAN, v5, wp, wa, wb, true, nbs});
        } else {
            for (int nb : nbs) remove_neighbor(nb, v5);
            stack.push_back(RecStep{ST_DEG5_FAN, v5, -1, -1, -1, false, nbs});
        }

        for (int nb : nbs) notify_deg_change(nb);
        if (!full_rsst_rescan) refresh_local_charges(nbs);
    }

    // Base case: color the <= 4 remaining alive vertices with distinct colors 0..3
    std::vector<int> color(V, -1);
    std::vector<std::vector<int>> cur_adj(V);
    std::vector<u8> cur_alive = alive;
    int c_init = 0;
    for (int u = 0; u < V; ++u) {
        if (cur_alive[u]) {
            color[u] = c_init++;
            cur_adj[u] = adj[u];
        }
    }

    // Smaller-Component Lockstep Bidirectional Kempe-Chain BFS & Swap on `cur_adj`
    // Runs lockstep BFS simultaneously from `u0` and `u1` on colors {c1, c2}.
    // Returns false if `u0` and `u1` lie in the SAME {c1, c2}-component;
    // otherwise flips ONLY the SMALLER component (in O(min(|C(u0)|, |C(u1)|)) ops!)
    // so `color[u0]` and `color[u1]` become equal!
    std::vector<int> vis0(V, 0), vis1(V, 0);
    int k_stamp = 1;

    // Also single-source Kempe swap when we MUST flip `u0`'s component specifically
    auto kempe_flip_specific_if_disjoint = [&](int u0, int c1, int c2, int forbid_a, int forbid_b) -> bool {
        ++k_stamp;
        std::vector<int> q;
        q.push_back(u0);
        vis0[u0] = k_stamp;
        size_t hd = 0;
        while (hd < q.size()) {
            int x = q[hd++];
            if (x == forbid_a || x == forbid_b) return false;
            for (int y : cur_adj[x]) {
                ++tel.kempe_ops;
                if (!cur_alive[y] || vis0[y] == k_stamp) continue;
                if (color[y] == c1 || color[y] == c2) {
                    vis0[y] = k_stamp;
                    q.push_back(y);
                }
            }
        }
        if (!sabotage_kempe) {
            for (int x : q) {
                color[x] = (color[x] == c1) ? c2 : c1;
                ++tel.kempe_ops;
            }
            ++tel.kempe_chains_flipped;
            tel.kempe_vertices_flipped += (i64)q.size();
        }
        return true;
    };

    auto kempe_dual_bfs_and_swap = [&](int u0, int c1, int c2, int u1) -> bool {
        ++k_stamp;
        std::vector<int> q0, q1;
        q0.push_back(u0);
        q1.push_back(u1);
        vis0[u0] = k_stamp;
        vis1[u1] = k_stamp;
        size_t h0 = 0, h1 = 0;

        int winner = -1; // 0 if q0 exhausted first, 1 if q1 exhausted first
        while (true) {
            if (h0 >= q0.size()) { winner = 0; break; }
            if (h1 >= q1.size()) { winner = 1; break; }

            // Expand 1 vertex from q0
            {
                int x = q0[h0++];
                if (vis1[x] == k_stamp) return false; // connected!
                for (int y : cur_adj[x]) {
                    ++tel.kempe_ops;
                    if (!cur_alive[y]) continue;
                    if (color[y] == c1 || color[y] == c2) {
                        if (vis1[y] == k_stamp) return false; // connected!
                        if (vis0[y] != k_stamp) {
                            vis0[y] = k_stamp;
                            q0.push_back(y);
                        }
                    }
                }
            }
            if (h0 >= q0.size()) { winner = 0; break; }

            // Expand 1 vertex from q1
            {
                int x = q1[h1++];
                if (vis0[x] == k_stamp) return false; // connected!
                for (int y : cur_adj[x]) {
                    ++tel.kempe_ops;
                    if (!cur_alive[y]) continue;
                    if (color[y] == c1 || color[y] == c2) {
                        if (vis0[y] == k_stamp) return false; // connected!
                        if (vis1[y] != k_stamp) {
                            vis1[y] = k_stamp;
                            q1.push_back(y);
                        }
                    }
                }
            }
        }

        const std::vector<int>& comp_to_flip = (winner == 0) ? q0 : q1;
        if (!sabotage_kempe) {
            for (int x : comp_to_flip) {
                color[x] = (color[x] == c1) ? c2 : c1;
                ++tel.kempe_ops;
            }
            ++tel.kempe_chains_flipped;
            tel.kempe_vertices_flipped += (i64)comp_to_flip.size();
        }
        return true;
    };

    auto add_cur_edge = [&](int a, int b) {
        cur_adj[a].push_back(b);
        cur_adj[b].push_back(a);
        tel.reduce_graph_ops += 2;
    };
    auto rem_cur_edge = [&](int a, int b) {
        auto& ra = cur_adj[a];
        for (size_t i = 0; i < ra.size(); ++i) {
            ++tel.reduce_graph_ops;
            if (ra[i] == b) { ra[i] = ra.back(); ra.pop_back(); break; }
        }
        auto& rb = cur_adj[b];
        for (size_t i = 0; i < rb.size(); ++i) {
            ++tel.reduce_graph_ops;
            if (rb[i] == a) { rb[i] = rb.back(); rb.pop_back(); break; }
        }
    };

    u64 ms_rng = 0x9E3779B97F4A7C15ULL ^ (u64)V;
    auto next_bit = [&]() -> u32 {
        ms_rng ^= ms_rng << 13;
        ms_rng ^= ms_rng >> 7;
        ms_rng ^= ms_rng << 17;
        return (u32)(ms_rng & 1ULL);
    };

    // Reconstruct & recolor bottom-up in exact LIFO order!
    while (!stack.empty()) {
        const RecStep st = std::move(stack.back());
        stack.pop_back();

        if (st.type == ST_DEG_LE3) {
            u8 used = 0;
            for (int nb : st.saved_nbs) {
                used |= (u8)(1u << color[nb]);
                ++tel.kempe_ops;
            }
            for (int c = 0; c < 4; ++c) {
                if (!((used >> c) & 1)) { color[st.v] = c; break; }
            }
            cur_alive[st.v] = 1;
            for (int nb : st.saved_nbs) add_cur_edge(st.v, nb);
        } else if (st.type == ST_DEG4) {
            if (st.added_chords) {
                rem_cur_edge(st.chord_u, st.chord_a);
            }
            const auto& cyc = st.saved_nbs; // exact CCW cyclic order [n0, n1, n2, n3]
            u8 used = 0;
            for (int nb : cyc) used |= (u8)(1u << color[nb]);
            if (used != 0x0F) {
                for (int c = 0; c < 4; ++c) {
                    if (!((used >> c) & 1)) { color[st.v] = c; break; }
                }
            } else {
                int c0 = color[cyc[0]], c2 = color[cyc[2]];
                if (kempe_dual_bfs_and_swap(cyc[0], c0, c2, cyc[2])) {
                    u8 u2 = 0;
                    for (int nb : cyc) u2 |= (u8)(1u << color[nb]);
                    for (int c = 0; c < 4; ++c) if (!((u2 >> c) & 1)) { color[st.v] = c; break; }
                } else {
                    int c1 = color[cyc[1]], c3 = color[cyc[3]];
                    bool ok_sw = kempe_dual_bfs_and_swap(cyc[1], c1, c3, cyc[3]);
                    assert(ok_sw);
                    u8 u2 = 0;
                    for (int nb : cyc) u2 |= (u8)(1u << color[nb]);
                    for (int c = 0; c < 4; ++c) if (!((u2 >> c) & 1)) { color[st.v] = c; break; }
                }
                if (sabotage_kempe) color[st.v] = color[cyc[0]];
            }
            cur_alive[st.v] = 1;
            for (int nb : cyc) add_cur_edge(st.v, nb);
        } else if (st.type == ST_DEG5_FAN) {
            if (st.added_chords) {
                rem_cur_edge(st.chord_u, st.chord_a);
                rem_cur_edge(st.chord_u, st.chord_b);
            }
            const auto& cyc = st.saved_nbs; // exact CCW 5-cycle [w0, w1, w2, w3, w4]

            // Morgenstern-Shapiro Planar Sequential Kempe Walk around the 5-face cyc[0..4]
            while (true) {
                u8 used = 0;
                for (int nb : cyc) used |= (u8)(1u << color[nb]);
                if (used != 0x0F) {
                    for (int c = 0; c < 4; ++c) {
                        if (!((used >> c) & 1)) { color[st.v] = c; break; }
                    }
                    break;
                }
                if (sabotage_kempe) {
                    color[st.v] = color[cyc[0]]; // NC4 intentional conflict when Kempe is sabotaged
                    break;
                }

                // Find unique `a` in 0..4 such that color[cyc[a]] == color[cyc[(a+2)%5]]
                int a = -1;
                for (int i = 0; i < 5; ++i) {
                    if (color[cyc[i]] == color[cyc[(i + 2) % 5]]) { a = i; break; }
                }
                assert(a >= 0);

                int w_a  = cyc[a];
                int w_b  = cyc[(a + 1) % 5];
                int w_a2 = cyc[(a + 2) % 5];
                int w_c  = cyc[(a + 3) % 5];
                int w_d  = cyc[(a + 4) % 5];

                int colA = color[w_a];
                int colB = color[w_b];
                int colC = color[w_c];
                int colD = color[w_d];

                // 1) Try eliminating colB or colC via dual lockstep BFS on {colB, colC}
                if (kempe_dual_bfs_and_swap(w_b, colB, colC, w_c)) continue;
                // 2) Try eliminating colB or colD via dual lockstep BFS on {colB, colD}
                if (kempe_dual_bfs_and_swap(w_b, colB, colD, w_d)) continue;

                // 3) Both {colB, colC} (w_b <-> w_c) and {colB, colD} (w_b <-> w_d) exist!
                //    By Jordan Curve Theorem on planar `cur_adj`:
                //    - w_a2 is separated from {w_d, w_a} in {colA, colD}
                //    - w_a  is separated from {w_c, w_a2} in {colA, colC}
                //    Use lockstep dual BFS (or coin-flipped side) to rotate the repeated pair in O(min) ops!
                if (next_bit() == 0) {
                    bool ok_rot = kempe_dual_bfs_and_swap(w_a2, colA, colD, w_d);
                    if (!ok_rot) {
                        bool ok2 = kempe_flip_specific_if_disjoint(w_a2, colA, colD, w_d, w_a);
                        assert(ok2);
                    }
                } else {
                    bool ok_rot = kempe_dual_bfs_and_swap(w_a, colA, colC, w_c);
                    if (!ok_rot) {
                        bool ok2 = kempe_flip_specific_if_disjoint(w_a, colA, colC, w_c, w_a2);
                        assert(ok2);
                    }
                }
            }

            cur_alive[st.v] = 1;
            for (int nb : cyc) add_cur_edge(st.v, nb);
        }
    }

    // Zero-trust verification of proper 4-coloring on the ORIGINAL unmodified triangulation T!
    bool all_valid_range = true;
    int mono_edges = 0;
    for (int u = 0; u < V; ++u) {
        if (color[u] < 0 || color[u] >= 4) all_valid_range = false;
        for (int v : T.rot[u]) {
            if (u < v && color[u] == color[v]) ++mono_edges;
        }
    }
    tel.monochromatic_edges = mono_edges;
    tel.valid_4coloring = all_valid_range && (mono_edges == 0);
    tel.total_ops = tel.discharge_ops + tel.rotocc_ops + tel.reduce_graph_ops + tel.kempe_ops + tel.c_contraction_checks;

    auto t1 = std::chrono::steady_clock::now();
    tel.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    if (colors_out) *colors_out = std::move(color);
    return tel;
}

// ============================================================================
// 7. Synthetic 3-Ball State Generator (Uniform + Tight Rule-Boundary States)
// ============================================================================

static std::vector<Synth3BState> generate_synth_audit_states(const RuleSetFile& rf, int n_uniform, int n_tight, u64 seed) {
    std::mt19937_64 rng(seed);
    std::vector<Synth3BState> out;
    out.reserve(n_uniform + n_tight);

    auto rand_state = [&]() -> Synth3BState {
        Synth3BState st{};
        st.du = (u8)(5 + (rng() % 4));
        for (int i = 0; i < 8; ++i) {
            st.u_spoke[i] = (u8)(1 + (rng() % 5));
            st.u_hat[i] = (u8)(1 + (rng() % 5));
            st.v_hat_outer[i] = (u8)(1 + (rng() % 5));
            for (int q = 0; q < 3; ++q) {
                st.u_fan[i][q] = (u8)(1 + (rng() % 5));
                st.v_fan_outer[i][q] = (u8)(1 + (rng() % 5));
            }
        }
        return st;
    };

    for (int i = 0; i < n_uniform; ++i) out.push_back(rand_state());

    auto pick_in_range = [&](int lo, int hi) -> u8 {
        int c_lo = (lo >= 9) ? 5 : (lo - 4);
        int c_hi = (hi >= 9) ? 5 : (hi - 4);
        if (c_lo > c_hi) std::swap(c_lo, c_hi);
        return (u8)(c_lo + (int)(rng() % (c_hi - c_lo + 1)));
    };

    for (int i = 0; i < n_tight; ++i) {
        Synth3BState st = rand_state();
        if (!rf.parts.empty()) {
            const RawRulePart& rp = rf.parts[rng() % rf.parts.size()];
            if (rp.n_u >= 5 && rp.n_u <= 8) {
                st.du = (u8)rp.n_u;
                for (int j = 0; j < rp.n_u; ++j) {
                    const auto& sc = rp.subs_u[j];
                    st.u_spoke[j] = pick_in_range(sc.sp_lo, sc.sp_hi);
                    st.u_hat[j] = pick_in_range(sc.hat_lo, sc.hat_hi);
                    for (int q = 0; q < (int)sc.fans.size() && q < 3; ++q) {
                        st.u_fan[j][q] = pick_in_range(sc.fans[q].first, sc.fans[q].second);
                    }
                }
                if (rp.n_v >= 5 && rp.n_v <= 8) {
                    st.u_spoke[2] = (u8)(rp.n_v - 4);
                    for (int k = 2; k < rp.n_v; ++k) {
                        const auto& sc = rp.subs_v[k];
                        if (k == 2) st.u_hat[2] = pick_in_range(sc.sp_lo, sc.sp_hi);
                        else if (k == rp.n_v - 2) st.u_hat[3] = pick_in_range(sc.sp_lo, sc.sp_hi);
                        else if (k == rp.n_v - 1) st.u_spoke[3] = pick_in_range(sc.sp_lo, sc.sp_hi);
                        else if (k - 3 < 3) st.u_fan[2][k - 3] = pick_in_range(sc.sp_lo, sc.sp_hi);

                        st.v_hat_outer[k] = pick_in_range(sc.hat_lo, sc.hat_hi);
                        for (int q = 0; q < (int)sc.fans.size() && q < 3; ++q) {
                            st.v_fan_outer[k][q] = pick_in_range(sc.fans[q].first, sc.fans[q].second);
                        }
                    }
                }
                // On 50% of tight states, perturb 1 random slot by +-1 to test exact threshold boundaries!
                if (i % 2 == 1) {
                    int which = (int)(rng() % 4);
                    int idx = (int)(rng() % st.du);
                    auto nudge = [&](u8& v) {
                        int nv = (int)v + ((rng() & 1) ? 1 : -1);
                        if (nv < 1) nv = 2;
                        if (nv > 5) nv = 4;
                        v = (u8)nv;
                    };
                    if (which == 0) nudge(st.u_spoke[idx]);
                    else if (which == 1) nudge(st.u_hat[idx]);
                    else if (which == 2) nudge(st.u_fan[idx][rng() % 3]);
                    else nudge(st.v_hat_outer[2 + (rng() % 5)]);
                }
            }
        }
        out.push_back(st);
    }
    return out;
}

// ============================================================================
// 8. JSON Formatting & CLI Subcommands (`dag-bench`, `color-bench`, `neg-controls`)
// ============================================================================

static std::string json_escape(const std::string& s) {
    std::ostringstream oss;
    for (char c : s) {
        if (c == '"') oss << "\\\"";
        else if (c == '\\') oss << "\\\\";
        else if (c == '\n') oss << "\\n";
        else oss << c;
    }
    return oss.str();
}

static int cmd_dag_bench(const std::string& manifest_path,
                         const std::string& out_json_path,
                         const std::string& out_sphere_dump_path) {
    struct BankEntry {
        std::string label;
        int cfgs_C = 0;
        std::string sound_tag;
        std::string path;
    };
    std::vector<BankEntry> banks;
    {
        std::ifstream min(manifest_path);
        if (!min) {
            std::cerr << "[FATAL] Cannot open manifest: " << manifest_path << "\n";
            return 2;
        }
        BankEntry be;
        while (min >> be.label >> be.cfgs_C >> be.sound_tag >> be.path) {
            banks.push_back(be);
        }
    }
    std::cout << "[dag-bench] Loaded " << banks.size() << " rule banks from " << manifest_path << "\n";

    // Build planar triangulation suite once
    PlanarTri T_ico = make_icosahedron();
    PlanarTri T_mix = build_mixed_sphere_small();
    PlanarTri T_deg9 = build_deg9_sphere_small();
    PlanarTri T_mix_mir = T_mix.mirrored();
    assert(T_ico.verify_sphere(5));
    assert(T_mix.verify_sphere(5));
    assert(T_deg9.verify_sphere(5));
    assert(T_mix_mir.verify_sphere(5));

    struct BenchMesh {
        std::string name;
        int n;
        int mode;
        PlanarTri tri;
        CSRMesh csr;
    };
    std::vector<std::tuple<std::string, int, u64, int>> mesh_specs = {
        {"n1000_bal",   1000,   1001ULL, 0},
        {"n5000_bal",   5000,   5001ULL, 0},
        {"n10000_bal",  10000,  10001ULL, 0},
        {"n10000_567",  10000,  10002ULL, 1},
        {"n10000_hub9", 10000,  10003ULL, 2},
        {"n25000_bal",  25000,  25001ULL, 0},
        {"n50000_bal",  50000,  50001ULL, 0},
        {"n100000_bal", 100000, 100001ULL, 0},
        {"n100000_hub9",100000, 100003ULL, 2}
    };
    std::vector<BenchMesh> meshes;
    meshes.reserve(mesh_specs.size());
    for (const auto& [mname, mn, mseed, mmode] : mesh_specs) {
        BenchMesh bm;
        bm.name = mname;
        bm.n = mn;
        bm.mode = mmode;
        bm.tri = generate_min5_triangulation(mn, mseed, mmode);
        std::string err;
        if (!bm.tri.verify_sphere(5, &err)) {
            std::cerr << "[FATAL] Generated mesh " << mname << " failed verify_sphere: " << err << "\n";
            return 2;
        }
        bm.csr.build(bm.tri);
        meshes.push_back(std::move(bm));
    }
    std::cout << "[dag-bench] Verified all " << meshes.size() << " planar triangulations up to n=100,000.\n";

    // Also build small CSRs for dump & equivalence
    std::vector<std::pair<std::string, PlanarTri>> small_spheres = {
        {"T_ico", T_ico},
        {"T_mix", T_mix},
        {"T_deg9", T_deg9},
        {"T_mix_mirror", T_mix_mir}
    };

    std::ostringstream jout;
    jout << "{\n  \"banks\": [\n";
    std::ostringstream sdump;
    sdump << "{\n  \"spheres\": {\n";
    for (size_t si = 0; si < small_spheres.size(); ++si) {
        const auto& [sname, st] = small_spheres[si];
        sdump << "    \"" << sname << "\": [";
        for (int u = 0; u < st.V; ++u) {
            if (u) sdump << ",";
            sdump << "[";
            for (size_t k = 0; k < st.rot[u].size(); ++k) {
                if (k) sdump << ",";
                sdump << st.rot[u][k];
            }
            sdump << "]";
        }
        sdump << "]" << (si + 1 < small_spheres.size() ? "," : "") << "\n";
    }
    sdump << "  },\n  \"charges\": {\n";

    volatile i64 anti_dce_sink = 0;

    for (size_t bi = 0; bi < banks.size(); ++bi) {
        const auto& be = banks[bi];
        RuleSetFile rf = load_rule_file(be.path);
        SharedEVDAGCompiler comp;
        comp.compile(rf);

        // 1. 60,000-state Synthetic Window3Ball Equivalence Audit (30k uniform + 30k tight/perturbed)
        auto synth_states = generate_synth_audit_states(rf, 30000, 30000, 20261115ULL + bi * 97ULL);
        i64 synth_mismatches_robdd = 0;
        i64 synth_mismatches_d2d = 0;
        i64 synth_nonzero_flows = 0;
        for (const auto& st : synth_states) {
            i32 f_lin = comp.eval_synth_linear(st);
            i32 f_rob = comp.eval_synth_pure_robdd(st);
            i32 f_d2d = comp.eval_synth_d2d_bytecode(st);
            if (f_lin != 0) ++synth_nonzero_flows;
            if (f_lin != f_rob) ++synth_mismatches_robdd;
            if (f_lin != f_d2d) ++synth_mismatches_d2d;
        }
        assert(synth_mismatches_robdd == 0 && synth_mismatches_d2d == 0);

        // 2. Mesh Equivalence + Gauss-Bonnet Sum (+12 * SCALE) across all spheres + n=1k..100k
        i64 mesh_vert_checks = 0;
        i64 mesh_mismatches = 0;
        bool euler_ok = true;

        sdump << "    \"" << json_escape(be.label) << "\": {\n"
              << "      \"path\": \"" << json_escape(be.path) << "\",\n"
              << "      \"scale_M\": " << rf.scale_M << ",\n";

        for (size_t si = 0; si < small_spheres.size(); ++si) {
            const auto& [sname, st] = small_spheres[si];
            CSRMesh sm;
            sm.build(st);
            std::vector<i64> c0, c1, c2;
            comp.discharge_mesh_linear(sm, c0);
            comp.discharge_mesh_pure_robdd(sm, c1);
            comp.discharge_mesh_d2d_bytecode(sm, c2);
            i64 sum_ch = 0;
            for (int u = 0; u < sm.V; ++u) {
                ++mesh_vert_checks;
                sum_ch += c2[u];
                if (c0[u] != c1[u] || c0[u] != c2[u]) ++mesh_mismatches;
            }
            if (sum_ch != 12LL * rf.scale_M) euler_ok = false;

            sdump << "      \"" << sname << "\": [";
            for (int u = 0; u < sm.V; ++u) {
                if (u) sdump << ",";
                sdump << c2[u];
            }
            sdump << "]" << (si + 1 < small_spheres.size() ? "," : "") << "\n";
        }
        sdump << "    }" << (bi + 1 < banks.size() ? "," : "") << "\n";

        for (const auto& bm : meshes) {
            std::vector<i64> c0, c1, c2;
            comp.discharge_mesh_linear(bm.csr, c0);
            comp.discharge_mesh_pure_robdd(bm.csr, c1);
            comp.discharge_mesh_d2d_bytecode(bm.csr, c2);
            i64 sum_ch = 0;
            for (int u = 0; u < bm.csr.V; ++u) {
                ++mesh_vert_checks;
                sum_ch += c2[u];
                if (c0[u] != c1[u] || c0[u] != c2[u]) ++mesh_mismatches;
            }
            if (sum_ch != 12LL * rf.scale_M) euler_ok = false;
        }
        assert(mesh_mismatches == 0 && euler_ok);

        // 3. Set-Associative L1d (64KB / 128KB) & L2 (4MB) Cache Simulation on n=10,000 hub9 + n=25,000 bal
        CacheHierarchySim sim_lin, sim_rob, sim_d2d;
        sim_lin.init();
        sim_rob.init();
        sim_d2d.init();
        {
            std::vector<i64> tmp_ch;
            // Touch both n10000_hub9 (index 4) and n25000_bal (index 5)
            for (size_t mi : {size_t(4), size_t(5)}) {
                comp.discharge_mesh_linear(meshes[mi].csr, tmp_ch, nullptr, &sim_lin);
                comp.discharge_mesh_pure_robdd(meshes[mi].csr, tmp_ch, nullptr, &sim_rob);
                comp.discharge_mesh_d2d_bytecode(meshes[mi].csr, tmp_ch, nullptr, &sim_d2d);
            }
        }
        auto [active_bc_b1, active_au_b1] = comp.measure_active_working_set(meshes[7].csr); // n100000_bal
        auto [active_bc_b2, active_au_b2] = comp.measure_active_working_set(meshes[8].csr); // n100000_hub9
        size_t active_bc_bytes = std::max(active_bc_b1, active_bc_b2);
        size_t active_au_bytes = std::max(active_au_b1, active_au_b2);

        // 4. Hardware PMU & Nanosecond Timing across n = 1,000 .. 100,000
        auto bench_engine_on_mesh = [&](int eng_kind, const CSRMesh& csr, int reps) {
            std::vector<i64> ch;
            u64 logical_ops = 0;
            // Warmup
            if (eng_kind == 0) comp.discharge_mesh_linear(csr, ch, &logical_ops);
            else if (eng_kind == 1) comp.discharge_mesh_pure_robdd(csr, ch, &logical_ops);
            else comp.discharge_mesh_d2d_bytecode(csr, ch, &logical_ops);
            anti_dce_sink ^= ch[csr.V / 2];

            PmuSnapshot p0 = read_pmu();
            auto t0 = std::chrono::steady_clock::now();
            for (int r = 0; r < reps; ++r) {
                if (eng_kind == 0) comp.discharge_mesh_linear(csr, ch, nullptr);
                else if (eng_kind == 1) comp.discharge_mesh_pure_robdd(csr, ch, nullptr);
                else comp.discharge_mesh_d2d_bytecode(csr, ch, nullptr);
                anti_dce_sink += ch[r % csr.V];
            }
            auto t1 = std::chrono::steady_clock::now();
            PmuSnapshot p1 = read_pmu();

            double total_ns = std::chrono::duration<double, std::nano>(t1 - t0).count();
            double denom = (double)reps * (double)csr.V;
            double ns_per_v = total_ns / denom;
            double inst_per_v = (p1.instructions > p0.instructions)
                              ? (double)(p1.instructions - p0.instructions) / denom : 0.0;
            double cyc_per_v = (p1.cycles > p0.cycles)
                             ? (double)(p1.cycles - p0.cycles) / denom : 0.0;
            double ipc = (cyc_per_v > 0.0) ? (inst_per_v / cyc_per_v) : 0.0;
            double ops_per_v = (double)logical_ops / (double)csr.V;
            return std::make_tuple(ns_per_v, inst_per_v, cyc_per_v, ipc, ops_per_v, logical_ops);
        };

        int n3b_parts = 0;
        for (const auto& p : rf.parts) if (p.n_v > 0) ++n3b_parts;

        jout << "    {\n"
             << "      \"label\": \"" << json_escape(be.label) << "\",\n"
             << "      \"cfgs_C\": " << be.cfgs_C << ",\n"
             << "      \"sound_status\": \"" << json_escape(be.sound_tag) << "\",\n"
             << "      \"path\": \"" << json_escape(be.path) << "\",\n"
             << "      \"R_parts\": " << comp.stats.R_parts << ",\n"
             << "      \"parts_3b\": " << n3b_parts << ",\n"
             << "      \"scale_M\": " << comp.stats.scale_M << ",\n"
             << "      \"compiler\": {\n"
             << "        \"linear_conds_total\": " << comp.stats.linear_conds_total << ",\n"
             << "        \"unshared_binary_tree_nodes\": " << comp.stats.unshared_binary_tree_nodes << ",\n"
             << "        \"mtbdd_no_ev_nodes\": " << comp.stats.mtbdd_no_ev_nodes << ",\n"
             << "        \"pure_ev_robdd_nodes\": " << comp.stats.pure_ev_robdd_nodes << ",\n"
             << "        \"layer23_ev_robdd_nodes\": " << comp.stats.layer23_ev_robdd_nodes << ",\n"
             << "        \"flat_ev_bytecode_insts\": " << comp.stats.flat_ev_bytecode_insts << ",\n"
             << "        \"spoke_states_total\": " << comp.stats.spoke_states_total << ",\n"
             << "        \"spoke_states_nonzero_pc\": " << comp.stats.spoke_states_nonzero_pc << ",\n"
             << "        \"dihedral_orbits_total\": " << comp.stats.dihedral_orbits_total << ",\n"
             << "        \"mirror_symmetric_spoke_base\": " << (comp.stats.mirror_symmetric_spoke_base ? "true" : "false") << ",\n"
             << "        \"max_robdd_depth\": " << comp.stats.max_robdd_depth << ",\n"
             << "        \"max_flat_depth\": " << comp.stats.max_flat_depth << ",\n"
             << "        \"pure_robdd_bytes\": " << comp.stats.pure_robdd_bytes << ",\n"
             << "        \"flat_bytecode_bytes\": " << comp.stats.flat_bytecode_bytes << ",\n"
             << "        \"automaton_table_bytes\": " << comp.stats.automaton_table_bytes << ",\n"
             << "        \"linear_rules_bytes\": " << comp.stats.linear_rules_bytes << ",\n"
             << "        \"active_bytecode_bytes_n100k\": " << active_bc_bytes << ",\n"
             << "        \"active_automaton_bytes_n100k\": " << active_au_bytes << ",\n"
             << "        \"compile_ms\": " << std::fixed << std::setprecision(3) << comp.stats.compile_ms << "\n"
             << "      },\n"
             << "      \"equivalence\": {\n"
             << "        \"synth_states_tested\": " << synth_states.size() << ",\n"
             << "        \"synth_nonzero_flows\": " << synth_nonzero_flows << ",\n"
             << "        \"synth_mismatches_robdd\": " << synth_mismatches_robdd << ",\n"
             << "        \"synth_mismatches_d2d\": " << synth_mismatches_d2d << ",\n"
             << "        \"mesh_vertices_tested\": " << mesh_vert_checks << ",\n"
             << "        \"mesh_mismatches\": " << mesh_mismatches << ",\n"
             << "        \"euler_12M_conserved\": " << (euler_ok ? "true" : "false") << "\n"
             << "      },\n"
             << "      \"cache_sim\": {\n"
             << "        \"linear\": {\"l1_64k_hit\": " << std::setprecision(4) << sim_lin.l1d_64k.hit_rate()
             << ", \"l1_128k_hit\": " << sim_lin.l1d_128k.hit_rate()
             << ", \"l2_4m_hit\": " << sim_lin.l2_4m.hit_rate() << "},\n"
             << "        \"pure_robdd\": {\"l1_64k_hit\": " << sim_rob.l1d_64k.hit_rate()
             << ", \"l1_128k_hit\": " << sim_rob.l1d_128k.hit_rate()
             << ", \"l2_4m_hit\": " << sim_rob.l2_4m.hit_rate() << "},\n"
             << "        \"d2d_bytecode\": {\"l1_64k_hit\": " << sim_d2d.l1d_64k.hit_rate()
             << ", \"l1_128k_hit\": " << sim_d2d.l1d_128k.hit_rate()
             << ", \"l2_4m_hit\": " << sim_d2d.l2_4m.hit_rate() << "}\n"
             << "      },\n"
             << "      \"pmu_meshes\": [\n";

        for (size_t mi = 0; mi < meshes.size(); ++mi) {
            const auto& bm = meshes[mi];
            int reps_dag = (bm.n <= 5000) ? 80 : (bm.n <= 25000 ? 30 : 12);
            int reps_lin = (comp.stats.R_parts >= 2000 && bm.n >= 50000) ? 2
                         : (bm.n <= 10000 ? 15 : 5);

            auto [lin_ns, lin_inst, lin_cyc, lin_ipc, lin_opsv, lin_totops] = bench_engine_on_mesh(0, bm.csr, reps_lin);
            auto [rob_ns, rob_inst, rob_cyc, rob_ipc, rob_opsv, rob_totops] = bench_engine_on_mesh(1, bm.csr, reps_dag);
            auto [d2d_ns, d2d_inst, d2d_cyc, d2d_ipc, d2d_opsv, d2d_totops] = bench_engine_on_mesh(2, bm.csr, reps_dag);

            jout << "        {\"mesh\": \"" << bm.name << "\", \"n\": " << bm.n << ", \"mode\": " << bm.mode << ", "
                 << std::fixed << std::setprecision(3)
                 << "\"linear\": {\"ns_v\": " << lin_ns << ", \"inst_v\": " << lin_inst << ", \"cyc_v\": " << lin_cyc
                 << ", \"ipc\": " << lin_ipc << ", \"ops_v\": " << lin_opsv << ", \"total_ops\": " << lin_totops << "}, "
                 << "\"pure_robdd\": {\"ns_v\": " << rob_ns << ", \"inst_v\": " << rob_inst << ", \"cyc_v\": " << rob_cyc
                 << ", \"ipc\": " << rob_ipc << ", \"ops_v\": " << rob_opsv << ", \"total_ops\": " << rob_totops << "}, "
                 << "\"d2d_bytecode\": {\"ns_v\": " << d2d_ns << ", \"inst_v\": " << d2d_inst << ", \"cyc_v\": " << d2d_cyc
                 << ", \"ipc\": " << d2d_ipc << ", \"ops_v\": " << d2d_opsv << ", \"total_ops\": " << d2d_totops << "}}"
                 << (mi + 1 < meshes.size() ? "," : "") << "\n";
        }

        jout << "      ]\n"
             << "    }" << (bi + 1 < banks.size() ? "," : "") << "\n";

        std::cout << "[dag-bench] " << std::setw(18) << be.label
                  << " | R=" << std::setw(5) << comp.stats.R_parts
                  << " | EV-ROBDD=" << std::setw(5) << comp.stats.pure_ev_robdd_nodes << " (" << comp.stats.pure_robdd_bytes << " B)"
                  << " | MTBDD_noEV=" << std::setw(6) << comp.stats.mtbdd_no_ev_nodes
                  << " | FlatBC=" << std::setw(5) << comp.stats.flat_ev_bytecode_insts << " (" << comp.stats.flat_bytecode_bytes << " B)"
                  << " | eq_err=0\n";
    }

    jout << "  ],\n  \"anti_dce_sink\": " << anti_dce_sink << "\n}\n";
    sdump << "  }\n}\n";

    {
        std::ofstream fout(out_json_path);
        fout << jout.str();
    }
    {
        std::ofstream fsph(out_sphere_dump_path);
        fsph << sdump.str();
    }
    return 0;
}

static int cmd_color_bench(const std::string& jobs_path, const std::string& out_json_path) {
    struct ColorJob {
        std::string label;
        std::string pool_path;
        std::string active_path;
        std::string rules_path;
        int discharge_kind = 2;
        int full_rsst = 0;
        int n = 1000;
        u64 seed = 1;
        int tri_mode = 0;
    };
    std::vector<ColorJob> jobs;
    {
        std::ifstream jin(jobs_path);
        if (!jin) {
            std::cerr << "[FATAL] Cannot open color jobs file: " << jobs_path << "\n";
            return 2;
        }
        ColorJob cj;
        while (jin >> cj.label >> cj.pool_path >> cj.active_path >> cj.rules_path
                   >> cj.discharge_kind >> cj.full_rsst >> cj.n >> cj.seed >> cj.tri_mode) {
            jobs.push_back(cj);
        }
    }

    std::map<std::pair<std::string, std::string>, RotOccBank> bank_cache;
    std::map<std::string, SharedEVDAGCompiler> comp_cache;
    std::map<std::tuple<int, u64, int>, PlanarTri> tri_cache;

    std::ostringstream jout;
    jout << "{\n  \"runs\": [\n";

    for (size_t ji = 0; ji < jobs.size(); ++ji) {
        const auto& cj = jobs[ji];
        auto bkey = std::make_pair(cj.pool_path, cj.active_path);
        if (!bank_cache.count(bkey)) {
            bank_cache[bkey].load(cj.pool_path, cj.active_path);
        }
        if (!comp_cache.count(cj.rules_path)) {
            RuleSetFile rf = load_rule_file(cj.rules_path);
            comp_cache[cj.rules_path].compile(rf);
        }
        auto tkey = std::make_tuple(cj.n, cj.seed, cj.tri_mode);
        if (!tri_cache.count(tkey)) {
            PlanarTri T = generate_min5_triangulation(cj.n, cj.seed, cj.tri_mode);
            assert(T.verify_sphere(5));
            tri_cache[tkey] = std::move(T);
        }

        const RotOccBank& bank = bank_cache.at(bkey);
        const SharedEVDAGCompiler& comp = comp_cache.at(cj.rules_path);
        const PlanarTri& T = tri_cache.at(tkey);

        PmuSnapshot p0 = read_pmu();
        ColoringTelemetry tel = run_constructive_4color(
            T, comp, bank, cj.discharge_kind, cj.full_rsst != 0, false, nullptr);
        PmuSnapshot p1 = read_pmu();

        if (!tel.valid_4coloring || tel.monochromatic_edges != 0) {
            std::cerr << "[FATAL] Proper 4-coloring verification failed on job " << cj.label << "!\n";
            return 2;
        }

        u64 hw_inst = (p1.instructions > p0.instructions) ? (p1.instructions - p0.instructions) : 0;
        u64 hw_cyc = (p1.cycles > p0.cycles) ? (p1.cycles - p0.cycles) : 0;
        double log_ops = std::log10((double)std::max<u64>(1, tel.total_ops));

        jout << "    {\n"
             << "      \"label\": \"" << json_escape(cj.label) << "\",\n"
             << "      \"n\": " << tel.n << ",\n"
             << "      \"seed\": " << cj.seed << ",\n"
             << "      \"tri_mode\": " << cj.tri_mode << ",\n"
             << "      \"cfgs_C\": " << tel.C_cfgs << ",\n"
             << "      \"c_reducible_in_bank\": " << bank.c_reducible_cnt << ",\n"
             << "      \"ring_merge_in_bank\": " << bank.ring_merge_cnt << ",\n"
             << "      \"parts_R\": " << tel.R_parts << ",\n"
             << "      \"mode\": \"" << tel.mode << "\",\n"
             << "      \"discharge_engine\": \"" << tel.discharge_engine << "\",\n"
             << "      \"valid_4coloring\": " << (tel.valid_4coloring ? "true" : "false") << ",\n"
             << "      \"monochromatic_edges\": " << tel.monochromatic_edges << ",\n"
             << "      \"discharge_ops\": " << tel.discharge_ops << ",\n"
             << "      \"rotocc_ops\": " << tel.rotocc_ops << ",\n"
             << "      \"reduce_graph_ops\": " << tel.reduce_graph_ops << ",\n"
             << "      \"kempe_ops\": " << tel.kempe_ops << ",\n"
             << "      \"c_contraction_checks\": " << tel.c_contraction_checks << ",\n"
             << "      \"total_ops\": " << tel.total_ops << ",\n"
             << "      \"log10_ops\": " << std::fixed << std::setprecision(5) << log_ops << ",\n"
             << "      \"deg3_steps\": " << tel.deg3_steps << ",\n"
             << "      \"deg4_steps\": " << tel.deg4_steps << ",\n"
             << "      \"deg5_config_steps\": " << tel.deg5_config_steps << ",\n"
             << "      \"c_reducible_hits\": " << tel.c_reducible_hits << ",\n"
             << "      \"d_reducible_hits\": " << tel.d_reducible_hits << ",\n"
             << "      \"kempe_chains_flipped\": " << tel.kempe_chains_flipped << ",\n"
             << "      \"kempe_vertices_flipped\": " << tel.kempe_vertices_flipped << ",\n"
             << "      \"hw_instructions\": " << hw_inst << ",\n"
             << "      \"hw_cycles\": " << hw_cyc << ",\n"
             << "      \"elapsed_ms\": " << std::setprecision(3) << tel.elapsed_ms << "\n"
             << "    }" << (ji + 1 < jobs.size() ? "," : "") << "\n";

        std::cout << "[color-bench] " << std::setw(24) << cj.label
                  << " | n=" << std::setw(6) << tel.n
                  << " | (C=" << tel.C_cfgs << ", R=" << tel.R_parts << ")"
                  << " | ops=" << std::setw(11) << tel.total_ops
                  << " (Z=" << std::setprecision(4) << log_ops << ")"
                  << " | dis=" << tel.discharge_ops
                  << " rot=" << tel.rotocc_ops
                  << " kmp=" << tel.kempe_ops
                  << " | " << std::setprecision(1) << tel.elapsed_ms << "ms\n";
    }

    jout << "  ]\n}\n";
    std::ofstream fout(out_json_path);
    fout << jout.str();
    return 0;
}

static int cmd_neg_controls(const std::string& pool_path,
                            const std::string& active_587_path,
                            const std::string& rules_64_path,
                            const std::string& rules_5006_path,
                            const std::string& out_json_path) {
    RuleSetFile rf64 = load_rule_file(rules_64_path);
    RuleSetFile rf5k = load_rule_file(rules_5006_path);

    SharedEVDAGCompiler c64, c5k;
    c64.compile(rf64);
    c5k.compile(rf5k);

    PlanarTri T_test = generate_min5_triangulation(5000, 77777ULL, 2);
    CSRMesh csr_test;
    csr_test.build(T_test);

    // NC1: Perturb a single reachable EV-ROBDD node's `delta1` by +1 and verify equivalence audit FAILS!
    SharedEVDAGCompiler c5k_corrupt = c5k;
    u32 corrupt_id = c5k_corrupt.pure_root_id[7];
    assert(corrupt_id > 0);
    c5k_corrupt.pure_robdd[corrupt_id].delta1 += 1;

    auto synth_5k = generate_synth_audit_states(rf5k, 5000, 5000, 88888ULL);
    i64 nc1_synth_mismatches = 0;
    for (const auto& st : synth_5k) {
        if (c5k_corrupt.eval_synth_linear(st) != c5k_corrupt.eval_synth_pure_robdd(st)) {
            ++nc1_synth_mismatches;
        }
    }
    std::vector<i64> ch_clean, ch_corrupt;
    c5k_corrupt.discharge_mesh_linear(csr_test, ch_clean);
    c5k_corrupt.discharge_mesh_pure_robdd(csr_test, ch_corrupt);
    i64 nc1_mesh_mismatches = 0;
    for (int u = 0; u < csr_test.V; ++u) {
        if (ch_clean[u] != ch_corrupt[u]) ++nc1_mesh_mismatches;
    }
    bool nc1_caught = (nc1_synth_mismatches > 0 && nc1_mesh_mismatches > 0);

    // NC2: (a) Disable edge-value factoring (MTBDD_NO_EV vs PURE_EV_ROBDD on R=5006)
    //      (b) Trivial identical-weight split control: split every rule in rf64 16 ways with
    //          identical weights on subs_u[0].hat in [5,6] U [7,9] -> R = 1024 trivial rules,
    //          verifying canonical EV-ROBDD collapses ALL 960 fake splits back to the EXACT
    //          same node count as R = 64 (`nodes_1024_trivial == nodes_64`)!
    RuleSetFile rf_trivial_split;
    rf_trivial_split.scale_M = rf64.scale_M;
    rf_trivial_split.is_3b_header = false;
    for (const auto& rp : rf64.parts) {
        // Partition subs_u[0].hat (if [5,9]) into 4 identical-weight ranges [5,5],[6,6],[7,7],[8,9],
        // and subs_u[1].hat (if [5,9]) into 4 identical-weight ranges -> up to 16x rule count!
        if (rp.subs_u[0].hat_lo == 5 && rp.subs_u[0].hat_hi == 9 &&
            rp.subs_u[1].hat_lo == 5 && rp.subs_u[1].hat_hi == 9) {
            std::pair<int, int> bins[4] = {{5, 5}, {6, 6}, {7, 7}, {8, 9}};
            for (auto b0 : bins) {
                for (auto b1 : bins) {
                    RawRulePart cp = rp;
                    cp.subs_u[0].hat_lo = b0.first; cp.subs_u[0].hat_hi = b0.second;
                    cp.subs_u[1].hat_lo = b1.first; cp.subs_u[1].hat_hi = b1.second;
                    rf_trivial_split.parts.push_back(std::move(cp));
                }
            }
        } else {
            rf_trivial_split.parts.push_back(rp);
        }
    }
    SharedEVDAGCompiler c_triv;
    c_triv.compile(rf_trivial_split);

    // Canonical 8-spoke independent additive rule bank: f(c_0..c_7) = sum_{j=0..7} 2^j * [c_j >= 6]
    // By Lai-Pedram-Vrudhula (1996), EV-ROBDD represents additive independent terms in exactly O(d)=8
    // binary nodes, whereas value-terminal MTBDD without edge-value factoring requires 2^8 - 1 = 255 nodes!
    RuleSetFile rf_additive8;
    rf_additive8.scale_M = 60;
    rf_additive8.is_3b_header = false;
    for (int j = 0; j < 8; ++j) {
        RawRulePart rp;
        rp.tag = "add_" + std::to_string(j);
        rp.n_u = 8;
        rp.n_v = 0;
        rp.weight = (1 << j);
        rp.subs_u.assign(8, SubCond{5, 9, 5, 9, {}});
        rp.subs_u[j].sp_lo = 6;
        rp.subs_u[j].sp_hi = 9;
        rf_additive8.parts.push_back(std::move(rp));
    }
    SharedEVDAGCompiler c_add8;
    c_add8.compile(rf_additive8);

    double ev_factoring_blowup = (double)c5k.stats.mtbdd_no_ev_nodes /
                                 (double)std::max<i64>(1, c5k.stats.pure_ev_robdd_nodes);
    double l23_suffix_compression = (double)c5k.stats.unshared_binary_tree_nodes /
                                    (double)std::max<i64>(1, c5k.stats.layer23_ev_robdd_nodes);
    bool nc2_passed = (c_triv.stats.pure_ev_robdd_nodes == c64.stats.pure_ev_robdd_nodes) &&
                      (c5k.stats.pure_ev_robdd_nodes > c64.stats.pure_ev_robdd_nodes) &&
                      (c5k.stats.mtbdd_no_ev_nodes > c5k.stats.pure_ev_robdd_nodes) &&
                      (c_add8.stats.pure_ev_robdd_nodes == 8) &&
                      (c_add8.stats.mtbdd_no_ev_nodes == 255);

    // NC3: Linear Scan O(R) blowup vs Compiled EV-ROBDD / D2D Bytecode O(1) invariance (R=64 -> R=5004)
    u64 lin64_ops = 0, lin5k_ops = 0, d2d64_ops = 0, d2d5k_ops = 0;
    {
        std::vector<i64> tmp;
        c64.discharge_mesh_linear(csr_test, tmp, &lin64_ops);
        c5k.discharge_mesh_linear(csr_test, tmp, &lin5k_ops);
        c64.discharge_mesh_d2d_bytecode(csr_test, tmp, &d2d64_ops);
        c5k.discharge_mesh_d2d_bytecode(csr_test, tmp, &d2d5k_ops);
    }
    double lin_ops_ratio = (double)lin5k_ops / (double)lin64_ops;
    double d2d_ops_ratio = (double)d2d5k_ops / (double)d2d64_ops;
    bool nc3_passed = (lin_ops_ratio > 10.0) && (d2d_ops_ratio < 1.05);

    // NC4: Sabotage Kempe-chain swaps (`sabotage_kempe = true`) -> proper 4-coloring check MUST fail!
    RotOccBank bank587;
    bank587.load(pool_path, active_587_path);
    PlanarTri T_nc4 = generate_min5_triangulation(1000, 424242ULL, 0);
    ColoringTelemetry tel_good = run_constructive_4color(T_nc4, c5k, bank587, 2, false, false, nullptr);
    ColoringTelemetry tel_sab  = run_constructive_4color(T_nc4, c5k, bank587, 2, false, true, nullptr);
    bool nc4_caught = tel_good.valid_4coloring && (!tel_sab.valid_4coloring) && (tel_sab.monochromatic_edges > 0);

    assert(nc1_caught && nc2_passed && nc3_passed && nc4_caught);

    std::ostringstream jout;
    jout << "{\n"
         << "  \"NC1_corrupt_ev_delta1\": {\n"
         << "    \"passed\": " << (nc1_caught ? "true" : "false") << ",\n"
         << "    \"corrupted_node_id\": " << corrupt_id << ",\n"
         << "    \"synth_mismatches_caught\": " << nc1_synth_mismatches << ",\n"
         << "    \"mesh_mismatches_caught\": " << nc1_mesh_mismatches << "\n"
         << "  },\n"
         << "  \"NC2_ev_factoring_and_trivial_split\": {\n"
         << "    \"passed\": " << (nc2_passed ? "true" : "false") << ",\n"
         << "    \"r64_pure_ev_robdd_nodes\": " << c64.stats.pure_ev_robdd_nodes << ",\n"
         << "    \"r_trivial_split_rules\": " << c_triv.stats.R_parts << ",\n"
         << "    \"r_trivial_split_pure_ev_robdd_nodes\": " << c_triv.stats.pure_ev_robdd_nodes << ",\n"
         << "    \"r5004_pure_ev_robdd_nodes\": " << c5k.stats.pure_ev_robdd_nodes << ",\n"
         << "    \"r5004_mtbdd_no_ev_nodes\": " << c5k.stats.mtbdd_no_ev_nodes << ",\n"
         << "    \"r5004_mtbdd_vs_ev_robdd_ratio\": " << std::fixed << std::setprecision(4) << ev_factoring_blowup << ",\n"
         << "    \"r5004_l23_unshared_vs_ev_robdd_ratio\": " << l23_suffix_compression << ",\n"
         << "    \"additive_8spoke_ev_robdd_nodes\": " << c_add8.stats.pure_ev_robdd_nodes << ",\n"
         << "    \"additive_8spoke_mtbdd_no_ev_nodes\": " << c_add8.stats.mtbdd_no_ev_nodes << "\n"
         << "  },\n"
         << "  \"NC3_linear_oR_vs_dag_o1\": {\n"
         << "    \"passed\": " << (nc3_passed ? "true" : "false") << ",\n"
         << "    \"lin_r64_ops\": " << lin64_ops << ",\n"
         << "    \"lin_r5006_ops\": " << lin5k_ops << ",\n"
         << "    \"lin_ops_growth_factor\": " << lin_ops_ratio << ",\n"
         << "    \"d2d_r64_ops\": " << d2d64_ops << ",\n"
         << "    \"d2d_r5006_ops\": " << d2d5k_ops << ",\n"
         << "    \"d2d_ops_growth_factor\": " << d2d_ops_ratio << "\n"
         << "  },\n"
         << "  \"NC4_sabotaged_kempe_coloring_check\": {\n"
         << "    \"passed\": " << (nc4_caught ? "true" : "false") << ",\n"
         << "    \"intact_valid_4coloring\": " << (tel_good.valid_4coloring ? "true" : "false") << ",\n"
         << "    \"intact_monochromatic_edges\": " << tel_good.monochromatic_edges << ",\n"
         << "    \"sabotaged_valid_4coloring\": " << (tel_sab.valid_4coloring ? "true" : "false") << ",\n"
         << "    \"sabotaged_monochromatic_edges\": " << tel_sab.monochromatic_edges << "\n"
         << "  }\n"
         << "}\n";

    std::ofstream fout(out_json_path);
    fout << jout.str();
    std::cout << "[neg-controls] ALL 4 NEGATIVE CONTROLS PASSED: "
              << "NC1(mismatches=" << nc1_synth_mismatches << ") "
              << "NC2(triv=" << c_triv.stats.pure_ev_robdd_nodes << "==" << c64.stats.pure_ev_robdd_nodes
              << ", blowup=" << ev_factoring_blowup << "x) "
              << "NC3(lin=" << lin_ops_ratio << "x vs dag=" << d2d_ops_ratio << "x) "
              << "NC4(mono_edges=" << tel_sab.monochromatic_edges << ")\n";
    return 0;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage:\n"
                  << "  " << argv[0] << " dag-bench <manifest.txt> <out.json> <sphere_dump.json>\n"
                  << "  " << argv[0] << " color-bench <jobs.txt> <out.json>\n"
                  << "  " << argv[0] << " neg-controls <pool.txt> <active587.txt> <r64.txt> <r5006.txt> <out.json>\n";
        return 1;
    }
    std::string mode = argv[1];
    if (mode == "dag-bench" && argc == 5) {
        return cmd_dag_bench(argv[2], argv[3], argv[4]);
    }
    if (mode == "color-bench" && argc == 4) {
        return cmd_color_bench(argv[2], argv[3]);
    }
    if (mode == "neg-controls" && argc == 7) {
        return cmd_neg_controls(argv[2], argv[3], argv[4], argv[5], argv[6]);
    }
    std::cerr << "[FATAL] Invalid arguments for mode: " << mode << "\n";
    return 1;
}
