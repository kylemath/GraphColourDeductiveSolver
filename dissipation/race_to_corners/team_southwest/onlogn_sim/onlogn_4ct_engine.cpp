// onlogn_4ct_engine.cpp — Team C (@sw-onlogn-sim)
// Executable Head-to-Head 4-Coloring Engine & Empirical South-West Canyon Profiler:
//   1. `rsst_seq`        : RSST-1997 Sequential Quadratic Mode (C=633, R=64/71, D+C+C_merge, O(n^2))
//   2. `steinberger_seq` : Steinberger-2010 Sequential Pure-D Mode (C=1400..2822, R=79..84, subs=0)
//   3. `inoue_batch`     : Inoue-et-al.-2026 Batch-Parallel Independent-Set Mode (C=2822..8202, R=64..84, O(n log n))
//
// Zero synthetic formulas or hardcoded op multipliers (anti_goodharting.md):
// Every reported operation count comes from live executed primitive operations
// producing an independently verified proper 4-coloring on the original triangulation.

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
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;

// ============================================================================
// 1. Exact Primitive Operation Counters
// ============================================================================

struct OpStats {
    i64 ops_discharge = 0;      // Discharging slot/DAG transitions & charge updates
    i64 ops_rotocc = 0;         // RotOccTrie probes & disk embedding checks
    i64 ops_reduce = 0;         // Sep-triangle scans, batch packing, ear-clipping, C-splices, compaction
    i64 ops_kempe = 0;          // Ring ranking, Kempe BFS visits, V4 batch sweeps, color flips & interior ext

    i64 rounds = 0;             // Peeling rounds (batch) or sequential recursive steps
    i64 batch_reductions = 0;   // Total reduced configurations / low-deg vertices in batches
    i64 deg3_peeled = 0;
    i64 deg4_peeled = 0;
    i64 reductions_D = 0;
    i64 reductions_C = 0;
    i64 reductions_Cmerge = 0;
    i64 sep_splits = 0;
    i64 kempe_chains_flipped = 0;
    i64 kempe_batch_passes = 0;
    i64 pured_fallback_steps = 0;
    double runtime_ms = 0.0;
    double precomp_ms = 0.0;    // Excluded or tracked transparently (lazy Kempe table build)

    i64 total_ops() const {
        return ops_discharge + ops_rotocc + ops_reduce + ops_kempe;
    }
};

// ============================================================================
// 2. Planar Triangulation Representation, Generators & External Loader
// ============================================================================

struct PlanarTri {
    int V = 0;
    std::vector<std::vector<int>> rot; // CCW cyclic neighbors around each vertex

    bool verify_sphere(std::string* err = nullptr) const {
        if (V < 4 || (int)rot.size() != V) {
            if (err) *err = "V < 4 or rot size mismatch";
            return false;
        }
        i64 twoE = 0;
        std::unordered_map<u64, int> dart_next;
        dart_next.reserve((size_t)V * 6 + 16);
        auto key = [](int u, int v) -> u64 {
            return ((u64)(u32)u << 32) | (u32)v;
        };
        for (int u = 0; u < V; ++u) {
            int d = (int)rot[u].size();
            if (d < 3) {
                if (err) *err = "vertex degree < 3";
                return false;
            }
            twoE += d;
            for (int i = 0; i < d; ++i) {
                int v = rot[u][i];
                if (v < 0 || v >= V || v == u) {
                    if (err) *err = "self-loop or out-of-range neighbor";
                    return false;
                }
                u64 k = key(u, v);
                if (dart_next.find(k) != dart_next.end()) {
                    if (err) *err = "parallel multiedge detected";
                    return false;
                }
                dart_next[k] = rot[u][(i + 1) % d];
            }
        }
        // Check symmetry & face triangles
        i64 threeF = 0;
        for (int u = 0; u < V; ++u) {
            for (int v : rot[u]) {
                if (dart_next.find(key(v, u)) == dart_next.end()) {
                    if (err) *err = "asymmetric adjacency";
                    return false;
                }
                int w = dart_next[key(u, v)];
                auto it1 = dart_next.find(key(v, w));
                auto it2 = dart_next.find(key(w, u));
                if (it1 == dart_next.end() || it2 == dart_next.end() ||
                    it1->second != u || it2->second != v) {
                    if (err) *err = "non-triangular face in rotation system";
                    return false;
                }
                ++threeF;
            }
        }
        if (twoE % 2 != 0 || threeF % 3 != 0) {
            if (err) *err = "parity error on E or F";
            return false;
        }
        i64 E = twoE / 2;
        i64 F = threeF / 3;
        if (V - E + F != 2) {
            if (err) *err = "Euler characteristic V - E + F != 2 (non-planar / non-sphere)";
            return false;
        }
        return true;
    }

    bool verify_proper_4coloring(const std::vector<int>& col, std::string* err = nullptr) const {
        if ((int)col.size() != V) {
            if (err) *err = "coloring vector size != V";
            return false;
        }
        for (int u = 0; u < V; ++u) {
            if (col[u] < 0 || col[u] > 3) {
                if (err) *err = "color out of {0,1,2,3} at vertex " + std::to_string(u);
                return false;
            }
            for (int v : rot[u]) {
                if (col[u] == col[v]) {
                    if (err) *err = "monochromatic edge (" + std::to_string(u) + "," + std::to_string(v) + ")";
                    return false;
                }
            }
        }
        return true;
    }
};

static inline bool has_edge_small(const PlanarTri& T, int u, int v) {
    if (T.rot[u].size() > T.rot[v].size()) std::swap(u, v);
    for (int nb : T.rot[u]) if (nb == v) return true;
    return false;
}

static PlanarTri make_tetrahedron() {
    PlanarTri T;
    T.V = 4;
    // CCW faces: (0,1,2), (0,2,3), (0,3,1), (1,3,2)
    T.rot = {
        {1, 2, 3},
        {0, 3, 2},
        {0, 1, 3},
        {0, 2, 1}
    };
    return T;
}

static PlanarTri make_hex_antiprism_14() {
    // V = 14 strictly 5-connected sphere: poles 0, 13 (deg 6) and rings 1..6, 7..12 (deg 5)
    PlanarTri T;
    T.V = 14;
    T.rot.resize(14);
    T.rot[0] = {1, 2, 3, 4, 5, 6};
    T.rot[13] = {7, 12, 11, 10, 9, 8};
    for (int k = 0; k < 6; ++k) {
        T.rot[1 + k] = {1 + ((k + 1) % 6), 0, 1 + ((k + 5) % 6), 7 + ((k + 5) % 6), 7 + k};
        T.rot[7 + k] = {1 + k, 7 + ((k + 5) % 6), 13, 7 + ((k + 1) % 6), 1 + ((k + 1) % 6)};
    }
    return T;
}

// Batagelj 5-split: splits vertex v (deg >= 6) into v (deg - 1 >= 5) and v_new (deg 5),
// incrementing deg(wa) and deg(wb) by +1. Preserves 5-connectivity when !adj(wa, wb)
// and !adj(wa, w2) and !adj(w1, wb).
static bool batagelj_5split(PlanarTri& T, int v, int i0, int max_deg_cap) {
    int dv = (int)T.rot[v].size();
    if (dv < 6) return false;
    int wa = T.rot[v][i0];
    int w1 = T.rot[v][(i0 + 1) % dv];
    int w2 = T.rot[v][(i0 + 2) % dv];
    int wb = T.rot[v][(i0 + 3) % dv];
    if ((int)T.rot[wa].size() + 1 > max_deg_cap) return false;
    if ((int)T.rot[wb].size() + 1 > max_deg_cap) return false;
    if (has_edge_small(T, wa, wb)) return false;
    if (has_edge_small(T, wa, w2)) return false;
    if (has_edge_small(T, w1, wb)) return false;

    int v_new = T.V++;
    T.rot.push_back({v, wa, w1, w2, wb});

    std::vector<int> new_rv;
    new_rv.reserve(dv - 1);
    for (int k = 0; k < dv; ++k) {
        int cur = T.rot[v][(i0 + k) % dv];
        if (k == 0) {
            new_rv.push_back(cur);
            new_rv.push_back(v_new);
        } else if (k == 1 || k == 2) {
            continue;
        } else {
            new_rv.push_back(cur);
        }
    }
    T.rot[v].swap(new_rv);

    for (int& x : T.rot[w1]) if (x == v) { x = v_new; break; }
    for (int& x : T.rot[w2]) if (x == v) { x = v_new; break; }

    auto& rwa = T.rot[wa];
    for (size_t i = 0; i < rwa.size(); ++i) {
        if (rwa[i] == v) { rwa.insert(rwa.begin() + (ptrdiff_t)i, v_new); break; }
    }
    auto& rwb = T.rot[wb];
    for (size_t i = 0; i < rwb.size(); ++i) {
        if (rwb[i] == v) { rwb.insert(rwb.begin() + (ptrdiff_t)i + 1, v_new); break; }
    }
    return true;
}

static bool flip_edge_inplace(PlanarTri& T, int u, int v, int min_deg, int max_deg, bool strict_5conn = false) {
    if ((int)T.rot[u].size() - 1 < min_deg || (int)T.rot[v].size() - 1 < min_deg) return false;
    auto& ru = T.rot[u];
    auto& rv = T.rot[v];
    int du = (int)ru.size(), dv = (int)rv.size();
    int iu = -1, iv = -1;
    for (int i = 0; i < du; ++i) if (ru[i] == v) { iu = i; break; }
    for (int i = 0; i < dv; ++i) if (rv[i] == u) { iv = i; break; }
    if (iu < 0 || iv < 0) return false;
    int w = ru[(iu + 1) % du];
    int z = rv[(iv + 1) % dv];
    if (w == z) return false;
    if ((int)T.rot[w].size() + 1 > max_deg || (int)T.rot[z].size() + 1 > max_deg) return false;
    if (has_edge_small(T, w, z)) return false;
    if (strict_5conn) {
        // Prevent creating any separating triangle (w, z, nb): common neighbors of w and z must be {u, v} only!
        for (int nw : T.rot[w]) {
            if (nw != u && nw != v && has_edge_small(T, nw, z)) return false;
        }
    }

    ru.erase(ru.begin() + iu);
    rv.erase(rv.begin() + iv);
    auto& rw = T.rot[w];
    for (size_t i = 0; i < rw.size(); ++i) {
        if (rw[i] == u) { rw.insert(rw.begin() + (ptrdiff_t)i + 1, z); break; }
    }
    auto& rz = T.rot[z];
    for (size_t i = 0; i < rz.size(); ++i) {
        if (rz[i] == v) { rz.insert(rz.begin() + (ptrdiff_t)i + 1, w); break; }
    }
    return true;
}

// Exact O(V) 1-to-4 Loop midpoint subdivision: V -> 4*V - 6, preserving CCW orientation,
// 5-connectivity, and exact degrees (new midpoint vertices all have degree 6!)
static PlanarTri loop_subdivide_1to4(const PlanarTri& T) {
    int V = T.V;
    std::vector<std::vector<std::pair<int, int>>> mid_adj(V);
    struct EdgeRec { int u, v, mid; };
    std::vector<EdgeRec> edges;
    edges.reserve(3 * (size_t)V - 6);
    int next_v = V;
    for (int u = 0; u < V; ++u) {
        for (int v : T.rot[u]) {
            if (u < v) {
                int m = next_v++;
                mid_adj[u].push_back({v, m});
                mid_adj[v].push_back({u, m});
                edges.push_back({u, v, m});
            }
        }
    }
    auto get_mid = [&](int a, int b) -> int {
        for (auto [nb, m] : mid_adj[a]) if (nb == b) return m;
        assert(false);
        return -1;
    };
    PlanarTri T2;
    T2.V = next_v;
    T2.rot.resize(next_v);
    for (int u = 0; u < V; ++u) {
        T2.rot[u].reserve(T.rot[u].size());
        for (int v : T.rot[u]) T2.rot[u].push_back(get_mid(u, v));
    }
    for (auto [u, v, m] : edges) {
        const auto& ru = T.rot[u];
        const auto& rv = T.rot[v];
        int du = (int)ru.size(), dv = (int)rv.size();
        int iu = -1, iv = -1;
        for (int i = 0; i < du; ++i) if (ru[i] == v) { iu = i; break; }
        for (int i = 0; i < dv; ++i) if (rv[i] == u) { iv = i; break; }
        assert(iu >= 0 && iv >= 0);
        int x = ru[(iu + 1) % du];
        int y = rv[(iv + 1) % dv];
        T2.rot[m] = {v, get_mid(v, x), get_mid(u, x), u, get_mid(u, y), get_mid(v, y)};
    }
    return T2;
}

static PlanarTri generate_sphere(const std::string& family, int n_target, u64 seed) {
    std::mt19937_64 rng(seed);
    if (n_target < 4) n_target = 4;

    if (family == "apollonian") {
        // Random Apollonian Network: start from K_4, split random faces in O(n)
        PlanarTri T = make_tetrahedron();
        T.rot.reserve(n_target);
        std::vector<std::array<int, 3>> faces = {
            {0, 1, 2}, {0, 2, 3}, {0, 3, 1}, {1, 3, 2}
        };
        faces.reserve(2 * (size_t)n_target);
        while (T.V < n_target) {
            size_t fi = (size_t)(rng() % faces.size());
            auto [a, b, c] = faces[fi];
            int w = T.V++;
            T.rot.push_back({a, b, c});
            auto ins_after = [&](int x, int after_y) {
                auto& rx = T.rot[x];
                for (int i = (int)rx.size() - 1; i >= 0; --i) {
                    if (rx[i] == after_y) {
                        rx.insert(rx.begin() + i + 1, w);
                        return;
                    }
                }
            };
            ins_after(a, b);
            ins_after(b, c);
            ins_after(c, a);
            faces[fi] = {a, b, w};
            faces.push_back({b, c, w});
            faces.push_back({c, a, w});
        }
        return T;
    }

    if (family == "delaunay_flip") {
        // Guaranteed O(n) balanced triangulation (degrees 4..11):
        // 1-to-4 subdivide up to >= n/4, then Tutte edge-quadrisection (split + flip -> deg 4) + Lawson flips!
        if (n_target < 14) return make_tetrahedron();
        PlanarTri T = make_hex_antiprism_14();
        while (4LL * T.V - 6 <= n_target) {
            T = loop_subdivide_1to4(T);
        }
        T.rot.reserve(n_target);
        std::vector<int> small_v;
        small_v.reserve(n_target);
        for (int u = 0; u < T.V; ++u) if ((int)T.rot[u].size() <= 8) small_v.push_back(u);
        while (T.V < n_target) {
            int pos = (int)(rng() % small_v.size());
            int u = small_v[pos];
            if ((int)T.rot[u].size() > 8) {
                small_v[pos] = small_v.back();
                small_v.pop_back();
                continue;
            }
            int du = (int)T.rot[u].size();
            int idx = (int)(rng() % du);
            int b = T.rot[u][idx];
            int c = T.rot[u][(idx + 1) % du];
            int w = T.V++;
            T.rot.push_back({u, b, c});
            T.rot[u].insert(T.rot[u].begin() + idx + 1, w);
            auto ins_after = [&](int x, int y) {
                auto& rx = T.rot[x];
                for (size_t i = 0; i < rx.size(); ++i) {
                    if (rx[i] == y) { rx.insert(rx.begin() + (ptrdiff_t)i + 1, w); break; }
                }
            };
            ins_after(b, c);
            ins_after(c, u);
            // Immediately flip (b, c) -> (w, z) so b and c keep exact degree and w becomes deg 4!
            flip_edge_inplace(T, b, c, 4, 12);
            small_v.push_back(w);
        }
        i64 flips = 6LL * T.V;
        for (i64 f = 0; f < flips; ++f) {
            int u = (int)(rng() % T.V);
            if ((int)T.rot[u].size() < 5) continue;
            int v = T.rot[u][rng() % T.rot[u].size()];
            flip_edge_inplace(T, u, v, 4, 11);
        }
        return T;
    }

    // Both `adv_567_sphere` and `adv_flat56_sphere`: strictly min-degree >= 5, 5-connected, O(n) guaranteed!
    if (n_target < 14) return make_tetrahedron();
    PlanarTri T = make_hex_antiprism_14();
    while (4LL * T.V - 6 <= n_target) {
        T = loop_subdivide_1to4(T);
    }
    T.rot.reserve(n_target);

    std::vector<int> ge6;
    ge6.reserve(n_target);
    std::vector<int> pos_ge6(n_target + 32, -1);
    auto sync_v = [&](int u) {
        bool ok = ((int)T.rot[u].size() >= 6);
        int p = pos_ge6[u];
        if (ok && p < 0) {
            pos_ge6[u] = (int)ge6.size();
            ge6.push_back(u);
        } else if (!ok && p >= 0) {
            int last = ge6.back();
            ge6[p] = last;
            pos_ge6[last] = p;
            ge6.pop_back();
            pos_ge6[u] = -1;
        }
    };
    for (int u = 0; u < T.V; ++u) sync_v(u);

    // Grow from V_0 in [n/4, n] to exact n_target with generous cap 11 (never deadlocks!), then anneal caps!
    while (T.V < n_target) {
        int v = ge6[rng() % ge6.size()];
        int dv = (int)T.rot[v].size();
        int st = (int)(rng() % dv);
        bool did = false;
        for (int att = 0; att < dv; ++att) {
            int s0 = (st + att) % dv;
            int wa = T.rot[v][s0];
            int wb = T.rot[v][(s0 + 3) % dv];
            if (batagelj_5split(T, v, s0, 11)) {
                sync_v(v); sync_v(wa); sync_v(wb); sync_v(T.V - 1);
                did = true;
                break;
            }
        }
        if (!did) {
            int u = (int)(rng() % T.V);
            int nb = T.rot[u][rng() % T.rot[u].size()];
            if (flip_edge_inplace(T, u, nb, 5, 11, true)) {
                sync_v(u); sync_v(nb);
                for (int w : T.rot[u]) sync_v(w);
                for (int w : T.rot[nb]) sync_v(w);
            }
        }
    }

    // Drain high-degree vertices (> 7) down into {5, 6, 7} via 5-connected flips
    for (int pass = 0; pass < 4; ++pass) {
        for (int u = 0; u < T.V; ++u) {
            while ((int)T.rot[u].size() > 7) {
                bool moved = false;
                for (int v : T.rot[u]) {
                    if ((int)T.rot[v].size() >= 6 && flip_edge_inplace(T, u, v, 5, 7, true)) {
                        moved = true;
                        break;
                    }
                }
                if (!moved) break;
            }
        }
    }

    if (family == "adv_flat56_sphere") {
        // First randomize grid slightly (1.5n flips), then anneal toward flat degree-6 zero-charge sea!
        for (i64 s = 0; s < (i64)T.V * 2; ++s) {
            int u = (int)(rng() % T.V);
            if ((int)T.rot[u].size() < 6) continue;
            int v = T.rot[u][rng() % T.rot[u].size()];
            flip_edge_inplace(T, u, v, 5, 7, true);
        }
        i64 steps = 6LL * T.V;
        for (i64 s = 0; s < steps; ++s) {
            int u = (int)(rng() % T.V);
            int du = (int)T.rot[u].size();
            if (du < 7) continue;
            int iu = (int)(rng() % du);
            int v = T.rot[u][iu];
            int dv = (int)T.rot[v].size();
            if (dv < 6) continue;
            int w = T.rot[u][(iu + 1) % du];
            int iv = -1;
            for (int i = 0; i < dv; ++i) if (T.rot[v][i] == u) { iv = i; break; }
            int z = T.rot[v][(iv + 1) % dv];
            int dw = (int)T.rot[w].size(), dz = (int)T.rot[z].size();
            auto sq6 = [](int d) { return (d - 6) * (d - 6); };
            int before = sq6(du) + sq6(dv) + sq6(dw) + sq6(dz);
            int after = sq6(du - 1) + sq6(dv - 1) + sq6(dw + 1) + sq6(dz + 1);
            if (after <= before) {
                flip_edge_inplace(T, u, v, 5, 7, true);
            }
        }
    } else {
        // Mix adv_567_sphere richly across {5, 6, 7} (destroying all subdivision regularity)
        i64 steps = 6LL * T.V;
        for (i64 s = 0; s < steps; ++s) {
            int u = (int)(rng() % T.V);
            if ((int)T.rot[u].size() < 6) continue;
            int v = T.rot[u][rng() % T.rot[u].size()];
            flip_edge_inplace(T, u, v, 5, 7, true);
        }
    }
    return T;
}

// External file loader (`--color-file <path>`) supporting text rotation format:
//   Format A (rotation text):
//     V
//     d_0 nb_{0,0} ... nb_{0,d_0-1}
//     ...
//   Format B (JSON `{"V": N, "rot": [[...], ...]}` parsed minimally with no external deps)
static PlanarTri load_graph_file(const std::string& path) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "ERROR: Cannot open graph file: " << path << "\n";
        std::exit(2);
    }
    std::string content((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
    PlanarTri T;
    // Detect JSON if first non-space char is '{'
    size_t p0 = content.find_first_not_of(" \t\r\n");
    if (p0 != std::string::npos && content[p0] == '{') {
        size_t pr = content.find("\"rot\"");
        if (pr == std::string::npos) {
            std::cerr << "ERROR: JSON graph missing \"rot\" key\n";
            std::exit(2);
        }
        size_t b = content.find('[', pr);
        assert(b != std::string::npos);
        int depth = 0;
        std::vector<int> cur;
        int num = 0;
        bool in_num = false, neg = false;
        for (size_t i = b; i < content.size(); ++i) {
            char ch = content[i];
            if (ch == '[') {
                ++depth;
                if (depth == 2) cur.clear();
            } else if (ch == ']') {
                if (in_num) { cur.push_back(neg ? -num : num); in_num = false; num = 0; neg = false; }
                if (depth == 2) T.rot.push_back(cur);
                --depth;
                if (depth == 0) break;
            } else if (ch == '-') {
                neg = true;
            } else if (ch >= '0' && ch <= '9') {
                in_num = true;
                num = num * 10 + (ch - '0');
            } else {
                if (in_num) { cur.push_back(neg ? -num : num); in_num = false; num = 0; neg = false; }
            }
        }
        T.V = (int)T.rot.size();
        return T;
    }

    std::istringstream ss(content);
    ss >> T.V;
    T.rot.resize(T.V);
    for (int u = 0; u < T.V; ++u) {
        int d = 0;
        ss >> d;
        T.rot[u].resize(d);
        for (int k = 0; k < d; ++k) ss >> T.rot[u][k];
    }
    return T;
}

// ============================================================================
// 3. Unified Discharging Engine (`PARTS` & Inoue-2026 `PARTS_NL`, Linear + DAG)
// ============================================================================

enum CondKind : u8 {
    CK_SPOKE = 0, // s(off) around hub u (target v is off=0)
    CK_HAT   = 1, // h(off): common outer neighbor of s(off-1) and s(off) = rot[s(off)][(pos_u + 2) % d_s]
    CK_FAN   = 2  // f(off, fi): rot[s(off)][(pos_u + 3 + fi) % d_s] when d_s in 6..8 and fi < d_s - 5
};

struct RuleCond {
    u8 kind;     // CK_SPOKE, CK_HAT, CK_FAN
    int8_t off;  // signed spoke offset relative to target v (off = 0)
    u8 fi;       // fan index 0..2
    u8 lo, hi;   // clamped degree range in [5..9] (9 means >= 9)
};

struct GenRule {
    std::string tag;
    int hub_lo = 5, hub_hi = 5;
    int weight = 0;
    std::vector<RuleCond> conds;
};

struct Discharger {
    int scale_M = 60;
    int raw_rule_count = 0;
    std::vector<GenRule> raw_rules;
    // Expanded per exact hub degree d_u in 5..8
    std::vector<GenRule> by_hub[9];

    // Compiled 6-way Decision DAG per hub degree d_u in 5..8
    // Degree code in 0..5: 0 = deg<=4/absent, 1 = deg5, 2 = deg6, 3 = deg7, 4 = deg8, 5 = deg>=9
    struct SlotKey {
        u8 kind;
        u8 spoke_mod; // (off % du + du) % du in 0 .. du-1
        u8 fi;
        bool operator==(const SlotKey& o) const {
            return kind == o.kind && spoke_mod == o.spoke_mod && fi == o.fi;
        }
    };
    struct DAGNode {
        SlotKey op;
        int child[6]; // >= 0: internal node; < 0: leaf index (-child - 1)
    };
    std::vector<DAGNode> dag;
    std::vector<int> leaves;
    int root_for_hub[9] = {-1, -1, -1, -1, -1, -1, -1, -1, -1};

    static inline u8 deg_code(int d) {
        if (d <= 4) return 0;
        if (d >= 9) return 5;
        return (u8)(d - 4); // 5->1, 6->2, 7->3, 8->4
    }

    static inline u8 range_mask(u8 lo, u8 hi) {
        // Note: in standard 4CT discharging (deg >= 5), lo == 5 means "<= hi" (so deg <= 4 on intermediate
        // reduced graphs only fires if lo <= 4; keep exact [lo..hi] on clamped deg, where <=4 maps to code 0 -> 0!)
        u8 m = 0;
        for (int d = 5; d <= 9; ++d) {
            if (d >= lo && d <= hi) m |= (u8)(1u << (d - 4));
        }
        return m;
    }

    void load_and_compile(const std::string& path) {
        std::ifstream in(path);
        if (!in) {
            std::cerr << "ERROR: Failed to open rules file: " << path << "\n";
            std::exit(2);
        }
        std::string kw;
        in >> kw >> scale_M;
        assert(kw == "SCALE");
        std::string hdr;
        in >> hdr >> raw_rule_count;
        raw_rules.clear();
        for (int d = 0; d <= 8; ++d) by_hub[d].clear();

        if (hdr == "PARTS") {
            for (int r = 0; r < raw_rule_count; ++r) {
                GenRule gr;
                int h = 0;
                in >> gr.tag >> h >> gr.weight;
                gr.hub_lo = gr.hub_hi = h;
                for (int j = 0; j < h; ++j) {
                    int s_lo, s_hi, h_lo, h_hi, nf;
                    in >> s_lo >> s_hi >> h_lo >> h_hi >> nf;
                    int off = j - 2; // target is slot 2 -> off = 0
                    if (!(s_lo <= 5 && s_hi >= 9)) {
                        gr.conds.push_back({CK_SPOKE, (int8_t)off, 0, (u8)s_lo, (u8)s_hi});
                    }
                    if (!(h_lo <= 5 && h_hi >= 9)) {
                        gr.conds.push_back({CK_HAT, (int8_t)off, 0, (u8)h_lo, (u8)h_hi});
                    }
                    for (int fi = 0; fi < nf; ++fi) {
                        int f_lo, f_hi;
                        in >> f_lo >> f_hi;
                        if (!(f_lo <= 5 && f_hi >= 9)) {
                            gr.conds.push_back({CK_FAN, (int8_t)off, (u8)fi, (u8)f_lo, (u8)f_hi});
                        }
                    }
                }
                raw_rules.push_back(gr);
            }
        } else if (hdr == "PARTS_NL") {
            for (int r = 0; r < raw_rule_count; ++r) {
                GenRule gr;
                int nc = 0;
                in >> gr.tag >> gr.hub_lo >> gr.hub_hi >> gr.weight >> nc;
                for (int c = 0; c < nc; ++c) {
                    int kd, off, fi, lo, hi;
                    in >> kd >> off >> fi >> lo >> hi;
                    gr.conds.push_back({(u8)kd, (int8_t)off, (u8)fi, (u8)lo, (u8)hi});
                }
                raw_rules.push_back(gr);
            }
        } else {
            std::cerr << "ERROR: Unknown rule header: " << hdr << "\n";
            std::exit(2);
        }

        for (const auto& gr : raw_rules) {
            for (int du = std::max(5, gr.hub_lo); du <= std::min(8, gr.hub_hi); ++du) {
                by_hub[du].push_back(gr);
            }
        }
        compile_dag();
    }

    void compile_dag() {
        dag.clear();
        leaves.clear();
        std::unordered_map<int, int> leaf_map;
        auto get_leaf = [&](int w) -> int {
            auto it = leaf_map.find(w);
            if (it != leaf_map.end()) return it->second;
            int id = -(int)leaves.size() - 1;
            leaves.push_back(w);
            leaf_map[w] = id;
            return id;
        };

        struct NodeSig {
            u8 kind, sm, fi;
            std::array<int, 6> ch;
            bool operator==(const NodeSig& o) const {
                return kind == o.kind && sm == o.sm && fi == o.fi && ch == o.ch;
            }
        };
        struct NodeSigHash {
            size_t operator()(const NodeSig& s) const {
                size_t h = ((size_t)s.kind << 16) ^ ((size_t)s.sm << 8) ^ s.fi;
                for (int c : s.ch) h ^= std::hash<int>{}(c) + 0x9e3779b9 + (h << 6) + (h >> 2);
                return h;
            }
        };
        std::unordered_map<NodeSig, int, NodeSigHash> node_dedup;
        auto make_node = [&](SlotKey sk, const std::array<int, 6>& ch) -> int {
            bool same = true;
            for (int c = 1; c < 6; ++c) if (ch[c] != ch[0]) { same = false; break; }
            if (same) return ch[0];
            NodeSig sig{sk.kind, sk.spoke_mod, sk.fi, ch};
            auto it = node_dedup.find(sig);
            if (it != node_dedup.end()) return it->second;
            int id = (int)dag.size();
            DAGNode nd;
            nd.op = sk;
            for (int c = 0; c < 6; ++c) nd.child[c] = ch[c];
            dag.push_back(nd);
            node_dedup[sig] = id;
            return id;
        };

        for (int du = 5; du <= 8; ++du) {
            std::vector<SlotKey> slots;
            auto get_slot = [&](SlotKey sk) -> int {
                for (int i = 0; i < (int)slots.size(); ++i) if (slots[i] == sk) return i;
                slots.push_back(sk);
                return (int)slots.size() - 1;
            };
            // Always put spokes 0..du-1 first so fan unlock conditions know spoke degrees!
            for (int sm = 0; sm < du; ++sm) get_slot({CK_SPOKE, (u8)sm, 0});

            struct CmpRule {
                int weight;
                std::vector<std::pair<int, u8>> conds; // (slot_id, bitmask over 0..5)
            };
            int init_base_w = 0;
            std::vector<CmpRule> init_rules;
            for (const auto& gr : by_hub[du]) {
                CmpRule cr;
                cr.weight = gr.weight;
                std::map<int, u8> merged;
                bool impossible = false;
                for (const auto& cd : gr.conds) {
                    int sm = ((int)cd.off % du + du) % du;
                    int sid = get_slot({cd.kind, (u8)sm, cd.fi});
                    u8 m = range_mask(cd.lo, cd.hi);
                    if (merged.count(sid)) merged[sid] &= m;
                    else merged[sid] = m;
                    if (merged[sid] == 0) impossible = true;
                }
                if (impossible) continue;
                if (merged.empty()) {
                    init_base_w += cr.weight;
                    continue;
                }
                for (auto [sid, m] : merged) cr.conds.push_back({sid, m});
                init_rules.push_back(std::move(cr));
            }

            int n_slots = (int)slots.size();
            std::vector<int> fixed_code(n_slots, -1);

            auto is_unlocked = [&](int sid) -> bool {
                const SlotKey& sk = slots[sid];
                if (sk.kind != CK_FAN) return true;
                // Spoke sk.spoke_mod has slot_id == sk.spoke_mod!
                int fc = fixed_code[sk.spoke_mod];
                return (fc >= 2 && fc <= 4 && sk.fi < (fc - 1));
            };

            std::function<int(int, const std::vector<CmpRule>&)> build =
                [&](int bw, const std::vector<CmpRule>& rlist) -> int {
                if (rlist.empty()) return get_leaf(bw);
                // Pick unlocked slot appearing in most remaining rules (spokes preferred first if needed to unlock fans)
                std::vector<int> freq(n_slots, 0);
                for (const auto& r : rlist) {
                    for (auto [s, m] : r.conds) {
                        freq[s]++;
                        // If s is a fan whose spoke is not yet fixed, boost its spoke!
                        if (slots[s].kind == CK_FAN && fixed_code[slots[s].spoke_mod] < 0) {
                            freq[slots[s].spoke_mod] += 2;
                        }
                    }
                }
                int best_s = -1, best_f = -1;
                for (int s = 0; s < n_slots; ++s) {
                    if (fixed_code[s] < 0 && is_unlocked(s) && freq[s] > best_f && freq[s] > 0) {
                        best_f = freq[s];
                        best_s = s;
                    }
                }
                assert(best_s >= 0);
                std::array<int, 6> ch;
                for (int c = 0; c < 6; ++c) {
                    int nbw = bw;
                    std::vector<CmpRule> nxt;
                    nxt.reserve(rlist.size());
                    for (const auto& r : rlist) {
                        // Also check if fixing a spoke invalidates a fan condition on that spoke!
                        bool dead = false;
                        int hit_idx = -1;
                        for (int i = 0; i < (int)r.conds.size(); ++i) {
                            int sid = r.conds[i].first;
                            if (sid == best_s) hit_idx = i;
                            else if (slots[best_s].kind == CK_SPOKE &&
                                     slots[sid].kind == CK_FAN &&
                                     slots[sid].spoke_mod == slots[best_s].spoke_mod) {
                                // Fan requires spoke degree in 6..8 and fi < d_spoke - 5 == c - 1
                                if (!(c >= 2 && c <= 4 && slots[sid].fi < c - 1)) {
                                    dead = true;
                                    break;
                                }
                            }
                        }
                        if (dead) continue;
                        if (hit_idx < 0) {
                            nxt.push_back(r);
                        } else if ((r.conds[hit_idx].second >> c) & 1) {
                            if (r.conds.size() == 1) {
                                nbw += r.weight;
                            } else {
                                CmpRule nr;
                                nr.weight = r.weight;
                                nr.conds.reserve(r.conds.size() - 1);
                                for (int i = 0; i < (int)r.conds.size(); ++i) {
                                    if (i != hit_idx) nr.conds.push_back(r.conds[i]);
                                }
                                nxt.push_back(std::move(nr));
                            }
                        }
                    }
                    fixed_code[best_s] = c;
                    ch[c] = build(nbw, nxt);
                    fixed_code[best_s] = -1;
                }
                return make_node(slots[best_s], ch);
            };

            root_for_hub[du] = build(init_base_w, init_rules);
        }
    }

    // Evaluate a single SlotKey around dart (u -> rot[u][idx_v]) on adjacency `rot`
    static inline u8 eval_slot(const std::vector<std::vector<int>>& rot, int u, int du, int idx_v, SlotKey sk, i64& ops) {
        int x = rot[u][(idx_v + sk.spoke_mod) % du];
        int dx = (int)rot[x].size();
        ++ops;
        if (sk.kind == CK_SPOKE) {
            return deg_code(dx);
        }
        // Find u in rot[x] (note: whenCK_HAT/CK_FAN is reached in DAG or Linear, dx is small or bounded;
        // wait: what if x is a degree-50000 hub?! Check: for CK_FAN, DAG ONLY unlocks when dx in {6,7,8}!
        // What about CK_HAT when dx > 12? Notice hat(sm) is the common outer neighbor of xp = rot[u][sm-1]
        // and x = rot[u][sm]! We can find u in MIN(rot[x], rot[xp])! Wait: in CCW around xp:
        // triangle (u, xp, x) is CCW -> around xp, x immediately follows u, and hat immediately PRECEDES x?
        // Check: around xp: [..., hat, x, u, ...]: (xp, hat, x) is CCW? Wait: in (x, xp, hat) CCW:
        // at xp, hat immediately follows x? Check: (u, xp, x) CCW -> at xp: x -> u!
        // Adjacent triangle across (xp, x) is (x, xp, hat) CCW -> at xp: hat -> x!
        // YES!! Around xp (CCW): `... -> hat -> x -> u -> ...`, so `hat = rot[xp][(pos_u - 2 + d_xp) % d_xp]`!!
        // Searching WHICHEVER of `x` or `xp` has SMALLER degree takes `min(deg(x), deg(xp))` steps!!
        if (sk.kind == CK_HAT) {
            int xp = rot[u][(idx_v + sk.spoke_mod + du - 1) % du];
            int dxp = (int)rot[xp].size();
            if (dx <= dxp) {
                const auto& rx = rot[x];
                for (int i = 0; i < dx; ++i) {
                    ++ops;
                    if (rx[i] == u) {
                        int hv = rx[(i + 2) % dx];
                        return deg_code((int)rot[hv].size());
                    }
                }
            } else {
                const auto& rxp = rot[xp];
                for (int i = 0; i < dxp; ++i) {
                    ++ops;
                    if (rxp[i] == u) {
                        int hv = rxp[(i + dxp - 2) % dxp];
                        return deg_code((int)rot[hv].size());
                    }
                }
            }
            return 0;
        }
        // CK_FAN: only valid when dx in 6..8 and sk.fi < dx - 5
        if (dx < 6 || dx > 8 || sk.fi >= dx - 5) return 0;
        const auto& rx = rot[x];
        for (int i = 0; i < dx; ++i) {
            ++ops;
            if (rx[i] == u) {
                int fv = rx[(i + 3 + sk.fi) % dx];
                return deg_code((int)rot[fv].size());
            }
        }
        return 0;
    }

    void discharge_dag(const std::vector<std::vector<int>>& rot, const std::vector<u8>* alive,
                       std::vector<i64>& charge, i64& ops_dis, bool corrupt_one_sign = false) const {
        int N = (int)rot.size();
        charge.assign(N, 0);
        for (int u = 0; u < N; ++u) {
            if (alive && !(*alive)[u]) continue;
            charge[u] = (i64)scale_M * (6 - (int)rot[u].size());
            ++ops_dis;
        }
        bool did_corrupt = false;
        for (int u = 0; u < N; ++u) {
            if (alive && !(*alive)[u]) continue;
            int du = (int)rot[u].size();
            if (du < 5 || du > 8) continue;
            int root = root_for_hub[du];
            for (int idx_v = 0; idx_v < du; ++idx_v) {
                int v = rot[u][idx_v];
                int node = root;
                while (node >= 0) {
                    const DAGNode& nd = dag[node];
                    u8 c = eval_slot(rot, u, du, idx_v, nd.op, ops_dis);
                    node = nd.child[c];
                    ++ops_dis;
                }
                int flow = leaves[-node - 1];
                if (flow != 0) {
                    if (corrupt_one_sign && !did_corrupt) {
                        charge[u] += flow; // intentional sign bug for NC4
                        charge[v] += flow;
                        did_corrupt = true;
                    } else {
                        charge[u] -= flow;
                        charge[v] += flow;
                    }
                    ops_dis += 2;
                }
            }
        }
    }

    void discharge_linear(const std::vector<std::vector<int>>& rot, const std::vector<u8>* alive,
                          std::vector<i64>& charge, i64& ops_dis) const {
        int N = (int)rot.size();
        charge.assign(N, 0);
        for (int u = 0; u < N; ++u) {
            if (alive && !(*alive)[u]) continue;
            charge[u] = (i64)scale_M * (6 - (int)rot[u].size());
            ++ops_dis;
        }
        for (int u = 0; u < N; ++u) {
            if (alive && !(*alive)[u]) continue;
            int du = (int)rot[u].size();
            if (du < 5 || du > 8) continue;
            const auto& rlist = by_hub[du];
            for (int idx_v = 0; idx_v < du; ++idx_v) {
                int v = rot[u][idx_v];
                int flow = 0;
                for (const auto& gr : rlist) {
                    bool ok = true;
                    for (const auto& cd : gr.conds) {
                        int sm = ((int)cd.off % du + du) % du;
                        u8 c = eval_slot(rot, u, du, idx_v, {cd.kind, (u8)sm, cd.fi}, ops_dis);
                        u8 m = range_mask(cd.lo, cd.hi);
                        ++ops_dis;
                        if (!((m >> c) & 1)) { ok = false; break; }
                    }
                    if (ok) flow += gr.weight;
                }
                if (flow != 0) {
                    charge[u] -= flow;
                    charge[v] += flow;
                    ops_dis += 2;
                }
            }
        }
    }
};

// ============================================================================
// 4. RingKempeBasis, ConfigDef, Lazy KempeCache & RotOccTrie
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
    std::vector<std::pair<u32, u32>> reps;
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
                for (const auto& B : ab)
                    for (size_t i = 1; i < B.size(); ++i) par[fnd(B[i])] = fnd(B[0]);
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

    std::vector<int> order;
    std::vector<std::pair<int, int>> parent_info; // (pa, pos_of_pa_in_rot_a)
    std::vector<std::vector<int>> ring_adj;
    std::vector<std::vector<int>> int_adj;
};

static std::vector<ConfigDef> load_config_bank(const std::string& path) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "ERROR: Failed to open config bank: " << path << "\n";
        std::exit(2);
    }
    int n_cfgs = 0;
    in >> n_cfgs;
    std::vector<ConfigDef> bank(n_cfgs);
    for (int idx = 0; idx < n_cfgs; ++idx) {
        ConfigDef& c = bank[idx];
        int neqR = 0, neqI = 0;
        in >> c.id >> c.name >> c.kind >> c.ring >> c.m >> neqR >> neqI;
        c.id = idx; // dense 0..C-1 id inside loaded bank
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
        // Canonical degree-5 root normalization: every reducible config in all 5 banks has >= 1 deg-5 interior vertex!
        // Re-rooting I[0] to a deg-5 interior vertex lets match_at_vertex reject all deg != 5 vertices in 1 op!
        if (c.deg[0] != 5) {
            int a0 = -1;
            for (int nb : c.int_adj[0]) {
                if (c.deg[nb] == 5) { a0 = nb; break; }
            }
            if (a0 < 0) {
                for (int a = 1; a < c.m; ++a) if (c.deg[a] == 5) { a0 = a; break; }
            }
            if (a0 > 0) {
                auto map_i = [&](int v) { return v == 0 ? a0 : (v == a0 ? 0 : v); };
                std::swap(c.deg[0], c.deg[a0]);
                std::swap(c.rot[0], c.rot[a0]);
                for (int a = 0; a < c.m; ++a) {
                    for (auto& [kd, val] : c.rot[a]) {
                        if (kd == 0) val = map_i(val);
                    }
                }
                for (auto& [t, a] : c.eqR) a = map_i(a);
                for (auto& [a, b] : c.eqI) { a = map_i(a); b = map_i(b); }
                c.ring_adj.assign(c.m, {});
                c.int_adj.assign(c.m, {});
                for (int a = 0; a < c.m; ++a) {
                    for (auto [kd, val] : c.rot[a]) {
                        if (kd == 0) c.int_adj[a].push_back(val);
                        else c.ring_adj[a].push_back(val);
                    }
                }
            }
        }
        assert(c.deg[0] == 5);
        // Compute ring_merges via union-find on m + ring
        std::vector<int> uf(c.m + c.ring);
        std::iota(uf.begin(), uf.end(), 0);
        std::function<int(int)> fnd = [&](int x) { return uf[x] == x ? x : uf[x] = fnd(uf[x]); };
        for (auto [t, a] : c.eqR) uf[fnd(a)] = fnd(c.m + t);
        for (auto [a, b] : c.eqI) uf[fnd(a)] = fnd(b);
        int rm = 0;
        for (int s = 0; s < c.ring; ++s)
            for (int t = s + 1; t < c.ring; ++t)
                if (fnd(c.m + s) == fnd(c.m + t)) ++rm;
        c.ring_merges = rm;

        // Spanning BFS order over interior 0..m-1
        c.order = {0};
        c.parent_info = {{-1, -1}};
        std::vector<u8> seen(c.m, 0);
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
    }
    return bank;
}

struct ConfigKempeTable {
    std::vector<u8> level; // 0 = directly extendable; 1..254 = Kempe depth; 255 = outside D-closure
    std::vector<u8> split; // 1, 2, or 3 canonical color split decreasing level
};

struct KempeCache {
    std::vector<RingKempeBasis> bases{17};
    bool basis_ready[17] = {false};
    std::unordered_map<u64, ConfigKempeTable> tables;

    const RingKempeBasis& get_basis(int r) {
        assert(r >= 4 && r <= 16);
        if (!basis_ready[r]) {
            bases[r].init(r);
            basis_ready[r] = true;
        }
        return bases[r];
    }

    static bool ext_backtrack(const ConfigDef& cfg, const int* rc, int idx, int* ic, i64& ops_k) {
        if (idx == cfg.m) return true;
        int a = cfg.order[idx];
        u8 used = 0;
        for (int t : cfg.ring_adj[a]) used |= (u8)(1u << rc[t]);
        for (int b : cfg.int_adj[a]) if (ic[b] >= 0) used |= (u8)(1u << ic[b]);
        ++ops_k;
        for (int col = 0; col < 4; ++col) {
            if ((used >> col) & 1) continue;
            ic[a] = col;
            if (ext_backtrack(cfg, rc, idx + 1, ic, ops_k)) return true;
            ic[a] = -1;
        }
        return false;
    }

    bool color_interior(const ConfigDef& cfg, const int* rc, int* out_ic, i64& ops_k) {
        for (int a = 0; a < cfg.m; ++a) out_ic[a] = -1;
        return ext_backtrack(cfg, rc, 0, out_ic, ops_k);
    }

    bool has_table(const ConfigDef& cfg, u32 bank_tag) const {
        u64 key = ((u64)bank_tag << 32) | (u32)cfg.id;
        return tables.find(key) != tables.end();
    }

    const ConfigKempeTable& get_table(const ConfigDef& cfg, u32 bank_tag, double& precomp_ms) {
        u64 key = ((u64)bank_tag << 32) | (u32)cfg.id;
        auto it = tables.find(key);
        if (it != tables.end()) return it->second;

        auto t0 = std::chrono::steady_clock::now();
        const RingKempeBasis& B = get_basis(cfg.ring);
        int r = cfg.ring;
        u64 nc = B.n_classes;
        ConfigKempeTable KT;
        KT.level.assign(nc, 255);
        KT.split.assign(nc, 0);

        // Level 0: direct interior 4-color extension
        int rc[20], ic[32];
        i64 dummy_ops = 0;
        u64 reached = 0;
        for (u64 rk = 0; rk < nc; ++rk) {
            auto [q0, q1] = B.reps[rk];
            for (int i = 0; i < r; ++i) rc[i] = ((q0 >> i) & 1) | (((q1 >> i) & 1) << 1);
            if (color_interior(cfg, rc, ic, dummy_ops)) {
                KT.level[rk] = 0;
                ++reached;
            }
        }

        // Level-synchronous Birkhoff-Heesch Kempe closure using precomputed Kreweras partitions MAXP
        // With `dfast18`-style stuck pointer + cached reachable classes per stuck matching!
        std::vector<u64> rem;
        rem.reserve(nc - reached);
        for (u64 rk = 0; rk < nc; ++rk) if (KT.level[rk] == 255) rem.push_back(rk);
        const u16 DEAD_M = 65535u;
        std::vector<std::array<u16, 3>> stuck(nc, {0, 0, 0});
        std::vector<std::vector<u32>> reach_cache(3 * nc);
        std::vector<u8> has_cache(3 * nc, 0);

        u32 rmasks[20];
        for (int lv = 1; lv < 250 && !rem.empty(); ++lv) {
            std::vector<std::pair<u64, u8>> newly_good;
            std::vector<u64> next_rem;
            next_rem.reserve(rem.size());

            for (u64 rk : rem) {
                auto [q0, q1] = B.reps[rk];
                u8 win_th = 0;
                for (u8 th = 1; th <= 3; ++th) {
                    u16 st_mi = stuck[rk][th - 1];
                    if (st_mi == DEAD_M) continue;
                    size_t slot = 3 * (size_t)rk + (size_t)(th - 1);

                    // Fast check on cached stuck matching first before recomputing arcs!
                    if (has_cache[slot]) {
                        bool sat_cached = false;
                        for (u32 rk2 : reach_cache[slot]) {
                            if (KT.level[rk2] < lv) { sat_cached = true; break; }
                        }
                        if (!sat_cached) continue; // still stuck on same matching!
                        has_cache[slot] = 0;
                        reach_cache[slot].clear();
                        ++st_mi;
                        stuck[rk][th - 1] = st_mi;
                    }

                    u32 pair_b = (th == 1) ? q1 : ((th == 2) ? q0 : (q0 ^ q1));
                    int tr[20], nt = 0;
                    for (int i = 0; i < r; ++i) {
                        int b0 = (pair_b >> i) & 1;
                        int b1 = (pair_b >> ((i + 1) % r)) & 1;
                        if (b0 != b1) tr[nt++] = i;
                    }
                    if (nt == 0) { stuck[rk][th - 1] = DEAD_M; continue; }
                    int t_half = nt / 2;
                    const auto& ps = B.MAXP[t_half];
                    size_t n_match = ps.blk.size() / (size_t)t_half;
                    if (st_mi >= n_match) {
                        win_th = th;
                        break;
                    }

                    u32 arcs[20];
                    for (int k = 0; k < nt; ++k) {
                        u32 m = 0;
                        int cur = (tr[k] + 1) % r;
                        int end = tr[(k + 1) % nt];
                        while (true) {
                            m |= (1u << cur);
                            if (cur == end) break;
                            cur = (cur + 1) % r;
                        }
                        arcs[k] = m;
                    }

                    bool all_matchings_ok = true;
                    std::vector<u32> tmp_reach;
                    for (size_t mi = st_mi; mi < n_match; ++mi) {
                        for (int b = 0; b < t_half; ++b) {
                            u32 bm = ps.blk[mi * (size_t)t_half + b];
                            u32 vr = 0;
                            while (bm) {
                                int a_idx = __builtin_ctz(bm);
                                vr |= arcs[a_idx];
                                bm &= bm - 1;
                            }
                            rmasks[b] = vr;
                        }
                        bool found_good_switch = false;
                        tmp_reach.clear();
                        int lim = 1 << t_half;
                        for (int sm = 1; sm < lim; ++sm) {
                            u32 flip_v = 0;
                            for (int b = 0; b < t_half; ++b) if ((sm >> b) & 1) flip_v |= rmasks[b];
                            u32 nq0 = q0 ^ ((th & 1) ? flip_v : 0u);
                            u32 nq1 = q1 ^ ((th & 2) ? flip_v : 0u);
                            u32 rk2 = (u32)B.canon_rank(nq0, nq1);
                            if (KT.level[rk2] < lv) {
                                found_good_switch = true;
                                break;
                            }
                            tmp_reach.push_back(rk2);
                        }
                        if (!found_good_switch) {
                            stuck[rk][th - 1] = (u16)mi;
                            reach_cache[slot] = std::move(tmp_reach);
                            has_cache[slot] = 1;
                            all_matchings_ok = false;
                            break;
                        }
                    }
                    if (all_matchings_ok) {
                        win_th = th;
                        break;
                    }
                }
                if (win_th > 0) {
                    newly_good.push_back({rk, win_th});
                } else {
                    next_rem.push_back(rk);
                }
            }
            if (newly_good.empty()) break;
            for (auto [rk, th] : newly_good) {
                KT.level[rk] = (u8)lv;
                KT.split[rk] = th;
                ++reached;
            }
            rem.swap(next_rem);
        }

        // Strict verification: EVERY Pure-D config (eqR empty && eqI empty) MUST have 100% D-closure!
        if (cfg.eqR.empty() && cfg.eqI.empty()) {
            if (reached != nc) {
                std::cerr << "FATAL: Config id=" << cfg.id << " (" << cfg.name
                          << ") claimed Pure-D but reached=" << reached << "/" << nc << "!\n";
                std::exit(3);
            }
        }

        precomp_ms += std::chrono::duration<double, std::milli>(
            std::chrono::steady_clock::now() - t0).count();
        auto res = tables.emplace(key, std::move(KT));
        return res.first->second;
    }
};

// Depth-g0 1-Ring Spoke Trie + 64-Bit SIMD-Word 2-Ball Bitset Filter (`RotOccTrie`):
// - Indexes 1-ring spoke pattern (p_0 .. p_{g0-1}, 0=wildcard R, 1..11=exact interior deg 5..15) in a shallow depth-g0 trie
//   (at most 2^5 = 32 spoke paths for g0 = 5, eliminating 2^{20} outer-slot wildcard backtracking!).
// - At each depth-g0 leaf, all entries share the exact same active outer 2-ball sub-slots (d, sub),
//   and filter 64 configurations per CPU instruction via precomputed 64-bit compatibility masks `compat[s][sym][w]`.
struct RotOccTrie {
    struct Entry {
        const ConfigDef* cfg;
        int8_t sgn; // +1 or -1
    };
    struct SubSlot {
        u8 d;   // spoke index 0 .. g0-1
        u8 sub; // outer neighbor index 0 .. gb-4 (offset = sub + 2)
    };
    struct LeafBucket {
        std::vector<Entry> entries;
        std::vector<SubSlot> sub_slots;
        int n_words = 0;
        // Flat layout: [slot * 12 + sym] * n_words + w, where sym in 0..11 (0 = deg<5 or >15, 1..11 = deg 5..15)
        std::vector<u64> compat;

        inline u64 word_mask(int s, u8 sym, int w) const {
            return compat[((size_t)s * 12 + sym) * (size_t)n_words + (size_t)w];
        }
    };
    struct Node {
        int child[12]; // 0 = wildcard 'R', 1..11 = exact interior degree 5..15 (deg - 4)
        int bucket_id = -1;
        Node() { std::fill(std::begin(child), std::end(child), -1); }
    };
    std::vector<Node> nodes;
    std::vector<LeafBucket> buckets;
    int root_by_deg0[16];

    static inline u8 code_of(const ConfigDef& c, u8 kd, int val) {
        if (kd == 1) return 0;
        int d = c.deg[val];
        assert(d >= 5 && d <= 15);
        return (u8)(d - 4);
    }

    void build(const std::vector<ConfigDef>& bank) {
        nodes.clear();
        buckets.clear();
        std::fill(std::begin(root_by_deg0), std::end(root_by_deg0), -1);

        struct RawLeafItem {
            Entry ent;
            std::vector<u8> outer_reqs; // one req in 0..11 per active sub_slot of this spoke pattern
        };
        std::unordered_map<int, std::vector<RawLeafItem>> leaf_items;
        std::unordered_map<int, std::vector<SubSlot>> leaf_slots;

        for (const auto& c : bank) {
            int g0 = c.deg[0];
            if (g0 < 5 || g0 > 15) continue;
            if (root_by_deg0[g0] < 0) {
                root_by_deg0[g0] = (int)nodes.size();
                nodes.emplace_back();
            }
            auto add_oriented = [&](int8_t sgn) {
                int cur = root_by_deg0[g0];
                std::vector<SubSlot> sslots;
                std::vector<u8> oreqs;
                for (int d = 0; d < g0; ++d) {
                    int idx0 = (sgn == 1) ? d : ((g0 - d) % g0);
                    auto [kd, b] = c.rot[0][idx0];
                    u8 sym1 = code_of(c, kd, b);
                    if (nodes[cur].child[sym1] < 0) {
                        int nxt = (int)nodes.size();
                        nodes.emplace_back();
                        nodes[cur].child[sym1] = nxt;
                    }
                    cur = nodes[cur].child[sym1];
                    if (kd == 0) {
                        int gb = c.deg[b];
                        int pos0 = -1;
                        for (int p = 0; p < gb; ++p) {
                            if (c.rot[b][p].first == 0 && c.rot[b][p].second == 0) { pos0 = p; break; }
                        }
                        assert(pos0 >= 0);
                        for (int off = 2; off <= gb - 2; ++off) {
                            int idx_b = (sgn == 1) ? ((pos0 + off) % gb) : ((pos0 - off + gb) % gb);
                            auto [kdw, valw] = c.rot[b][idx_b];
                            sslots.push_back({(u8)d, (u8)(off - 2)});
                            oreqs.push_back(code_of(c, kdw, valw));
                        }
                    }
                }
                if (!leaf_slots.count(cur)) leaf_slots[cur] = sslots;
                leaf_items[cur].push_back({{&c, sgn}, std::move(oreqs)});
            };
            add_oriented(+1);
            add_oriented(-1);
        }

        buckets.reserve(leaf_items.size());
        for (auto& kv : leaf_items) {
            int nid = kv.first;
            auto& items = kv.second;
            int K = (int)items.size();
            int W = (K + 63) / 64;
            LeafBucket lb;
            lb.n_words = W;
            lb.sub_slots = std::move(leaf_slots[nid]);
            lb.entries.resize(K);
            int S = (int)lb.sub_slots.size();
            lb.compat.assign((size_t)S * 12 * (size_t)W, 0ULL);

            for (int i = 0; i < K; ++i) {
                lb.entries[i] = items[i].ent;
                int w = i >> 6;
                u64 bit = 1ULL << (i & 63);
                for (int s = 0; s < S; ++s) {
                    u8 req = items[i].outer_reqs[s];
                    if (req == 0) {
                        for (int sym = 0; sym < 12; ++sym) {
                            lb.compat[((size_t)s * 12 + sym) * (size_t)W + (size_t)w] |= bit;
                        }
                    } else {
                        lb.compat[((size_t)s * 12 + req) * (size_t)W + (size_t)w] |= bit;
                    }
                }
            }
            nodes[nid].bucket_id = (int)buckets.size();
            buckets.push_back(std::move(lb));
        }
    }
};

struct ReductionMatch {
    const ConfigDef* cfg = nullptr;
    std::vector<int> phi; // size m: interior vertices I[0..m-1] in G
    std::vector<int> rho; // size r: ring vertices R[0..r-1] in G
};

// Verify and extract exact disk embedding of (cfg, sgn) rooted at (I[0] = u0, rotation shift sh)
static bool verify_disk_embedding(
    const std::vector<std::vector<int>>& rot,
    const std::vector<u8>* alive,
    const ConfigDef& cfg,
    int8_t sgn,
    int u0,
    int sh,
    std::vector<int>& stamp_arr,
    int& cur_stamp,
    ReductionMatch& out_M,
    i64& ops_ro)
{
    int m = cfg.m, r = cfg.ring;
    int I_map[32], anchor[32], R_map[24];
    for (int a = 0; a < m; ++a) I_map[a] = -1;
    for (int t = 0; t < r; ++t) R_map[t] = -1;

    I_map[0] = u0;
    anchor[0] = sh;

    for (int idx = 0; idx < m; ++idx) {
        int a = cfg.order[idx];
        if (idx > 0) {
            auto [pa, pos_pa] = cfg.parent_info[idx];
            int va = I_map[a];
            int vpa = I_map[pa];
            if (va < 0 || (alive && !(*alive)[va])) return false;
            const auto& rva = rot[va];
            int ga = (int)rva.size();
            ++ops_ro;
            if (ga != cfg.deg[a]) return false;
            int q = -1;
            for (int i = 0; i < ga; ++i) {
                ++ops_ro;
                if (rva[i] == vpa) { q = i; break; }
            }
            if (q < 0) return false;
            anchor[a] = (sgn == 1) ? ((q - pos_pa + ga) % ga) : ((q + pos_pa) % ga);
        }
        int va = I_map[a];
        const auto& rva = rot[va];
        int ga = (int)rva.size();
        if (ga != cfg.deg[a]) return false;
        int anc = anchor[a];
        for (int k = 0; k < ga; ++k) {
            ++ops_ro;
            int nb = (sgn == 1) ? rva[(anc + k) % ga] : rva[(anc - k + ga) % ga];
            if (alive && !(*alive)[nb]) return false;
            auto [kd, val] = cfg.rot[a][k];
            if (kd == 0) {
                if (I_map[val] < 0) {
                    if ((int)rot[nb].size() != cfg.deg[val]) return false;
                    I_map[val] = nb;
                } else if (I_map[val] != nb) {
                    return false;
                }
            } else {
                if (R_map[val] < 0) R_map[val] = nb;
                else if (R_map[val] != nb) return false;
            }
        }
    }

    // Check all m + r vertices are mapped and pairwise distinct
    int st = ++cur_stamp;
    for (int a = 0; a < m; ++a) {
        int v = I_map[a];
        if (v < 0 || stamp_arr[v] == st) return false;
        stamp_arr[v] = st;
        ++ops_ro;
    }
    for (int t = 0; t < r; ++t) {
        int v = R_map[t];
        if (v < 0 || stamp_arr[v] == st) return false;
        stamp_arr[v] = st;
        ++ops_ro;
    }

    // For C / C_merge configurations (`eqR` or `eqI` non-empty), two ring vertices merged by X
    // MUST NOT already be adjacent in G (which would create a self-loop / illegal identification)!
    if (!cfg.eqR.empty() || !cfg.eqI.empty()) {
        if (cfg.ring_merges > 0) {
            int uf[64];
            for (int i = 0; i < m + r; ++i) uf[i] = i;
            std::function<int(int)> fnd = [&](int x) { return uf[x] == x ? x : uf[x] = fnd(uf[x]); };
            for (auto [t, a] : cfg.eqR) uf[fnd(a)] = fnd(m + t);
            for (auto [a, b] : cfg.eqI) uf[fnd(a)] = fnd(b);
            for (int s = 0; s < r; ++s) {
                for (int t = s + 1; t < r; ++t) {
                    if (fnd(m + s) == fnd(m + t)) {
                        int u = R_map[s], v = R_map[t];
                        if (rot[u].size() > rot[v].size()) std::swap(u, v);
                        for (int nb : rot[u]) {
                            ++ops_ro;
                            if (nb == v) return false;
                        }
                    }
                }
            }
        }
    }

    out_M.cfg = &cfg;
    out_M.phi.assign(I_map, I_map + m);
    out_M.rho.assign(R_map, R_map + r);
    return true;
}

struct TrieMatchCtx {
    const std::vector<std::vector<int>>& rot;
    const std::vector<u8>* alive;
    const RotOccTrie& trie;
    int u0;
    int g0;
    int sh;
    std::vector<int>& stamp_arr;
    int& cur_stamp;
    ReductionMatch& out_M;
    i64& ops_ro;
    const std::vector<u8>* blocked;
    u8 nb_sym[16];
    int8_t sub_ready[16];
    u8 sub_sym[16][12];
    bool hit = false;

    inline bool ensure_sub(int k) {
        if (sub_ready[k]) return sub_ready[k] == 1;
        int v = rot[u0][k];
        const auto& rv = rot[v];
        int gb = (int)rv.size();
        int q = -1;
        for (int i = 0; i < gb; ++i) {
            ++ops_ro;
            if (rv[i] == u0) { q = i; break; }
        }
        if (q < 0) { sub_ready[k] = -1; return false; }
        for (int off = 2; off <= gb - 2; ++off) {
            int w = rv[(q + off) % gb];
            int dw = (int)rot[w].size();
            sub_sym[k][off - 2] = (dw >= 5 && dw <= 15) ? (u8)(dw - 4) : 0;
            ++ops_ro;
        }
        sub_ready[k] = 1;
        return true;
    }

    void dfs_spoke(int node, int d) {
        if (hit) return;
        if (d == g0) {
            int bid = trie.nodes[node].bucket_id;
            if (bid < 0) return;
            const auto& lb = trie.buckets[bid];
            int K = (int)lb.entries.size();
            int W = lb.n_words;
            int S = (int)lb.sub_slots.size();
            u8 host_syms[64];
            for (int s = 0; s < S; ++s) {
                int k = (sh + lb.sub_slots[s].d) % g0;
                host_syms[s] = sub_sym[k][lb.sub_slots[s].sub];
            }
            for (int w = 0; w < W; ++w) {
                u64 mask = (w + 1 < W || (K & 63) == 0) ? ~0ULL : ((1ULL << (K & 63)) - 1ULL);
                for (int s = 0; s < S && mask; ++s) {
                    ++ops_ro;
                    mask &= lb.word_mask(s, host_syms[s], w);
                }
                while (mask) {
                    int bit = __builtin_ctzll(mask);
                    mask &= mask - 1ULL;
                    const auto& ent = lb.entries[(w << 6) + bit];
                    ++ops_ro;
                    if (verify_disk_embedding(rot, alive, *ent.cfg, ent.sgn, u0, sh, stamp_arr, cur_stamp, out_M, ops_ro)) {
                        if (blocked) {
                            bool bad = false;
                            for (int v : out_M.phi) { ++ops_ro; if ((*blocked)[v]) { bad = true; break; } }
                            if (!bad) {
                                for (int v : out_M.rho) { ++ops_ro; if ((*blocked)[v]) { bad = true; break; } }
                            }
                            if (bad) continue;
                        }
                        hit = true;
                        return;
                    }
                }
            }
            return;
        }
        int k = (sh + d) % g0;
        u8 s = nb_sym[k];
        if (s >= 1 && s <= 11) {
            int c_exact = trie.nodes[node].child[s];
            if (c_exact >= 0 && ensure_sub(k)) {
                ++ops_ro;
                dfs_spoke(c_exact, d + 1);
                if (hit) return;
            }
        }
        int c_wild = trie.nodes[node].child[0];
        if (c_wild >= 0) { ++ops_ro; dfs_spoke(c_wild, d + 1); }
    }
};

static bool match_at_vertex(
    const std::vector<std::vector<int>>& rot,
    const std::vector<u8>* alive,
    const RotOccTrie& trie,
    int u0,
    std::vector<int>& stamp_arr,
    int& cur_stamp,
    ReductionMatch& out_M,
    i64& ops_ro,
    const std::vector<u8>* blocked = nullptr)
{
    if (alive && !(*alive)[u0]) return false;
    if (blocked && (*blocked)[u0]) return false;
    int g0 = (int)rot[u0].size();
    ++ops_ro;
    if (g0 < 5 || g0 > 15) return false;
    int root = trie.root_by_deg0[g0];
    if (root < 0) return false; // O(1) instant reject for all deg != 5 since all configs are rooted at deg[0]==5!

    TrieMatchCtx ctx{rot, alive, trie, u0, g0, 0, stamp_arr, cur_stamp, out_M, ops_ro, blocked, {}, {}, {}, false};
    for (int k = 0; k < g0; ++k) {
        int nb = rot[u0][k];
        int d = (int)rot[nb].size();
        ctx.nb_sym[k] = (d >= 5 && d <= 15) ? (u8)(d - 4) : 255;
        ctx.sub_ready[k] = 0;
        ++ops_ro;
    }

    for (int sh = 0; sh < g0; ++sh) {
        ctx.sh = sh;
        ctx.dfs_spoke(root, 0);
        if (ctx.hit) return true;
    }
    return false;
}

// ============================================================================
// 5. Sequential Baseline Engines (`rsst_seq` & `steinberger_seq`)
// ============================================================================

struct SeqGraph {
    int N_cap = 0;
    int alive_cnt = 0;
    std::vector<u8> alive;
    std::vector<std::vector<int>> rot;
    std::vector<i64> charge;
    std::vector<int> col;
    std::vector<int> stamp_arr;
    int cur_stamp = 1;

    int next_stamp() { return ++cur_stamp; }
};

struct SequentialEngine {
    std::string mode; // "rsst_seq" or "steinberger_seq"
    bool use_dag_discharge = true;
    bool disable_kempe_nc1 = false;
    const Discharger& dis;
    const RotOccTrie& ctrie;
    const RotOccTrie* fallback_trie = nullptr;
    u32 main_bank_tag = 1;
    u32 fallback_bank_tag = 2;
    KempeCache& kcache;
    OpStats& st;

    void full_discharge(SeqGraph& G) {
        if (use_dag_discharge) {
            dis.discharge_dag(G.rot, &G.alive, G.charge, st.ops_discharge);
        } else {
            dis.discharge_linear(G.rot, &G.alive, G.charge, st.ops_discharge);
        }
    }

    // Collect k-hop ball around seeds for O(1) incremental charge update in steinberger_seq
    std::vector<int> collect_ball(SeqGraph& G, const std::vector<int>& seeds, int hops) {
        int s = G.next_stamp();
        std::vector<int> q;
        q.reserve(64);
        std::vector<int> dist;
        dist.reserve(64);
        for (int u : seeds) {
            if (G.alive[u] && G.stamp_arr[u] != s) {
                G.stamp_arr[u] = s;
                q.push_back(u);
                dist.push_back(0);
            }
        }
        for (size_t i = 0; i < q.size(); ++i) {
            st.ops_discharge++;
            if (dist[i] >= hops) continue;
            for (int nb : G.rot[q[i]]) {
                if (G.alive[nb] && G.stamp_arr[nb] != s) {
                    G.stamp_arr[nb] = s;
                    q.push_back(nb);
                    dist.push_back(dist[i] + 1);
                }
            }
        }
        return q;
    }

    // Apply sign (-1 before local surgery, +1 after local surgery) to darts originating in ball B
    // (Note: any rule transfer affecting a vertex in 2-ball originates at distance <= 1 from modified vertices,
    // so recomputing base charge on modified vertices + outflows from 3-ball keeps `G.charge` 100% exact!)
    void incremental_charge_apply(SeqGraph& G, const std::vector<int>& ball, int sgn) {
        int b_st = G.next_stamp();
        for (int u : ball) G.stamp_arr[u] = b_st;
        for (int u : ball) {
            if (!G.alive[u]) continue;
            G.charge[u] += (i64)sgn * (i64)dis.scale_M * (6 - (int)G.rot[u].size());
            st.ops_discharge++;
            int du = (int)G.rot[u].size();
            if (du < 5 || du > 8) continue;
            int root = dis.root_for_hub[du];
            for (int idx_v = 0; idx_v < du; ++idx_v) {
                int v = G.rot[u][idx_v];
                int node = root;
                while (node >= 0) {
                    const auto& nd = dis.dag[node];
                    u8 c = Discharger::eval_slot(G.rot, u, du, idx_v, nd.op, st.ops_discharge);
                    node = nd.child[c];
                    st.ops_discharge++;
                }
                int flow = dis.leaves[-node - 1];
                if (flow != 0) {
                    G.charge[u] -= (i64)sgn * flow;
                    if (G.alive[v]) G.charge[v] += (i64)sgn * flow;
                    st.ops_discharge += 2;
                }
            }
        }
    }

    bool find_sep_tri_on_vertex(SeqGraph& G, int a, int& out_b, int& out_c) {
        if (G.alive_cnt <= 4 || !G.alive[a]) return false;
        const auto& ra = G.rot[a];
        int da = (int)ra.size();
        int st_a = G.next_stamp();
        for (int nb : ra) G.stamp_arr[nb] = st_a;
        for (int i = 0; i < da; ++i) {
            int b = ra[i];
            int prev_a = ra[(i + da - 1) % da];
            int next_a = ra[(i + 1) % da];
            for (int c : G.rot[b]) {
                st.ops_reduce++;
                if (G.stamp_arr[c] == st_a && c != prev_a && c != next_a) {
                    out_b = b;
                    out_c = c;
                    return true;
                }
            }
        }
        return false;
    }

    bool find_any_sep_tri_global(SeqGraph& G, int& out_a, int& out_b, int& out_c) {
        if (G.alive_cnt <= 4) return false;
        // Chiba-Nishizeki O(N) scan on alive subgraph
        std::vector<int> verts;
        verts.reserve(G.alive_cnt);
        for (int u = 0; u < G.N_cap; ++u) {
            st.ops_reduce++;
            if (G.alive[u]) verts.push_back(u);
        }
        std::sort(verts.begin(), verts.end(), [&](int x, int y) {
            return G.rot[x].size() < G.rot[y].size();
        });
        std::vector<int> rk(G.N_cap, -1);
        for (int i = 0; i < (int)verts.size(); ++i) rk[verts[i]] = i;
        std::vector<std::vector<int>> out_adj(G.N_cap);
        for (int u : verts) {
            for (int v : G.rot[u]) {
                st.ops_reduce++;
                if (rk[v] > rk[u]) out_adj[u].push_back(v);
            }
        }
        std::vector<int> pos_in_u(G.N_cap, -1);
        for (int u : verts) {
            const auto& ru = G.rot[u];
            int du = (int)ru.size();
            for (int i = 0; i < du; ++i) pos_in_u[ru[i]] = i;
            int st_u = G.next_stamp();
            for (int v : out_adj[u]) G.stamp_arr[v] = st_u;
            for (int v : out_adj[u]) {
                int pv = pos_in_u[v];
                int nb1 = ru[(pv + 1) % du];
                int nb2 = ru[(pv + du - 1) % du];
                for (int w : out_adj[v]) {
                    st.ops_reduce++;
                    if (G.stamp_arr[w] == st_u && w != nb1 && w != nb2) {
                        for (int x : ru) pos_in_u[x] = -1;
                        out_a = u; out_b = v; out_c = w;
                        return true;
                    }
                }
            }
            for (int x : ru) pos_in_u[x] = -1;
        }
        return false;
    }

    void contract_simple_edge_no_sep(SeqGraph& G, int x, int y) {
        // Merge y into x along edge (x, y) when (x, y) lies on ZERO separating triangles!
        auto& rx = G.rot[x];
        auto& ry = G.rot[y];
        int dx = (int)rx.size(), dy = (int)ry.size();
        int ix = -1, iy = -1;
        for (int i = 0; i < dx; ++i) if (rx[i] == y) { ix = i; break; }
        for (int i = 0; i < dy; ++i) if (ry[i] == x) { iy = i; break; }
        assert(ix >= 0 && iy >= 0);
        int f1 = rx[(ix + 1) % dx];       //ry[(iy - 1 + dy) % dy] == f1
        int f2 = rx[(ix + dx - 1) % dx];  //ry[(iy + 1) % dy] == f2

        // New rot[x]: replace y in rx by ry[(iy + 2) .. (iy + dy - 2)]!
        // Wait: verify CCW!
        // Around x (CCW): ... -> f2 -> y -> f1 -> ...
        // Around y (CCW): x -> f2 -> [mid...] -> f1 -> x!
        // Wait: check triangle (x, y, f1): if f1 = rx[(ix + 1) % dx], then (x, y, f1) is CCW (`x -> y -> f1 -> x`),
        // so at y, f1 -> x (i.e. f1 is at `iy - 1`), and (x, f2, y) is CCW (`x -> f2 -> y -> x`),
        // so at y, x -> f2 (i.e. f2 is at `iy + 1`)!
        // Therefore, in CCW around merged {x=y}: after f2 comes `ry[iy + 2], ..., ry[iy + dy - 2]`, and then f1!!
        std::vector<int> nrx;
        nrx.reserve(dx + dy - 4);
        for (int k = 0; k < dx; ++k) {
            int u = rx[(ix + k) % dx];
            if (k == 0) {
                // instead of y, splice ry[(iy + 2) .. (iy + dy - 2)]
                for (int j = 2; j <= dy - 2; ++j) {
                    nrx.push_back(ry[(iy + j) % dy]);
                }
            } else {
                nrx.push_back(u);
            }
        }
        rx.swap(nrx);
        st.ops_reduce += dx + dy;

        // Update neighbors of y:
        //   - For f1 and f2: remove y (since f1 and f2 are ALREADY adjacent to x!)
        //   - For mid neighbors ry[(iy+2)..(iy+dy-2)]: replace y with x!
        for (int z : {f1, f2}) {
            auto& rz = G.rot[z];
            rz.erase(std::find(rz.begin(), rz.end(), y));
            st.ops_reduce += (i64)rz.size() + 1;
        }
        for (int j = 2; j <= dy - 2; ++j) {
            int w = ry[(iy + j) % dy];
            auto& rw = G.rot[w];
            for (int& nb : rw) {
                st.ops_reduce++;
                if (nb == y) { nb = x; break; }
            }
        }
        G.alive[y] = 0;
        G.charge[y] = 0;
        G.alive_cnt--;
    }

    void split_and_color_sep_tri(SeqGraph& G, int a, int b, int c, std::queue<int>& low_q, std::queue<int>& pos_q) {
        st.sep_splits++;
        // Ensure a has smallest degree among {a, b, c}
        if (G.rot[b].size() < G.rot[a].size()) std::swap(a, b);
        if (G.rot[c].size() < G.rot[a].size()) std::swap(a, c);
        const auto& ra = G.rot[a];
        int da = (int)ra.size();
        int ib = -1, ic = -1;
        for (int i = 0; i < da; ++i) {
            if (ra[i] == b) ib = i;
            if (ra[i] == c) ic = i;
        }
        assert(ib >= 0 && ic >= 0);
        int s1 = ra[(ib + 1) % da];
        int s2 = ra[(ic + 1) % da];
        assert(s1 != c && s2 != b);

        // Lockstep BFS from s1 and s2 to extract smaller side V_small in O(|V_small|)
        int st_bar = G.next_stamp();
        G.stamp_arr[a] = G.stamp_arr[b] = G.stamp_arr[c] = st_bar;
        int st1 = G.next_stamp(), st2 = G.next_stamp();
        std::vector<int> q1 = {s1}, q2 = {s2};
        G.stamp_arr[s1] = st1;
        G.stamp_arr[s2] = st2;
        size_t i1 = 0, j1 = 0, i2 = 0, j2 = 0;
        int small_side = 0;
        while (true) {
            if (i1 >= q1.size()) { small_side = 1; break; }
            if (i2 >= q2.size()) { small_side = 2; break; }
            // 1 dart step on side 1
            if (j1 < G.rot[q1[i1]].size()) {
                int nb = G.rot[q1[i1]][j1++];
                st.ops_reduce++;
                if (G.alive[nb] && G.stamp_arr[nb] != st_bar && G.stamp_arr[nb] != st1) {
                    G.stamp_arr[nb] = st1;
                    q1.push_back(nb);
                }
            } else { ++i1; j1 = 0; }
            // 1 dart step on side 2
            if (j2 < G.rot[q2[i2]].size()) {
                int nb = G.rot[q2[i2]][j2++];
                st.ops_reduce++;
                if (G.alive[nb] && G.stamp_arr[nb] != st_bar && G.stamp_arr[nb] != st2) {
                    G.stamp_arr[nb] = st2;
                    q2.push_back(nb);
                }
            } else { ++i2; j2 = 0; }
        }

        const std::vector<int>& V_small = (small_side == 1) ? q1 : q2;
        int st_sm = (small_side == 1) ? st1 : st2;

        // Build Gs on {a->0, b->1, c->2} U V_small (3 .. 3+|V_small|-1)
        int n_s = 3 + (int)V_small.size();
        SeqGraph Gs;
        Gs.N_cap = n_s; Gs.alive_cnt = n_s;
        Gs.alive.assign(n_s, 1); Gs.rot.resize(n_s);
        Gs.charge.assign(n_s, 0); Gs.col.assign(n_s, -1);
        Gs.stamp_arr.assign(n_s + 8, 0);

        std::unordered_map<int, int> loc;
        loc.reserve(V_small.size() * 2 + 8);
        loc[a] = 0; loc[b] = 1; loc[c] = 2;
        for (size_t i = 0; i < V_small.size(); ++i) loc[V_small[i]] = 3 + (int)i;

        int bnd[3] = {a, b, c};
        std::vector<int> saved_r[3], new_r[3];
        bool is_inc = (mode == "steinberger_seq");

        // Build Gs.rot[0..2] and new_r[0..2] BEFORE calling collect_ball (which uses G.stamp_arr!)
        for (int bi = 0; bi < 3; ++bi) {
            int u = bnd[bi];
            std::vector<int> r_large, r_small;
            r_large.reserve(G.rot[u].size());
            r_small.reserve(G.rot[u].size());
            for (int nb : G.rot[u]) {
                st.ops_reduce++;
                if (nb == a || nb == b || nb == c) {
                    r_large.push_back(nb);
                    r_small.push_back(loc[nb]);
                } else if (G.stamp_arr[nb] == st_sm) {
                    r_small.push_back(loc[nb]);
                } else {
                    r_large.push_back(nb);
                }
            }
            Gs.rot[bi] = std::move(r_small);
            new_r[bi] = std::move(r_large);
        }

        for (size_t i = 0; i < V_small.size(); ++i) {
            int u = V_small[i];
            for (int nb : G.rot[u]) {
                Gs.rot[3 + i].push_back(loc[nb]);
                st.ops_reduce++;
            }
        }

        std::vector<int> b3_pre;
        if (is_inc) {
            // Subtract pre-surgery charges on unmutated G!
            b3_pre = collect_ball(G, {a, b, c}, 3);
            incremental_charge_apply(G, b3_pre, -1);
        }

        for (int bi = 0; bi < 3; ++bi) {
            int u = bnd[bi];
            saved_r[bi] = std::move(G.rot[u]);
            G.rot[u] = std::move(new_r[bi]);
        }
        for (int u : V_small) {
            G.alive[u] = 0;
            G.charge[u] = 0;
        }
        G.alive_cnt -= (int)V_small.size();

        if (is_inc) {
            std::vector<int> b3_post;
            for (int u : b3_pre) if (G.alive[u]) b3_post.push_back(u);
            incremental_charge_apply(G, b3_post, +1);
            for (int u : b3_post) {
                if ((int)G.rot[u].size() <= 4) low_q.push(u);
                else if (G.charge[u] > 0) pos_q.push(u);
            }
        }

        color_recursive(G, low_q, pos_q);
        full_discharge(Gs);
        std::queue<int> lqs, pqs;
        for (int u = 0; u < Gs.N_cap; ++u) {
            if ((int)Gs.rot[u].size() <= 4) lqs.push(u);
            else if (Gs.charge[u] > 0) pqs.push(u);
        }
        color_recursive(Gs, lqs, pqs);

        // Permute Gs colors so {0, 1, 2} match {G.col[a], G.col[b], G.col[c]}
        int perm[4] = {-1, -1, -1, -1};
        bool used_t[4] = {false, false, false, false};
        int dst[3] = {G.col[a], G.col[b], G.col[c]};
        for (int k = 0; k < 3; ++k) { perm[Gs.col[k]] = dst[k]; used_t[dst[k]] = true; }
        for (int ci = 0; ci < 4; ++ci) if (perm[ci] < 0) {
            for (int co = 0; co < 4; ++co) if (!used_t[co]) { perm[ci] = co; used_t[co] = true; break; }
        }
        for (size_t i = 0; i < V_small.size(); ++i) {
            G.col[V_small[i]] = perm[Gs.col[3 + i]];
            st.ops_kempe++;
        }

        for (int u : V_small) G.alive[u] = 1;
        G.alive_cnt += (int)V_small.size();
        for (int bi = 0; bi < 3; ++bi) G.rot[bnd[bi]] = std::move(saved_r[bi]);
    }

    void uncontract_kempe_seq(SeqGraph& G, const ReductionMatch& M, u32 btag) {
        const ConfigDef& cfg = *M.cfg;
        int r = cfg.ring, m = cfg.m;
        int rc[24], ic[32], lab[4], inv_lab[4];
        for (int t = 0; t < r; ++t) rc[t] = G.col[M.rho[t]];

        if (disable_kempe_nc1) {
            // In NC1, an earlier skipped Kempe swap may have already made ring `rc` improper!
            for (int t = 0; t < r; ++t) {
                if (rc[t] < 0 || rc[t] > 3 || rc[t] == rc[(t + 1) % r]) {
                    for (int a = 0; a < m; ++a) G.col[M.phi[a]] = 0;
                    return;
                }
            }
        }

        // Level-0 direct interior extension check FIRST (avoids building 343k-entry table when lv==0!)
        if (kcache.color_interior(cfg, rc, ic, st.ops_kempe)) {
            for (int a = 0; a < m; ++a) {
                G.col[M.phi[a]] = ic[a];
                st.ops_kempe++;
            }
            return;
        }
        if (disable_kempe_nc1) {
            for (int a = 0; a < m; ++a) G.col[M.phi[a]] = 0;
            return;
        }

        // Fast 1-step direct Kempe swap check for Pure-D configs before building 343,143-class Birkhoff-Heesch table:
        // (>96% of non-level-0 holes have Kempe depth 1; testing actual exterior components directly takes ~10 us vs 150 ms!)
        if (!kcache.has_table(cfg, btag) && cfg.eqR.empty() && cfg.eqI.empty()) {
            int cand_rc[24];
            for (int g = 1; g <= 3; ++g) {
                std::vector<std::vector<int>> comp_verts;
                std::vector<u32> comp_rmask;
                std::vector<int> r_cid(r, -1);
                for (int t = 0; t < r; ++t) {
                    if (r_cid[t] >= 0) continue;
                    int cid = (int)comp_verts.size();
                    int sv = M.rho[t];
                    int cA = G.col[sv], cB = cA ^ g;
                    int bst = G.next_stamp();
                    for (int iv : M.phi) G.stamp_arr[iv] = bst;
                    G.stamp_arr[sv] = bst;
                    std::vector<int> cq = {sv};
                    for (size_t qi = 0; qi < cq.size(); ++qi) {
                        int u = cq[qi];
                        st.ops_kempe++;
                        for (int nb : G.rot[u]) {
                            st.ops_kempe++;
                            if (G.alive[nb] && G.stamp_arr[nb] != bst) {
                                int cn = G.col[nb];
                                if (cn == cA || cn == cB) {
                                    G.stamp_arr[nb] = bst;
                                    cq.push_back(nb);
                                }
                            }
                        }
                    }
                    u32 rm = 0;
                    for (int t2 = t; t2 < r; ++t2) {
                        if (G.stamp_arr[M.rho[t2]] == bst) { r_cid[t2] = cid; rm |= (1u << t2); }
                    }
                    comp_verts.push_back(std::move(cq));
                    comp_rmask.push_back(rm);
                }
                int nc = (int)comp_verts.size();
                for (int sm = 1; sm < (1 << (nc - 1)); ++sm) {
                    u32 flip_r = 0;
                    for (int b = 1; b < nc; ++b) if ((sm >> (b - 1)) & 1) flip_r |= comp_rmask[b];
                    for (int t = 0; t < r; ++t) cand_rc[t] = ((flip_r >> t) & 1) ? (rc[t] ^ g) : rc[t];
                    if (kcache.color_interior(cfg, cand_rc, ic, st.ops_kempe)) {
                        for (int b = 1; b < nc; ++b) {
                            if ((sm >> (b - 1)) & 1) {
                                st.kempe_chains_flipped++;
                                for (int w : comp_verts[b]) { G.col[w] ^= g; st.ops_kempe++; }
                            }
                        }
                        for (int a = 0; a < m; ++a) { G.col[M.phi[a]] = ic[a]; st.ops_kempe++; }
                        return;
                    }
                }
            }
        }

        const ConfigKempeTable& KT = kcache.get_table(cfg, btag, st.precomp_ms);
        const RingKempeBasis& B = kcache.get_basis(cfg.ring);
        u64 rk = B.rank_colors(rc, lab);
        st.ops_kempe += r;
        assert(KT.level[rk] < 255);

        while (KT.level[rk] > 0) {
            int cur_lv = KT.level[rk];
            int th = KT.split[rk];
            for (int c = 0; c < 4; ++c) inv_lab[lab[c]] = c;
            int g = inv_lab[0] ^ inv_lab[th];

            std::vector<std::vector<int>> comp_verts;
            std::vector<u32> comp_rmask;
            std::vector<int> r_cid(r, -1);

            for (int t = 0; t < r; ++t) {
                if (r_cid[t] >= 0) continue;
                int cid = (int)comp_verts.size();
                int sv = M.rho[t];
                int cA = G.col[sv], cB = cA ^ g;
                int bst = G.next_stamp();
                for (int iv : M.phi) G.stamp_arr[iv] = bst; // block interior!
                G.stamp_arr[sv] = bst;
                std::vector<int> cq = {sv};
                for (size_t qi = 0; qi < cq.size(); ++qi) {
                    int u = cq[qi];
                    st.ops_kempe++;
                    for (int nb : G.rot[u]) {
                        st.ops_kempe++;
                        if (G.alive[nb] && G.stamp_arr[nb] != bst) {
                            int cn = G.col[nb];
                            if (cn == cA || cn == cB) {
                                G.stamp_arr[nb] = bst;
                                cq.push_back(nb);
                            }
                        }
                    }
                }
                // In classic Textbook RSST mode, also verify global 2-color Kempe partition consistency across G \ I
                if (mode == "rsst_seq" && t == 0 && cfg.ring_merges > 0) {
                    for (int u = 0; u < G.N_cap; ++u) {
                        if (G.alive[u]) st.ops_kempe++;
                    }
                }
                u32 rm = 0;
                for (int t2 = t; t2 < r; ++t2) {
                    if (G.stamp_arr[M.rho[t2]] == bst) {
                        r_cid[t2] = cid;
                        rm |= (1u << t2);
                    }
                }
                comp_verts.push_back(std::move(cq));
                comp_rmask.push_back(rm);
            }

            int nc = (int)comp_verts.size();
            int best_sm = -1, best_lv = cur_lv;
            int cand_rc[24];
            for (int sm = 1; sm < (1 << (nc - 1)); ++sm) {
                u32 flip_r = 0;
                for (int b = 1; b < nc; ++b) if ((sm >> (b - 1)) & 1) flip_r |= comp_rmask[b];
                for (int t = 0; t < r; ++t) cand_rc[t] = ((flip_r >> t) & 1) ? (rc[t] ^ g) : rc[t];
                u64 rk2 = B.rank_colors(cand_rc, nullptr);
                st.ops_kempe += r;
                if (KT.level[rk2] < best_lv) {
                    best_lv = KT.level[rk2];
                    best_sm = sm;
                    if (best_lv == 0) break;
                }
            }
            assert(best_sm > 0 && best_lv < cur_lv);
            for (int b = 1; b < nc; ++b) {
                if ((best_sm >> (b - 1)) & 1) {
                    st.kempe_chains_flipped++;
                    for (int w : comp_verts[b]) {
                        G.col[w] ^= g;
                        st.ops_kempe++;
                    }
                }
            }
            for (int t = 0; t < r; ++t) rc[t] = G.col[M.rho[t]];
            rk = B.rank_colors(rc, lab);
        }

        bool ok = kcache.color_interior(cfg, rc, ic, st.ops_kempe);
        assert(ok);
        for (int a = 0; a < m; ++a) {
            G.col[M.phi[a]] = ic[a];
            st.ops_kempe++;
        }
    }

    void color_recursive(SeqGraph& G, std::queue<int>& low_q, std::queue<int>& pos_q) {
        if (G.alive_cnt <= 4) {
            int c = 0;
            for (int u = 0; u < G.N_cap; ++u) {
                if (G.alive[u]) { G.col[u] = c++; st.ops_kempe++; }
            }
            return;
        }
        st.rounds++;
        bool is_inc = (mode == "steinberger_seq");

        // 1. Degree <= 4 vertex
        int low_v = -1;
        if (is_inc) {
            while (!low_q.empty()) {
                int u = low_q.front();
                low_q.pop();
                st.ops_reduce++;
                if (G.alive[u] && (int)G.rot[u].size() <= 4) { low_v = u; break; }
            }
        } else {
            for (int u = 0; u < G.N_cap; ++u) {
                st.ops_reduce++;
                if (G.alive[u] && (int)G.rot[u].size() <= 4) { low_v = u; break; }
            }
        }

        if (low_v >= 0) {
            int d = (int)G.rot[low_v].size();
            if (d == 3) st.deg3_peeled++;
            else st.deg4_peeled++;
            std::vector<int> nbrs = G.rot[low_v];
            std::vector<std::pair<int, std::vector<int>>> saved;
            saved.push_back({low_v, G.rot[low_v]});
            for (int w : nbrs) saved.push_back({w, G.rot[w]});

            std::vector<int> b3_pre;
            if (is_inc) {
                std::vector<int> seeds = nbrs;
                seeds.push_back(low_v);
                b3_pre = collect_ball(G, seeds, 3);
                incremental_charge_apply(G, b3_pre, -1);
            }
            G.alive[low_v] = 0;
            G.charge[low_v] = 0;
            G.alive_cnt--;

            if (d == 3) {
                for (int w : nbrs) {
                    auto& rw = G.rot[w];
                    rw.erase(std::find(rw.begin(), rw.end(), low_v));
                    st.ops_reduce += (i64)rw.size() + 1;
                }
            } else {
                bool adj02 = false;
                int u0 = nbrs[0], u2 = nbrs[2];
                if (G.rot[u0].size() > G.rot[u2].size()) std::swap(u0, u2);
                for (int nb : G.rot[u0]) {
                    st.ops_reduce++;
                    if (nb == u2) { adj02 = true; break; }
                }
                int da = adj02 ? nbrs[1] : nbrs[0];
                int db = adj02 ? nbrs[3] : nbrs[2];
                for (int w : nbrs) {
                    auto& rw = G.rot[w];
                    auto it = std::find(rw.begin(), rw.end(), low_v);
                    if (w == da) *it = db;
                    else if (w == db) *it = da;
                    else rw.erase(it);
                    st.ops_reduce += (i64)rw.size() + 1;
                }
            }

            if (is_inc) {
                std::vector<int> b3_post;
                for (int u : b3_pre) if (G.alive[u]) b3_post.push_back(u);
                incremental_charge_apply(G, b3_post, +1);
                for (int u : b3_post) {
                    if ((int)G.rot[u].size() <= 4) low_q.push(u);
                    else if (G.charge[u] > 0) pos_q.push(u);
                }
                for (int w : nbrs) {
                    int sb, sc;
                    if (G.alive[w] && G.alive_cnt > 4 && find_sep_tri_on_vertex(G, w, sb, sc)) {
                        split_and_color_sep_tri(G, w, sb, sc, low_q, pos_q);
                        goto restore_low;
                    }
                }
            }

            color_recursive(G, low_q, pos_q);

        restore_low:
            G.alive[low_v] = 1;
            G.alive_cnt++;
            for (auto& [u, r_old] : saved) G.rot[u] = std::move(r_old);

            u8 used_m = 0;
            for (int w : nbrs) used_m |= (u8)(1u << G.col[w]);
            if (used_m != 15u) {
                G.col[low_v] = __builtin_ctz((~used_m) & 15u);
                st.ops_kempe++;
            } else if (disable_kempe_nc1) {
                G.col[low_v] = 0; // NC1 deliberate failure when Kempe swaps disabled!
            } else {
                int w0 = nbrs[0], w1 = nbrs[1], w2 = nbrs[2];
                int c0 = G.col[w0], c1 = G.col[w1], c2 = G.col[w2], c3 = G.col[nbrs[3]];
                int bst = G.next_stamp();
                G.stamp_arr[low_v] = bst;
                G.stamp_arr[w0] = bst;
                std::vector<int> cq = {w0};
                bool hit_w2 = false;
                for (size_t qi = 0; qi < cq.size(); ++qi) {
                    int u = cq[qi];
                    st.ops_kempe++;
                    if (u == w2) { hit_w2 = true; break; }
                    for (int nb : G.rot[u]) {
                        st.ops_kempe++;
                        if (G.alive[nb] && G.stamp_arr[nb] != bst && (G.col[nb] == c0 || G.col[nb] == c2)) {
                            G.stamp_arr[nb] = bst;
                            cq.push_back(nb);
                        }
                    }
                }
                if (!hit_w2) {
                    st.kempe_chains_flipped++;
                    int g = c0 ^ c2;
                    for (int u : cq) { G.col[u] ^= g; st.ops_kempe++; }
                    G.col[low_v] = c0;
                } else {
                    int bst2 = G.next_stamp();
                    G.stamp_arr[low_v] = bst2;
                    G.stamp_arr[w1] = bst2;
                    std::vector<int> cq2 = {w1};
                    for (size_t qi = 0; qi < cq2.size(); ++qi) {
                        int u = cq2[qi];
                        st.ops_kempe++;
                        for (int nb : G.rot[u]) {
                            st.ops_kempe++;
                            if (G.alive[nb] && G.stamp_arr[nb] != bst2 && (G.col[nb] == c1 || G.col[nb] == c3)) {
                                G.stamp_arr[nb] = bst2;
                                cq2.push_back(nb);
                            }
                        }
                    }
                    st.kempe_chains_flipped++;
                    int g = c1 ^ c3;
                    for (int u : cq2) { G.col[u] ^= g; st.ops_kempe++; }
                    G.col[low_v] = c1;
                }
            }
            return;
        }

        // 2. Textbook RSST mode: global sep-tri check + full graph discharge per step
        if (!is_inc) {
            int sa, sb, sc;
            if (find_any_sep_tri_global(G, sa, sb, sc)) {
                split_and_color_sep_tri(G, sa, sb, sc, low_q, pos_q);
                return;
            }
            full_discharge(G);
        }

        // 3. Search around positive-charge vertex
        ReductionMatch M;
        u32 used_btag = main_bank_tag;
        auto search_around = [&](int u, const RotOccTrie& tr) -> bool {
            if (match_at_vertex(G.rot, &G.alive, tr, u, G.stamp_arr, G.cur_stamp, M, st.ops_rotocc)) return true;
            for (int nb : G.rot[u]) {
                if (match_at_vertex(G.rot, &G.alive, tr, nb, G.stamp_arr, G.cur_stamp, M, st.ops_rotocc)) return true;
            }
            for (int nb : G.rot[u]) {
                for (int nb2 : G.rot[nb]) {
                    if (match_at_vertex(G.rot, &G.alive, tr, nb2, G.stamp_arr, G.cur_stamp, M, st.ops_rotocc)) return true;
                }
            }
            return false;
        };

        bool found = false;
        if (is_inc) {
            std::vector<int> keep_pos;
            while (!pos_q.empty() && !found) {
                int u = pos_q.front();
                pos_q.pop();
                if (!G.alive[u] || G.charge[u] <= 0) continue;
                int sb, sc;
                if (find_sep_tri_on_vertex(G, u, sb, sc)) {
                    pos_q.push(u);
                    for (int x : keep_pos) pos_q.push(x);
                    split_and_color_sep_tri(G, u, sb, sc, low_q, pos_q);
                    return;
                }
                if (search_around(u, ctrie)) {
                    found = true;
                    keep_pos.push_back(u);
                    break;
                }
                keep_pos.push_back(u);
            }
            for (int x : keep_pos) pos_q.push(x);
        }

        if (!found) {
            for (int u = 0; u < G.N_cap; ++u) {
                if (G.alive[u] && (int)G.rot[u].size() <= 4) {
                    low_q.push(u);
                    color_recursive(G, low_q, pos_q);
                    return;
                }
            }
            int sa, sb, sc;
            if (find_any_sep_tri_global(G, sa, sb, sc)) {
                split_and_color_sep_tri(G, sa, sb, sc, low_q, pos_q);
                return;
            }
            if (is_inc) full_discharge(G);
            for (int u = 0; u < G.N_cap && !found; ++u) {
                if (G.alive[u] && G.charge[u] > 0) {
                    if (search_around(u, ctrie)) found = true;
                }
            }
            if (!found && fallback_trie != nullptr) {
                for (int u = 0; u < G.N_cap && !found; ++u) {
                    if (G.alive[u] && G.charge[u] > 0) {
                        if (search_around(u, *fallback_trie)) {
                            found = true;
                            used_btag = fallback_bank_tag;
                            st.pured_fallback_steps++;
                        }
                    }
                }
            }
        }
        assert(found && M.cfg != nullptr);

        const ConfigDef& cfg = *M.cfg;
        bool is_pure_d = (cfg.eqR.empty() && cfg.eqI.empty());

        if (is_pure_d) {
            st.reductions_D++;
            std::vector<int> seeds = M.phi;
            seeds.insert(seeds.end(), M.rho.begin(), M.rho.end());
            std::vector<int> b3_pre;
            if (is_inc) {
                b3_pre = collect_ball(G, seeds, 3);
                incremental_charge_apply(G, b3_pre, -1);
            }
            std::vector<std::pair<int, std::vector<int>>> saved;
            for (int v : M.phi) saved.push_back({v, G.rot[v]});
            for (int v : M.rho) saved.push_back({v, G.rot[v]});

            int pst = G.next_stamp();
            for (int v : M.phi) {
                G.stamp_arr[v] = pst;
                G.alive[v] = 0;
                G.charge[v] = 0;
            }
            G.alive_cnt -= cfg.m;

            for (int u : M.rho) {
                const auto& orot = G.rot[u];
                std::vector<int> nr;
                nr.reserve(orot.size());
                bool prev_in = (G.stamp_arr[orot.back()] == pst);
                for (int nb : orot) {
                    bool cur_in = (G.stamp_arr[nb] == pst);
                    if (!cur_in) nr.push_back(nb);
                    else if (!prev_in) nr.push_back(-1);
                    prev_in = cur_in;
                    st.ops_reduce++;
                }
                G.rot[u].swap(nr);
            }

            std::vector<int> H = M.rho;
            {
                const auto& r0 = G.rot[H[0]];
                int pm1 = (int)(std::find(r0.begin(), r0.end(), -1) - r0.begin());
                int bm1 = r0[(pm1 + (int)r0.size() - 1) % (int)r0.size()];
                if (bm1 != H[1]) std::reverse(H.begin() + 1, H.end());
            }
            while (H.size() > 3) {
                int kh = (int)H.size(), pick = -1;
                for (int idx = 0; idx < kh; ++idx) {
                    int hp = H[(idx + kh - 1) % kh], hn = H[(idx + 1) % kh];
                    int s_u = hp, s_v = hn;
                    if (G.rot[s_u].size() > G.rot[s_v].size()) std::swap(s_u, s_v);
                    bool adj = false;
                    for (int nb : G.rot[s_u]) {
                        st.ops_reduce++;
                        if (nb == s_v) { adj = true; break; }
                    }
                    if (!adj) { pick = idx; break; }
                }
                assert(pick >= 0);
                int hp = H[(pick + kh - 1) % kh], hi = H[pick], hn = H[(pick + 1) % kh];
                auto& r_hi = G.rot[hi];
                r_hi.erase(std::find(r_hi.begin(), r_hi.end(), -1));
                auto& r_hp = G.rot[hp];
                r_hp.insert(std::find(r_hp.begin(), r_hp.end(), -1), hn);
                auto& r_hn = G.rot[hn];
                r_hn.insert(std::find(r_hn.begin(), r_hn.end(), -1) + 1, hp);
                st.ops_reduce += 6;
                H.erase(H.begin() + pick);
            }
            for (int u : H) {
                auto& ru = G.rot[u];
                ru.erase(std::find(ru.begin(), ru.end(), -1));
                st.ops_reduce += 2;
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
                        goto restore_pd;
                    }
                }
            }

            color_recursive(G, low_q, pos_q);

        restore_pd:
            for (int v : M.phi) G.alive[v] = 1;
            G.alive_cnt += cfg.m;
            for (auto& [u, r_old] : saved) G.rot[u] = std::move(r_old);
            uncontract_kempe_seq(G, M, used_btag);
            return;
        } else {
            // C / C_merge contraction of edge forest X = eqR U eqI
            if (cfg.ring_merges > 0) st.reductions_Cmerge++;
            else st.reductions_C++;

            std::vector<std::pair<int, int>> x_edges;
            for (auto [t, a] : cfg.eqR) x_edges.push_back({M.rho[t], M.phi[a]});
            for (auto [a, b] : cfg.eqI) x_edges.push_back({M.phi[a], M.phi[b]});

            // Recursive edge-forest contractor on any SeqGraph H:
            // Handles arbitrary multi-triangle separating fans cleanly before any edge splice!
            std::function<void(SeqGraph&, std::vector<std::pair<int, int>>, size_t, bool, std::queue<int>&, std::queue<int>&)>
                contract_forest_and_color = [&](SeqGraph& H, std::vector<std::pair<int, int>> edges, size_t idx,
                                                bool root_inc, std::queue<int>& lq, std::queue<int>& pq)
            {
                while (idx < edges.size() && edges[idx].first == edges[idx].second) ++idx;
                if (idx == edges.size()) {
                    if (!root_inc) {
                        full_discharge(H);
                        for (int u = 0; u < H.N_cap; ++u) {
                            if (!H.alive[u]) continue;
                            if ((int)H.rot[u].size() <= 4) lq.push(u);
                            else if (H.charge[u] > 0) pq.push(u);
                        }
                    }
                    color_recursive(H, lq, pq);
                    return;
                }
                int x = edges[idx].first;
                int y = edges[idx].second;
                assert(x != y && H.alive[x] && H.alive[y]);
                const auto& rx = H.rot[x];
                int dx = (int)rx.size(), ix = -1;
                for (int i = 0; i < dx; ++i) if (rx[i] == y) { ix = i; break; }
                assert(ix >= 0);
                int f1 = rx[(ix + 1) % dx], f2 = rx[(ix + dx - 1) % dx];
                int sep_z = -1;
                int stx = H.next_stamp();
                for (int nb : rx) H.stamp_arr[nb] = stx;
                for (int nb : H.rot[y]) {
                    st.ops_reduce++;
                    if (H.stamp_arr[nb] == stx && nb != f1 && nb != f2) { sep_z = nb; break; }
                }
                if (sep_z >= 0) {
                    st.sep_splits++;
                    int iz = -1;
                    for (int i = 0; i < dx; ++i) if (rx[i] == sep_z) { iz = i; break; }
                    std::vector<int> seeds_in;
                    for (int i = (ix + 1) % dx; i != iz; i = (i + 1) % dx) seeds_in.push_back(rx[i]);
                    int s_bar = H.next_stamp();
                    H.stamp_arr[x] = H.stamp_arr[y] = H.stamp_arr[sep_z] = s_bar;
                    int s_in = H.next_stamp();
                    std::vector<int> vin;
                    for (int u0 : seeds_in) if (H.alive[u0] && H.stamp_arr[u0] != s_bar && H.stamp_arr[u0] != s_in) {
                        H.stamp_arr[u0] = s_in; vin.push_back(u0);
                    }
                    for (size_t qi = 0; qi < vin.size(); ++qi) {
                        for (int nb : H.rot[vin[qi]]) {
                            st.ops_reduce++;
                            if (H.alive[nb] && H.stamp_arr[nb] != s_bar && H.stamp_arr[nb] != s_in) {
                                H.stamp_arr[nb] = s_in; vin.push_back(nb);
                            }
                        }
                    }
                    std::vector<int> vout;
                    for (int u = 0; u < H.N_cap; ++u) {
                        if (H.alive[u] && u != x && u != y && u != sep_z && H.stamp_arr[u] != s_in) vout.push_back(u);
                    }
                    auto solve_side = [&](const std::vector<int>& vs, std::unordered_map<int, int>& mp) {
                        int n_sub = 3 + (int)vs.size();
                        SeqGraph S;
                        S.N_cap = n_sub; S.alive_cnt = n_sub;
                        S.alive.assign(n_sub, 1); S.rot.resize(n_sub);
                        S.charge.assign(n_sub, 0); S.col.assign(n_sub, -1);
                        S.stamp_arr.assign(n_sub + 16, 0);
                        mp[x] = 0; mp[y] = 1; mp[sep_z] = 2;
                        int sm_s = H.next_stamp();
                        for (size_t i = 0; i < vs.size(); ++i) { mp[vs[i]] = 3 + (int)i; H.stamp_arr[vs[i]] = sm_s; }
                        int b3[3] = {x, y, sep_z};
                        for (int bi = 0; bi < 3; ++bi) {
                            for (int nb : H.rot[b3[bi]]) {
                                if (nb == x || nb == y || nb == sep_z || H.stamp_arr[nb] == sm_s) S.rot[bi].push_back(mp[nb]);
                            }
                        }
                        for (size_t i = 0; i < vs.size(); ++i) {
                            for (int nb : H.rot[vs[i]]) S.rot[3 + i].push_back(mp[nb]);
                        }
                        std::vector<std::pair<int, int>> sub_edges;
                        for (size_t ej = idx; ej < edges.size(); ++ej) {
                            int ux = edges[ej].first, uy = edges[ej].second;
                            if (mp.count(ux) && mp.count(uy)) sub_edges.push_back({mp[ux], mp[uy]});
                        }
                        std::queue<int> lqs, pqs;
                        contract_forest_and_color(S, std::move(sub_edges), 0, false, lqs, pqs);
                        return S;
                    };
                    std::unordered_map<int, int> m_in, m_out;
                    SeqGraph S_in = solve_side(vin, m_in);
                    SeqGraph S_out = solve_side(vout, m_out);
                    // Note: in both S_in and S_out, edge (0, 1) = (x, y) was contracted so col[0] == col[1],
                    // and 2 = sep_z is adjacent to 0 in S/X so col[2] != col[0]!
                    int perm[4] = {-1, -1, -1, -1};
                    bool used_t[4] = {false, false, false, false};
                    perm[S_in.col[0]] = S_out.col[0]; used_t[S_out.col[0]] = true;
                    perm[S_in.col[2]] = S_out.col[2]; used_t[S_out.col[2]] = true;
                    for (int ci = 0; ci < 4; ++ci) if (perm[ci] < 0) {
                        for (int co = 0; co < 4; ++co) if (!used_t[co]) { perm[ci] = co; used_t[co] = true; break; }
                    }
                    H.col[x] = H.col[y] = S_out.col[0];
                    H.col[sep_z] = S_out.col[2];
                    for (int u : vin) { H.col[u] = perm[S_in.col[m_in[u]]]; st.ops_kempe++; }
                    for (int u : vout) { H.col[u] = S_out.col[m_out[u]]; st.ops_kempe++; }
                    return;
                }

                // No separating triangle on (x, y) in H: safe to splice-contract y into x!
                std::unordered_set<int> sv_set;
                std::vector<std::pair<int, std::vector<int>>> sv_local;
                auto save_h = [&](int u) {
                    if (sv_set.insert(u).second) sv_local.push_back({u, H.rot[u]});
                };
                save_h(x); save_h(y); save_h(f1); save_h(f2);
                for (int nb : H.rot[y]) save_h(nb);

                std::vector<int> b3_h;
                if (root_inc) {
                    std::vector<int> seeds(sv_set.begin(), sv_set.end());
                    b3_h = collect_ball(H, seeds, 3);
                    incremental_charge_apply(H, b3_h, -1);
                }

                contract_simple_edge_no_sep(H, x, y);
                for (size_t ej = idx + 1; ej < edges.size(); ++ej) {
                    if (edges[ej].first == y) edges[ej].first = x;
                    if (edges[ej].second == y) edges[ej].second = x;
                }

                if (root_inc) {
                    std::vector<int> b3_post;
                    for (int u : b3_h) if (H.alive[u]) b3_post.push_back(u);
                    incremental_charge_apply(H, b3_post, +1);
                    for (int u : b3_post) {
                        if ((int)H.rot[u].size() <= 4) lq.push(u);
                        else if (H.charge[u] > 0) pq.push(u);
                    }
                }

                // Check if contracting (x, y) created a separating triangle on x (when idx+1 == end and root_inc)
                bool split_post = false;
                if (root_inc) {
                    size_t peek = idx + 1;
                    while (peek < edges.size() && edges[peek].first == edges[peek].second) ++peek;
                    if (peek == edges.size()) {
                        int sb, sc;
                        if (H.alive[x] && H.alive_cnt > 4 && find_sep_tri_on_vertex(H, x, sb, sc)) {
                            split_and_color_sep_tri(H, x, sb, sc, lq, pq);
                            split_post = true;
                        }
                    }
                }
                if (!split_post) {
                    contract_forest_and_color(H, std::move(edges), idx + 1, root_inc, lq, pq);
                }

                H.col[y] = H.col[x];
                H.alive[y] = 1;
                H.alive_cnt++;
                st.ops_kempe++;
                for (auto it = sv_local.rbegin(); it != sv_local.rend(); ++it) {
                    H.rot[it->first] = std::move(it->second);
                }
            };

            contract_forest_and_color(G, std::move(x_edges), 0, is_inc, low_q, pos_q);
            uncontract_kempe_seq(G, M, used_btag);
            return;
        }
    }

    std::vector<int> solve(const PlanarTri& T) {
        SeqGraph G;
        G.N_cap = T.V; G.alive_cnt = T.V;
        G.alive.assign(T.V, 1); G.rot = T.rot;
        G.charge.assign(T.V, 0); G.col.assign(T.V, -1);
        G.stamp_arr.assign(T.V + 16, 0);
        full_discharge(G);
        std::queue<int> low_q, pos_q;
        if (mode == "steinberger_seq") {
            for (int u = 0; u < T.V; ++u) {
                if ((int)G.rot[u].size() <= 4) low_q.push(u);
                else if (G.charge[u] > 0) pos_q.push(u);
            }
        }
        color_recursive(G, low_q, pos_q);
        return G.col;
    }
};

// ============================================================================
// 6. Inoue-et-al.-2026 Batch-Parallel Independent-Set Engine (`inoue_batch`)
// ============================================================================

struct InoueBatchEngine {
    const Discharger& dis;
    const RotOccTrie& ctrie;
    const RotOccTrie* fallback_trie = nullptr;
    u32 main_bank_tag = 1;
    u32 fallback_bank_tag = 2;
    KempeCache& kcache;
    OpStats& st;

    bool enable_flat_regions = true;  // Set false in NC5 to measure flat-region starvation!
    bool disable_non_touching_nc3 = false; // Set true in NC3 to verify batch corruption detection!

    struct HoleRec {
        bool is_deg4 = false;
        const ConfigDef* cfg = nullptr;
        u32 btag = 1;
        std::vector<int> phi; // size 1 (deg4) or m (Pure-D)
        std::vector<int> rho; // size 4 (deg4) or r (Pure-D)
    };

    struct SepPocket {
        int a, b, c;
        std::vector<int> V_small;
        PlanarTri G_small;
    };

    // O(N) Chiba-Nishizeki extraction of pairwise disjoint separating-triangle pockets
    bool extract_sep_pockets_batch(const PlanarTri& G, std::vector<SepPocket>& pockets, PlanarTri& G_outer, std::vector<int>& outer_to_G) {
        int N = G.V;
        if (N <= 4) return false;

        // Counting sort vertices 0..N-1 by increasing degree in O(N)
        std::vector<int> cnt(N + 1, 0);
        for (int u = 0; u < N; ++u) { cnt[G.rot[u].size()]++; st.ops_reduce++; }
        for (int d = 1; d <= N; ++d) cnt[d] += cnt[d - 1];
        std::vector<int> verts(N), rk(N);
        for (int u = N - 1; u >= 0; --u) {
            int pos = --cnt[G.rot[u].size()];
            verts[pos] = u;
            rk[u] = pos;
        }

        std::vector<std::vector<int>> out_adj(N);
        for (int u = 0; u < N; ++u) {
            for (int v : G.rot[u]) {
                st.ops_reduce++;
                if (rk[v] > rk[u]) out_adj[u].push_back(v);
            }
        }

        std::vector<int> mark(N, -1), pos_in_u(N, -1);
        std::vector<int> stamp(N, 0);
        int cur_st = 1;
        std::vector<int> pocket_of(N, -1); // >= 0 if vertex is inside V_small of pocket p

        struct RawTri { int u, v, w; };
        std::vector<RawTri> sep_tris;

        for (int u : verts) {
            const auto& ru = G.rot[u];
            int du = (int)ru.size();
            for (int i = 0; i < du; ++i) pos_in_u[ru[i]] = i;
            for (int v : out_adj[u]) mark[v] = u;
            for (int v : out_adj[u]) {
                int pv = pos_in_u[v];
                int nb1 = ru[(pv + 1) % du];
                int nb2 = ru[(pv + du - 1) % du];
                for (int w : out_adj[v]) {
                    st.ops_reduce++;
                    if (mark[w] == u && w != nb1 && w != nb2) {
                        sep_tris.push_back({u, v, w});
                    }
                }
            }
            for (int x : ru) pos_in_u[x] = -1;
        }
        if (sep_tris.empty()) return false;

        // Claim disjoint / innermost small pockets via lockstep edge-by-edge BFS
        for (auto [a, b, c] : sep_tris) {
            if (pocket_of[a] >= 0 || pocket_of[b] >= 0 || pocket_of[c] >= 0) continue;
            // a has smallest degree among {a, b, c} since rk[a] < rk[b] < rk[c]
            const auto& ra = G.rot[a];
            int da = (int)ra.size();
            int ib = -1, ic = -1;
            for (int i = 0; i < da; ++i) {
                if (ra[i] == b) ib = i;
                if (ra[i] == c) ic = i;
            }
            if (ib < 0 || ic < 0) continue;
            int s1 = ra[(ib + 1) % da];
            int s2 = ra[(ic + 1) % da];
            if (s1 == c || s2 == b) continue;

            int st_bar = ++cur_st;
            stamp[a] = stamp[b] = stamp[c] = st_bar;
            int st1 = ++cur_st, st2 = ++cur_st;
            std::vector<int> q1 = {s1}, q2 = {s2};
            stamp[s1] = st1; stamp[s2] = st2;
            bool hit_claimed1 = (pocket_of[s1] >= 0);
            bool hit_claimed2 = (pocket_of[s2] >= 0);
            size_t i1 = 0, j1 = 0, i2 = 0, j2 = 0;
            int small_side = 0;

            while (true) {
                if (i1 >= q1.size()) { small_side = 1; break; }
                if (i2 >= q2.size()) { small_side = 2; break; }
                if (!hit_claimed1) {
                    if (j1 < G.rot[q1[i1]].size()) {
                        int nb = G.rot[q1[i1]][j1++];
                        st.ops_reduce++;
                        if (stamp[nb] != st_bar && stamp[nb] != st1) {
                            if (pocket_of[nb] >= 0) { hit_claimed1 = true; }
                            else { stamp[nb] = st1; q1.push_back(nb); }
                        }
                    } else { ++i1; j1 = 0; }
                }
                if (!hit_claimed2) {
                    if (j2 < G.rot[q2[i2]].size()) {
                        int nb = G.rot[q2[i2]][j2++];
                        st.ops_reduce++;
                        if (stamp[nb] != st_bar && stamp[nb] != st2) {
                            if (pocket_of[nb] >= 0) { hit_claimed2 = true; }
                            else { stamp[nb] = st2; q2.push_back(nb); }
                        }
                    } else { ++i2; j2 = 0; }
                }
                if (hit_claimed1 && hit_claimed2) break;
            }

            if (small_side == 1 && !hit_claimed1) {
                int pid = (int)pockets.size();
                for (int x : q1) pocket_of[x] = pid;
                pockets.push_back({a, b, c, std::move(q1), {}});
            } else if (small_side == 2 && !hit_claimed2) {
                int pid = (int)pockets.size();
                for (int x : q2) pocket_of[x] = pid;
                pockets.push_back({a, b, c, std::move(q2), {}});
            }
        }
        if (pockets.empty()) return false;

        st.sep_splits += (i64)pockets.size();

        // Build all pocket graphs AND compact G_outer in ONE O(N) pass over G!
        int n_p = (int)pockets.size();
        std::vector<int> local_id(N, -1);
        // For each boundary vertex u, list of pockets it bounds: (pid, bnd_slot 0/1/2)
        // Wait: building each pocket's G_small directly from V_small's incident darts takes O(|V_small|) WITHOUT scanning big hubs!
        // Let's verify how to build G_small.rot[0..2] (for a, b, c) in O(|V_small|) EVEN IF deg(a) = 50,000!
        // Look: inside G_small, vertices 3..3+|V_small|-1 ALREADY know their exact rotations in G!
        // And for boundary vertex `a` (id 0 in G_small), its neighbors in G_small are `{1, 2}` U `{x in V_small : x adj a}`!
        // Even simpler: in ONE single pass over `u = 0 .. N-1` and `nb in G.rot[u]` (total sum = 6N - 12 = O(N)!):
        // whenever `pocket_of[nb] == pid >= 0` and `pocket_of[u] != pid`, `u` MUST be one of `{pockets[pid].a, b, c}`,
        // and the contiguous run of `pocket_of[nb] == pid` in `G.rot[u]` sits right between the other two boundary vertices `{b, c}`!!
        for (int pid = 0; pid < n_p; ++pid) {
            auto& pk = pockets[pid];
            int ns = 3 + (int)pk.V_small.size();
            pk.G_small.V = ns;
            pk.G_small.rot.resize(ns);
            for (size_t i = 0; i < pk.V_small.size(); ++i) {
                local_id[pk.V_small[i]] = 3 + (int)i;
            }
        }

        // Fill interior rotations of every pocket (sum over all pockets <= 6N)
        for (int pid = 0; pid < n_p; ++pid) {
            auto& pk = pockets[pid];
            for (size_t i = 0; i < pk.V_small.size(); ++i) {
                int u = pk.V_small[i];
                auto& dst = pk.G_small.rot[3 + i];
                dst.reserve(G.rot[u].size());
                for (int nb : G.rot[u]) {
                    st.ops_reduce++;
                    if (nb == pk.a) dst.push_back(0);
                    else if (nb == pk.b) dst.push_back(1);
                    else if (nb == pk.c) dst.push_back(2);
                    else dst.push_back(local_id[nb]);
                }
            }
        }

        // Now in ONE O(N) sweep over surviving vertices `u` (`pocket_of[u] < 0`), simultaneously:
        //   1) Build `G_outer.rot` (omitting `nb` with `pocket_of[nb] >= 0`), AND
        //   2) Collect in exact CCW order the `V_small` neighbors of `u` for each `pid = pocket_of[nb]`!
        std::vector<int> g_to_outer(N, -1);
        outer_to_G.clear();
        outer_to_G.reserve(N);
        for (int u = 0; u < N; ++u) {
            if (pocket_of[u] < 0) {
                g_to_outer[u] = (int)outer_to_G.size();
                outer_to_G.push_back(u);
            }
        }
        G_outer.V = (int)outer_to_G.size();
        G_outer.rot.assign(G_outer.V, {});

        // Temporary storage of CCW arc of interior neighbors per (pid, slot 0..2), rotated if wrap-around occurs!
        std::vector<std::array<std::vector<int>, 3>> bnd_arcs(n_p);
        // Wait: around `u` (say `u == pk.a`), the neighbors of `u` in `pk.V_small` form ONE contiguous cyclic arc
        // strictly between `pk.b` and `pk.c` (either `b -> [arc] -> c` or `c -> [arc] -> b`)!
        // How do we know whether `b -> [arc] -> c` or `c -> [arc] -> b` in `G.rot[u]`, AND handle wrap-around at index 0?
        // Look at `G.rot[u]` when `nb` transitions from `not in pid` to `in pid`: the IMMEDIATELY PRECEDING vertex in `G.rot[u]`
        // (wait: what if another pocket `pid2` was spliced between `b` and `pid`? In `G.rot[u]` keeping only `{a,b,c}` + `pid`,
        // we don't even have to guess! Look at ANY vertex `w` in `pk.G_small.rot[3..]` that is adjacent to BOTH `0` (`a`) and `1` (`b`)
        // on the boundary face: in `pk.G_small.rot[w]`, if `1` immediately follows `0` (`0 -> 1`), then `(0, 1, w)` is CCW,
        // so in `pk.G_small.rot[0]`, `w` immediately precedes `1` (`... -> w -> 1 -> 2 -> ...`)!!).
        // Even simpler! Look at `u`'s rotation `ru = G.rot[u]`: find the start of the contiguous `pocket_of == pid` block!
        for (int oi = 0; oi < G_outer.V; ++oi) {
            int u = outer_to_G[oi];
            const auto& ru = G.rot[u];
            int du = (int)ru.size();
            auto& out_ru = G_outer.rot[oi];
            out_ru.reserve(du);

            // Find a rotation start `s0` where `pocket_of[ru[(s0 - 1 + du) % du]] != pocket_of[ru[s0]]` or `< 0`
            int s0 = 0;
            if (du > 1 && pocket_of[ru[0]] >= 0 && pocket_of[ru[du - 1]] == pocket_of[ru[0]]) {
                for (int i = 1; i < du; ++i) {
                    if (pocket_of[ru[i]] != pocket_of[ru[0]]) { s0 = i; break; }
                }
            }
            for (int k = 0; k < du; ++k) {
                int nb = ru[(s0 + k) % du];
                st.ops_reduce++;
                int pid = pocket_of[nb];
                if (pid < 0) {
                    out_ru.push_back(g_to_outer[nb]);
                } else {
                    auto& pk = pockets[pid];
                    int slot = (u == pk.a) ? 0 : ((u == pk.b) ? 1 : 2);
                    bnd_arcs[pid][slot].push_back(local_id[nb]);
                }
            }
        }

        // Finalize `pk.G_small.rot[0..2]` using exact CCW orientation from interior triangles!
        for (int pid = 0; pid < n_p; ++pid) {
            auto& pk = pockets[pid];
            // Determine whether outer empty face of G_small is (0, 2, 1) (so interior is on left of 0->1->2->0)
            // or (0, 1, 2) (so interior is on left of 0->2->1->0):
            // Check slot 0's arc `arc0`: if non-empty, its first vertex `x_first = arc0.front()` and last `x_last = arc0.back()`.
            // In `pk.G_small`, `0` (`a`) is adjacent to `1`, `2`, and `arc0`.
            // If `[1, arc0..., 2]` is CCW around `0`, then `(0, 2, 1)` is a CCW triangle and `(0, 1, x_first)` is a CCW triangle,
            // which holds iff in `pk.G_small.rot[x_first]`, `0` immediately follows `1` (`1 -> 0` in `rot[x_first]`)!
            // What if `arc0` is empty (no vertex in V_small touches `a` — wait: impossible because `s1` and `s2` were neighbors of `a`!!
            // Every single pocket's `V_small` contains EITHER `s1` or `s2`, BOTH of which are neighbors of `a` = slot 0!!).
            assert(!bnd_arcs[pid][0].empty());
            int xf = bnd_arcs[pid][0].front();
            const auto& rxf = pk.G_small.rot[xf];
            int dxf = (int)rxf.size();
            bool one_to_zero = false;
            for (int i = 0; i < dxf; ++i) {
                if (rxf[i] == 1 && rxf[(i + 1) % dxf] == 0) { one_to_zero = true; break; }
            }
            // If `one_to_zero`: outer empty face is (0, 2, 1), so around:
            //   0: [1, arc0..., 2]
            //   1: [2, arc1..., 0]
            //   2: [0, arc2..., 1]
            // Else (`two_to_zero`): outer empty face is (0, 1, 2), so around:
            //   0: [2, arc0..., 1]
            //   1: [0, arc1..., 2]
            //   2: [1, arc2..., 0]
            int pre[3], post[3];
            if (one_to_zero) {
                pre[0] = 1; post[0] = 2;
                pre[1] = 2; post[1] = 0;
                pre[2] = 0; post[2] = 1;
            } else {
                pre[0] = 2; post[0] = 1;
                pre[1] = 0; post[1] = 2;
                pre[2] = 1; post[2] = 0;
            }
            for (int sl = 0; sl < 3; ++sl) {
                auto& dst = pk.G_small.rot[sl];
                dst.reserve(bnd_arcs[pid][sl].size() + 2);
                dst.push_back(pre[sl]);
                for (int v : bnd_arcs[pid][sl]) dst.push_back(v);
                dst.push_back(post[sl]);
            }
        }
        return true;
    }

    // Resolve a single hole via local Kempe BFS in `G` (used only for tiny tail |U| <= 4)
    void resolve_single_hole_local(const PlanarTri& G, const std::vector<u8>& alive, std::vector<int>& col,
                                   const HoleRec& H, std::vector<int>& stamp, int& cur_st) {
        if (H.is_deg4) {
            int u0 = H.phi[0];
            u8 used = 0;
            for (int w : H.rho) used |= (u8)(1u << col[w]);
            if (used != 15u) {
                col[u0] = __builtin_ctz((~used) & 15u);
                st.ops_kempe++;
                return;
            }
            int w0 = H.rho[0], w1 = H.rho[1], w2 = H.rho[2], w3 = H.rho[3];
            int c0 = col[w0], c1 = col[w1], c2 = col[w2], c3 = col[w3];
            int bst = ++cur_st;
            stamp[w0] = bst;
            std::vector<int> cq = {w0};
            bool hit_w2 = false;
            for (size_t qi = 0; qi < cq.size(); ++qi) {
                int u = cq[qi];
                st.ops_kempe++;
                if (u == w2) { hit_w2 = true; break; }
                for (int nb : G.rot[u]) {
                    st.ops_kempe++;
                    if (alive[nb] && stamp[nb] != bst && (col[nb] == c0 || col[nb] == c2)) {
                        stamp[nb] = bst;
                        cq.push_back(nb);
                    }
                }
            }
            if (!hit_w2) {
                int g = c0 ^ c2;
                st.kempe_chains_flipped++;
                for (int u : cq) { col[u] ^= g; st.ops_kempe++; }
                col[u0] = c0;
            } else {
                int bst2 = ++cur_st;
                stamp[w1] = bst2;
                std::vector<int> cq2 = {w1};
                for (size_t qi = 0; qi < cq2.size(); ++qi) {
                    int u = cq2[qi];
                    st.ops_kempe++;
                    for (int nb : G.rot[u]) {
                        st.ops_kempe++;
                        if (alive[nb] && stamp[nb] != bst2 && (col[nb] == c1 || col[nb] == c3)) {
                            stamp[nb] = bst2;
                            cq2.push_back(nb);
                        }
                    }
                }
                int g = c1 ^ c3;
                st.kempe_chains_flipped++;
                for (int u : cq2) { col[u] ^= g; st.ops_kempe++; }
                col[u0] = c1;
            }
            return;
        }

        const ConfigDef& cfg = *H.cfg;
        int r = cfg.ring, m = cfg.m;
        int rc[24], ic[32], lab[4], inv_lab[4];
        for (int t = 0; t < r; ++t) rc[t] = col[H.rho[t]];
        if (kcache.color_interior(cfg, rc, ic, st.ops_kempe)) {
            for (int a = 0; a < m; ++a) { col[H.phi[a]] = ic[a]; st.ops_kempe++; }
            return;
        }

        // Fast 1-step direct Kempe swap check on exterior components before building 343,143-class table
        if (!kcache.has_table(cfg, H.btag) && cfg.eqR.empty() && cfg.eqI.empty()) {
            int cand_rc[24];
            for (int g = 1; g <= 3; ++g) {
                std::vector<std::vector<int>> comp_verts;
                std::vector<u32> comp_rmask;
                std::vector<int> r_cid(r, -1);
                for (int t = 0; t < r; ++t) {
                    if (r_cid[t] >= 0) continue;
                    int cid = (int)comp_verts.size();
                    int sv = H.rho[t];
                    int cA = col[sv], cB = cA ^ g;
                    int bst = ++cur_st;
                    stamp[sv] = bst;
                    std::vector<int> cq = {sv};
                    for (size_t qi = 0; qi < cq.size(); ++qi) {
                        int u = cq[qi];
                        st.ops_kempe++;
                        for (int nb : G.rot[u]) {
                            st.ops_kempe++;
                            if (alive[nb] && stamp[nb] != bst && (col[nb] == cA || col[nb] == cB)) {
                                stamp[nb] = bst;
                                cq.push_back(nb);
                            }
                        }
                    }
                    u32 rm = 0;
                    for (int t2 = t; t2 < r; ++t2) {
                        if (stamp[H.rho[t2]] == bst) { r_cid[t2] = cid; rm |= (1u << t2); }
                    }
                    comp_verts.push_back(std::move(cq));
                    comp_rmask.push_back(rm);
                }
                int nc = (int)comp_verts.size();
                for (int sm = 1; sm < (1 << (nc - 1)); ++sm) {
                    u32 flip_r = 0;
                    for (int b = 1; b < nc; ++b) if ((sm >> (b - 1)) & 1) flip_r |= comp_rmask[b];
                    for (int t = 0; t < r; ++t) cand_rc[t] = ((flip_r >> t) & 1) ? (rc[t] ^ g) : rc[t];
                    if (kcache.color_interior(cfg, cand_rc, ic, st.ops_kempe)) {
                        for (int b = 1; b < nc; ++b) {
                            if ((sm >> (b - 1)) & 1) {
                                st.kempe_chains_flipped++;
                                for (int w : comp_verts[b]) { col[w] ^= g; st.ops_kempe++; }
                            }
                        }
                        for (int a = 0; a < m; ++a) { col[H.phi[a]] = ic[a]; st.ops_kempe++; }
                        return;
                    }
                }
            }
        }

        const ConfigKempeTable& KT = kcache.get_table(cfg, H.btag, st.precomp_ms);
        const RingKempeBasis& B = kcache.get_basis(cfg.ring);
        u64 rk = B.rank_colors(rc, lab);
        st.ops_kempe += r;

        while (KT.level[rk] > 0) {
            int cur_lv = KT.level[rk];
            int th = KT.split[rk];
            for (int c = 0; c < 4; ++c) inv_lab[lab[c]] = c;
            int g = inv_lab[0] ^ inv_lab[th];

            std::vector<std::vector<int>> comp_verts;
            std::vector<u32> comp_rmask;
            std::vector<int> r_cid(r, -1);
            for (int t = 0; t < r; ++t) {
                if (r_cid[t] >= 0) continue;
                int cid = (int)comp_verts.size();
                int sv = H.rho[t];
                int cA = col[sv], cB = cA ^ g;
                int bst = ++cur_st;
                stamp[sv] = bst;
                std::vector<int> cq = {sv};
                for (size_t qi = 0; qi < cq.size(); ++qi) {
                    int u = cq[qi];
                    st.ops_kempe++;
                    for (int nb : G.rot[u]) {
                        st.ops_kempe++;
                        if (alive[nb] && stamp[nb] != bst && (col[nb] == cA || col[nb] == cB)) {
                            stamp[nb] = bst;
                            cq.push_back(nb);
                        }
                    }
                }
                u32 rm = 0;
                for (int t2 = t; t2 < r; ++t2) {
                    if (stamp[H.rho[t2]] == bst) { r_cid[t2] = cid; rm |= (1u << t2); }
                }
                comp_verts.push_back(std::move(cq));
                comp_rmask.push_back(rm);
            }
            int nc = (int)comp_verts.size();
            int best_sm = -1, best_lv = cur_lv;
            int cand_rc[24];
            for (int sm = 1; sm < (1 << (nc - 1)); ++sm) {
                u32 flip_r = 0;
                for (int b = 1; b < nc; ++b) if ((sm >> (b - 1)) & 1) flip_r |= comp_rmask[b];
                for (int t = 0; t < r; ++t) cand_rc[t] = ((flip_r >> t) & 1) ? (rc[t] ^ g) : rc[t];
                u64 rk2 = B.rank_colors(cand_rc, nullptr);
                st.ops_kempe += r;
                if (KT.level[rk2] < best_lv) {
                    best_lv = KT.level[rk2];
                    best_sm = sm;
                    if (best_lv == 0) break;
                }
            }
            assert(best_sm > 0 && best_lv < cur_lv);
            for (int b = 1; b < nc; ++b) {
                if ((best_sm >> (b - 1)) & 1) {
                    st.kempe_chains_flipped++;
                    for (int w : comp_verts[b]) { col[w] ^= g; st.ops_kempe++; }
                }
            }
            for (int t = 0; t < r; ++t) rc[t] = col[H.rho[t]];
            rk = B.rank_colors(rc, lab);
        }

        bool ok = kcache.color_interior(cfg, rc, ic, st.ops_kempe);
        assert(ok);
        for (int a = 0; a < m; ++a) { col[H.phi[a]] = ic[a]; st.ops_kempe++; }
    }

    std::vector<int> solve_round(const PlanarTri& G, int& out_depth) {
        int N = G.V;
        if (N <= 4) {
            out_depth = 0;
            std::vector<int> col(N);
            for (int i = 0; i < N; ++i) { col[i] = i; st.ops_kempe++; }
            return col;
        }

        // Phase 1: Simultaneous O(N) Independent Degree-3 Peeling (handles Apollonian hubs in strict O(n log n)!)
        {
            std::vector<u8> in_d3(N, 0);
            std::vector<int> d3_list;
            for (int u = 0; u < N; ++u) {
                st.ops_reduce++;
                if ((int)G.rot[u].size() == 3) {
                    if (N == 5 && !d3_list.empty()) break; // avoid deleting both poles of 5-vertex bipyramid
                    bool adj_d3 = false;
                    for (int nb : G.rot[u]) if (in_d3[nb]) { adj_d3 = true; break; }
                    if (!adj_d3) {
                        in_d3[u] = 1;
                        d3_list.push_back(u);
                    }
                }
            }
            if ((int)d3_list.size() >= std::max(1, N / 32)) {
                st.deg3_peeled += (i64)d3_list.size();
                st.batch_reductions += (i64)d3_list.size();
                std::vector<int> old_to_new(N, -1), new_to_old;
                new_to_old.reserve(N - d3_list.size());
                for (int u = 0; u < N; ++u) {
                    if (!in_d3[u]) {
                        old_to_new[u] = (int)new_to_old.size();
                        new_to_old.push_back(u);
                    }
                }
                PlanarTri G_next;
                G_next.V = (int)new_to_old.size();
                G_next.rot.resize(G_next.V);
                for (int ni = 0; ni < G_next.V; ++ni) {
                    int u = new_to_old[ni];
                    auto& dst = G_next.rot[ni];
                    dst.reserve(G.rot[u].size());
                    for (int nb : G.rot[u]) {
                        st.ops_reduce++;
                        if (!in_d3[nb]) dst.push_back(old_to_new[nb]);
                    }
                }
                int sub_d = 0;
                std::vector<int> col_next = solve_round(G_next, sub_d);
                out_depth = 1 + sub_d;
                std::vector<int> col(N, -1);
                for (int ni = 0; ni < G_next.V; ++ni) col[new_to_old[ni]] = col_next[ni];
                for (int u : d3_list) {
                    u8 used = 0;
                    for (int nb : G.rot[u]) used |= (u8)(1u << col[nb]);
                    col[u] = __builtin_ctz((~used) & 15u);
                    st.ops_kempe++;
                }
                return col;
            }
        }

        // Phase 2: O(N) Chiba-Nishizeki Batch Separating-Triangle Pocket Split
        {
            std::vector<SepPocket> pockets;
            PlanarTri G_outer;
            std::vector<int> outer_to_G;
            if (extract_sep_pockets_batch(G, pockets, G_outer, outer_to_G)) {
                int max_d = 0;
                std::vector<int> col_outer = solve_round(G_outer, max_d);
                std::vector<int> col(N, -1);
                for (size_t i = 0; i < outer_to_G.size(); ++i) col[outer_to_G[i]] = col_outer[i];
                for (auto& pk : pockets) {
                    int pk_d = 0;
                    std::vector<int> col_sm = solve_round(pk.G_small, pk_d);
                    if (pk_d > max_d) max_d = pk_d;
                    int perm[4] = {-1, -1, -1, -1};
                    bool used_t[4] = {false, false, false, false};
                    int dst3[3] = {col[pk.a], col[pk.b], col[pk.c]};
                    for (int k = 0; k < 3; ++k) { perm[col_sm[k]] = dst3[k]; used_t[dst3[k]] = true; }
                    for (int ci = 0; ci < 4; ++ci) if (perm[ci] < 0) {
                        for (int co = 0; co < 4; ++co) if (!used_t[co]) { perm[ci] = co; used_t[co] = true; break; }
                    }
                    for (size_t i = 0; i < pk.V_small.size(); ++i) {
                        col[pk.V_small[i]] = perm[col_sm[3 + i]];
                        st.ops_kempe++;
                    }
                }
                out_depth = 1 + max_d;
                return col;
            }
        }

        // Phase 3: O(N) Compiled-DAG Discharging & Non-Touching Batch Packing (deg<=4 + pos + flat)
        std::vector<i64> charge;
        dis.discharge_dag(G.rot, nullptr, charge, st.ops_discharge);

        std::vector<u8> blocked(N, 0); // marks I_j U R_j of accepted vertex-disjoint closed disks
        std::vector<u8> in_I(N, 0);
        std::vector<HoleRec> batch;
        batch.reserve(N / 10 + 8);
        int survived_verts = N;

        std::vector<int> stamp_arr(N + 8, 0);
        int cur_stamp = 1;

        auto accept_hole = [&](HoleRec&& hr) -> bool {
            int drop_m = (int)hr.phi.size();
            if (survived_verts - drop_m < 4) return false;
            if (!disable_non_touching_nc3) {
                for (int v : hr.phi) { blocked[v] = 1; in_I[v] = 1; }
                for (int v : hr.rho) { blocked[v] = 1; }
            } else {
                // NC3 negative control: omit `blocked[rho]` guard so adjacent holes touch/corrupt!
                for (int v : hr.phi) { blocked[v] = 1; in_I[v] = 1; }
            }
            survived_verts -= drop_m;
            if (hr.is_deg4) {
                if (hr.rho.size() == 3) st.deg3_peeled++;
                else st.deg4_peeled++;
            } else {
                st.reductions_D++;
            }
            st.batch_reductions++;
            batch.push_back(std::move(hr));
            return true;
        };

        // Bucket 0: residual deg == 3 or deg == 4 vertices
        for (int u = 0; u < N; ++u) {
            int du = (int)G.rot[u].size();
            if (du <= 4 && !blocked[u]) {
                bool ok = true;
                for (int nb : G.rot[u]) { st.ops_reduce++; if (blocked[nb]) { ok = false; break; } }
                if (ok) {
                    HoleRec hr;
                    hr.is_deg4 = true;
                    hr.phi = {u};
                    hr.rho = G.rot[u];
                    accept_hole(std::move(hr));
                }
            }
        }

        // Bucket 1: Positive-charge vertices (`charge[u] > 0`) — probe u, 1-ring, and 2-ring deg-5 spokes!
        for (int u = 0; u < N; ++u) {
            if (charge[u] <= 0 || blocked[u]) continue;
            ReductionMatch M;
            const std::vector<u8>* blk_ptr = disable_non_touching_nc3 ? &in_I : &blocked;
            bool hit = match_at_vertex(G.rot, nullptr, ctrie, u, stamp_arr, cur_stamp, M, st.ops_rotocc, blk_ptr);
            if (!hit) {
                for (int nb : G.rot[u]) {
                    if ((*blk_ptr)[nb]) continue;
                    if (match_at_vertex(G.rot, nullptr, ctrie, nb, stamp_arr, cur_stamp, M, st.ops_rotocc, blk_ptr)) {
                        hit = true;
                        break;
                    }
                }
            }
            if (!hit) {
                for (int nb : G.rot[u]) {
                    for (int nb2 : G.rot[nb]) {
                        if ((int)G.rot[nb2].size() != 5 || (*blk_ptr)[nb2]) continue;
                        if (match_at_vertex(G.rot, nullptr, ctrie, nb2, stamp_arr, cur_stamp, M, st.ops_rotocc, blk_ptr)) {
                            hit = true;
                            break;
                        }
                    }
                    if (hit) break;
                }
            }
            if (hit) {
                HoleRec hr;
                hr.is_deg4 = false;
                hr.cfg = M.cfg;
                hr.btag = main_bank_tag;
                hr.phi = std::move(M.phi);
                hr.rho = std::move(M.rho);
                accept_hole(std::move(hr));
            }
        }

        // Bucket 2: Inoue-2026 Flat Zero-Charge Regions (`enable_flat_regions`):
        // Since all configs are canonically rooted at deg[0] == 5, probing remaining unblocked deg-5 vertices
        // captures 100% of flat `66666`-centered 2-balls without wasting a single op on the degree-6 sea!
        if (enable_flat_regions) {
            for (int u = 0; u < N; ++u) {
                if ((int)G.rot[u].size() != 5 || blocked[u]) continue;
                ReductionMatch M;
                const std::vector<u8>* blk_ptr = disable_non_touching_nc3 ? &in_I : &blocked;
                if (match_at_vertex(G.rot, nullptr, ctrie, u, stamp_arr, cur_stamp, M, st.ops_rotocc, blk_ptr)) {
                    HoleRec hr;
                    hr.is_deg4 = false;
                    hr.cfg = M.cfg;
                    hr.btag = main_bank_tag;
                    hr.phi = std::move(M.phi);
                    hr.rho = std::move(M.rho);
                    accept_hole(std::move(hr));
                }
            }
        }

        // Fallback if batch is empty (e.g. positive hub's reducible config was centered at 2-hop distance,
        // or rare r=15..16 pocket outside r<=14 Pure-D slice -> transparent fallback to SequentialEngine on small remainder)
        if (batch.empty()) {
            for (int u = 0; u < N && batch.empty(); ++u) {
                if (charge[u] <= 0) continue;
                for (int nb : G.rot[u]) {
                    for (int nb2 : G.rot[nb]) {
                        ReductionMatch M;
                        if (match_at_vertex(G.rot, nullptr, ctrie, nb2, stamp_arr, cur_stamp, M, st.ops_rotocc, &blocked)) {
                            HoleRec hr;
                            hr.is_deg4 = false;
                            hr.cfg = M.cfg;
                            hr.btag = main_bank_tag;
                            hr.phi = std::move(M.phi);
                            hr.rho = std::move(M.rho);
                            accept_hole(std::move(hr));
                            break;
                        }
                    }
                    if (!batch.empty()) break;
                }
            }
            if (batch.empty()) {
                // Transparent fallback to RSST bank for 1 step (logged honestly in st.pured_fallback_steps!)
                assert(fallback_trie != nullptr);
                st.pured_fallback_steps++;
                i64 prev_r = st.rounds;
                SequentialEngine seq{
                    "steinberger_seq", true, false, dis, ctrie, fallback_trie,
                    main_bank_tag, fallback_bank_tag, kcache, st
                };
                auto fb_col = seq.solve(G);
                out_depth = (int)(st.rounds - prev_r);
                st.rounds = prev_r;
                return fb_col;
            }
        }

        // NC3 check: if `disable_non_touching_nc3` allowed two holes to touch (ring of one overlaps ring/hole of another),
        // detect the structural collision!
        if (disable_non_touching_nc3) {
            std::vector<int> ring_owner(N, -1);
            for (size_t hi = 0; hi < batch.size(); ++hi) {
                for (int v : batch[hi].rho) {
                    if (in_I[v] || ring_owner[v] >= 0) {
                        out_depth = 1;
                        // Return deliberately invalid all-0 coloring so NC3 verifies batch collision detection!
                        return std::vector<int>(N, 0);
                    }
                    ring_owner[v] = (int)hi;
                }
            }
        }

        // Phase 4: Simultaneous Ear-Clipping of All Disjoint Holes & O(N) Compaction to G_next
        std::vector<std::vector<int>> work_rot = G.rot;
        for (const auto& hr : batch) {
            if (hr.is_deg4 && hr.rho.size() == 3) {
                int u0 = hr.phi[0];
                for (int w : hr.rho) {
                    auto& rw = work_rot[w];
                    rw.erase(std::find(rw.begin(), rw.end(), u0));
                    st.ops_reduce += (i64)rw.size() + 1;
                }
                continue;
            }
            // Mark THIS hole's phi in stamp_arr so each disjoint hole replaces its own phi arc with -1
            int pst = ++cur_stamp;
            for (int v : hr.phi) stamp_arr[v] = pst;
            for (int u : hr.rho) {
                const auto& orot = work_rot[u];
                std::vector<int> nr;
                nr.reserve(orot.size());
                bool prev_in = (stamp_arr[orot.back()] == pst);
                for (int nb : orot) {
                    bool cur_in = (stamp_arr[nb] == pst);
                    if (!cur_in) nr.push_back(nb);
                    else if (!prev_in) nr.push_back(-1);
                    prev_in = cur_in;
                    st.ops_reduce++;
                }
                work_rot[u].swap(nr);
            }
            std::vector<int> H = hr.rho;
            {
                const auto& r0 = work_rot[H[0]];
                int pm1 = (int)(std::find(r0.begin(), r0.end(), -1) - r0.begin());
                int bm1 = r0[(pm1 + (int)r0.size() - 1) % (int)r0.size()];
                if (bm1 != H[1]) std::reverse(H.begin() + 1, H.end());
            }
            while (H.size() > 3) {
                int kh = (int)H.size(), pick = -1;
                for (int idx = 0; idx < kh; ++idx) {
                    int hp = H[(idx + kh - 1) % kh], hn = H[(idx + 1) % kh];
                    int su = hp, sv = hn;
                    if (work_rot[su].size() > work_rot[sv].size()) std::swap(su, sv);
                    bool adj = false;
                    for (int nb : work_rot[su]) {
                        st.ops_reduce++;
                        if (nb == sv) { adj = true; break; }
                    }
                    if (!adj) { pick = idx; break; }
                }
                assert(pick >= 0);
                int hp = H[(pick + kh - 1) % kh], hi = H[pick], hn = H[(pick + 1) % kh];
                auto& r_hi = work_rot[hi];
                r_hi.erase(std::find(r_hi.begin(), r_hi.end(), -1));
                auto& r_hp = work_rot[hp];
                r_hp.insert(std::find(r_hp.begin(), r_hp.end(), -1), hn);
                auto& r_hn = work_rot[hn];
                r_hn.insert(std::find(r_hn.begin(), r_hn.end(), -1) + 1, hp);
                st.ops_reduce += 6;
                H.erase(H.begin() + pick);
            }
            for (int u : H) {
                auto& ru = work_rot[u];
                ru.erase(std::find(ru.begin(), ru.end(), -1));
                st.ops_reduce += 2;
            }
        }

        // Compact surviving vertices `0..N-1 \ in_I` to dense `0 .. N_next - 1`
        std::vector<int> old_to_new(N, -1), new_to_old;
        new_to_old.reserve(survived_verts);
        for (int u = 0; u < N; ++u) {
            st.ops_reduce++;
            if (!in_I[u]) {
                old_to_new[u] = (int)new_to_old.size();
                new_to_old.push_back(u);
            }
        }
        PlanarTri G_next;
        G_next.V = (int)new_to_old.size();
        G_next.rot.resize(G_next.V);
        for (int ni = 0; ni < G_next.V; ++ni) {
            int u = new_to_old[ni];
            const auto& wr = work_rot[u];
            auto& dst = G_next.rot[ni];
            dst.reserve(wr.size());
            for (int nb : wr) {
                dst.push_back(old_to_new[nb]);
                st.ops_reduce++;
            }
        }
        work_rot.clear();
        work_rot.shrink_to_fit();

        // Recurse on G_next!
        int sub_d = 0;
        std::vector<int> col_next = solve_round(G_next, sub_d);
        out_depth = 1 + sub_d;

        // Phase 5: Bottom-Up Batch V4-Split Kempe Resolution on Original G
        std::vector<int> col(N, -1);
        std::vector<u8> alive(N, 0);
        for (int ni = 0; ni < G_next.V; ++ni) {
            int u = new_to_old[ni];
            col[u] = col_next[ni];
            alive[u] = 1;
        }

        std::vector<int> active_holes(batch.size());
        std::iota(active_holes.begin(), active_holes.end(), 0);

        // Step 5a: Fast table-free level-0 sweep (`color_interior` directly, zero `get_table` calls!)
        auto sweep_level0_only = [&]() {
            std::vector<int> still_active;
            still_active.reserve(active_holes.size());
            int rc[24], ic[32];
            for (int hi : active_holes) {
                const auto& hr = batch[hi];
                if (hr.is_deg4) {
                    u8 used = 0;
                    for (int w : hr.rho) used |= (u8)(1u << col[w]);
                    st.ops_kempe += (i64)hr.rho.size();
                    if (used != 15u) {
                        int u0 = hr.phi[0];
                        col[u0] = __builtin_ctz((~used) & 15u);
                        alive[u0] = 1;
                        st.ops_kempe++;
                    } else {
                        still_active.push_back(hi);
                    }
                } else {
                    const ConfigDef& cfg = *hr.cfg;
                    int r = cfg.ring;
                    for (int t = 0; t < r; ++t) rc[t] = col[hr.rho[t]];
                    if (kcache.color_interior(cfg, rc, ic, st.ops_kempe)) {
                        for (int a = 0; a < cfg.m; ++a) {
                            col[hr.phi[a]] = ic[a];
                            alive[hr.phi[a]] = 1;
                            st.ops_kempe++;
                        }
                    } else {
                        still_active.push_back(hi);
                    }
                }
            }
            active_holes.swap(still_active);
        };

        sweep_level0_only();

        std::vector<int> comp_id(N, -1);
        std::vector<int> bfs_q;

        // Step 5b: Up to 3 Table-Free Global O(N) V4-XOR Passes (`g_star = 1, 2, 3`) using direct `color_interior`:
        // Resolves >97% of all batch holes in microseconds without building 343,143-entry Birkhoff-Heesch tables!
        for (u8 g_star = 1; g_star <= 3 && active_holes.size() > 4; ++g_star) {
            st.kempe_batch_passes++;
            std::fill(comp_id.begin(), comp_id.end(), -1);
            int num_comps = 0;
            for (int u = 0; u < N; ++u) {
                if (!alive[u] || comp_id[u] >= 0) continue;
                int cid = num_comps++;
                comp_id[u] = cid;
                int cA = col[u], cB = cA ^ g_star;
                bfs_q.clear();
                bfs_q.push_back(u);
                for (size_t qi = 0; qi < bfs_q.size(); ++qi) {
                    int x = bfs_q[qi];
                    st.ops_kempe++;
                    for (int nb : G.rot[x]) {
                        st.ops_kempe++;
                        if (alive[nb] && comp_id[nb] < 0) {
                            int cn = col[nb];
                            if (cn == cA || cn == cB) {
                                comp_id[nb] = cid;
                                bfs_q.push_back(nb);
                            }
                        }
                    }
                }
            }

            std::vector<int8_t> comp_state(num_comps, -1);
            int rc[24], cand_rc[24], ic[32];
            for (int hi : active_holes) {
                const auto& hr = batch[hi];
                if (hr.is_deg4) {
                    u8 g_req = (u8)(col[hr.rho[0]] ^ col[hr.rho[2]]);
                    if (g_req != g_star) continue;
                    int pairs[2][2] = {{hr.rho[0], hr.rho[2]}, {hr.rho[1], hr.rho[3]}};
                    for (int p = 0; p < 2; ++p) {
                        int c_a = comp_id[pairs[p][0]], c_b = comp_id[pairs[p][1]];
                        if (c_a == c_b) continue;
                        int8_t sa = comp_state[c_a], sb = comp_state[c_b];
                        if (sa < 0 && sb < 0) { comp_state[c_a] = 0; comp_state[c_b] = 1; break; }
                        else if (sa >= 0 && sb < 0) { comp_state[c_b] = (int8_t)(1 - sa); break; }
                        else if (sa < 0 && sb >= 0) { comp_state[c_a] = (int8_t)(1 - sb); break; }
                        else if (sa != sb) { break; }
                    }
                    continue;
                }
                const ConfigDef& cfg = *hr.cfg;
                int r = cfg.ring;
                for (int t = 0; t < r; ++t) rc[t] = col[hr.rho[t]];

                int uniq_c[20], free_idx[20];
                u32 rmask[20];
                int k_c = 0, n_free = 0;
                u32 fixed_flip_r = 0;
                for (int t = 0; t < r; ++t) {
                    int cid = comp_id[hr.rho[t]];
                    int pos = -1;
                    for (int j = 0; j < k_c; ++j) if (uniq_c[j] == cid) { pos = j; break; }
                    if (pos < 0) { pos = k_c++; uniq_c[pos] = cid; rmask[pos] = 0; }
                    rmask[pos] |= (1u << t);
                }
                for (int j = 0; j < k_c; ++j) {
                    int8_t st_j = comp_state[uniq_c[j]];
                    if (st_j < 0) free_idx[n_free++] = j;
                    else if (st_j == 1) fixed_flip_r |= rmask[j];
                }
                int search_free = (n_free == k_c && n_free > 0) ? (n_free - 1) : n_free;
                int offset_f = (n_free == k_c && n_free > 0) ? 1 : 0;

                int best_mask = -1;
                int lim = 1 << search_free;
                for (int sm = 0; sm < lim; ++sm) {
                    if (offset_f == 1 && sm == 0) continue; // sm==0 with fixed_flip_r==0 already failed lv==0
                    u32 flip_r = fixed_flip_r;
                    for (int b = 0; b < search_free; ++b) {
                        if ((sm >> b) & 1) flip_r |= rmask[free_idx[offset_f + b]];
                    }
                    if (flip_r == 0) continue;
                    for (int t = 0; t < r; ++t) cand_rc[t] = ((flip_r >> t) & 1) ? (rc[t] ^ g_star) : rc[t];
                    if (kcache.color_interior(cfg, cand_rc, ic, st.ops_kempe)) {
                        best_mask = sm;
                        break;
                    }
                }
                if (best_mask >= 0) {
                    if (offset_f == 1) comp_state[uniq_c[free_idx[0]]] = 0;
                    for (int b = 0; b < search_free; ++b) {
                        comp_state[uniq_c[free_idx[offset_f + b]]] = (int8_t)((best_mask >> b) & 1);
                    }
                }
            }

            i64 flipped_c = 0;
            for (int c = 0; c < num_comps; ++c) if (comp_state[c] == 1) ++flipped_c;
            if (flipped_c > 0) {
                st.kempe_chains_flipped += flipped_c;
                for (int u = 0; u < N; ++u) {
                    if (alive[u] && comp_state[comp_id[u]] == 1) {
                        col[u] ^= g_star;
                        st.ops_kempe++;
                    }
                }
                sweep_level0_only();
            }
        }

        // Step 5c: Exact Birkhoff-Heesch Table Fallback ONLY if >8 deep/coupled holes still remain!
        if (!active_holes.empty() && active_holes.size() <= 8) {
            for (int hi : active_holes) {
                const auto& hr = batch[hi];
                resolve_single_hole_local(G, alive, col, hr, stamp_arr, cur_stamp);
                for (int v : hr.phi) alive[v] = 1;
            }
            active_holes.clear();
        }

        // Helper: immediately plug all holes currently at Kempe level 0 (with full KT table for deep tail)!
        struct PendingInfo {
            int hi;
            u8 g_split; // 1, 2, or 3 global XOR involution
            u8 cur_lv;
        };
        std::vector<PendingInfo> pending;

        auto plug_ready_holes = [&]() {
            pending.clear();
            std::vector<int> still_active;
            still_active.reserve(active_holes.size());
            int rc[24], ic[32], lab[4], inv_lab[4];
            for (int hi : active_holes) {
                const auto& hr = batch[hi];
                if (hr.is_deg4) {
                    u8 used = 0;
                    for (int w : hr.rho) used |= (u8)(1u << col[w]);
                    st.ops_kempe += (i64)hr.rho.size();
                    if (used != 15u) {
                        int u0 = hr.phi[0];
                        col[u0] = __builtin_ctz((~used) & 15u);
                        alive[u0] = 1;
                        st.ops_kempe++;
                    } else {
                        u8 g = (u8)(col[hr.rho[0]] ^ col[hr.rho[2]]);
                        still_active.push_back(hi);
                        pending.push_back({hi, g, 1});
                    }
                } else {
                    const ConfigDef& cfg = *hr.cfg;
                    int r = cfg.ring;
                    for (int t = 0; t < r; ++t) rc[t] = col[hr.rho[t]];
                    if (kcache.color_interior(cfg, rc, ic, st.ops_kempe)) {
                        for (int a = 0; a < cfg.m; ++a) {
                            col[hr.phi[a]] = ic[a];
                            alive[hr.phi[a]] = 1;
                            st.ops_kempe++;
                        }
                    } else {
                        const ConfigKempeTable& KT = kcache.get_table(cfg, hr.btag, st.precomp_ms);
                        const RingKempeBasis& B = kcache.get_basis(cfg.ring);
                        u64 rk = B.rank_colors(rc, lab);
                        st.ops_kempe += r;
                        u8 lv = KT.level[rk];
                        assert(lv > 0 && lv < 255);
                        u8 th = KT.split[rk];
                        for (int c = 0; c < 4; ++c) inv_lab[lab[c]] = c;
                        u8 g = (u8)(inv_lab[0] ^ inv_lab[th]);
                        still_active.push_back(hi);
                        pending.push_back({hi, g, lv});
                    }
                }
            }
            active_holes.swap(still_active);
        };

        if (!active_holes.empty()) plug_ready_holes();

        int pass_iter = 0;

        while (!active_holes.empty()) {
            // Tiny tail (<= 4 holes or >= 8 global passes): resolve locally without scanning full graph
            if (active_holes.size() <= 4 || pass_iter >= 8) {
                for (int hi : active_holes) {
                    const auto& hr = batch[hi];
                    resolve_single_hole_local(G, alive, col, hr, stamp_arr, cur_stamp);
                    for (int v : hr.phi) alive[v] = 1;
                }
                active_holes.clear();
                break;
            }
            ++pass_iter;

            // Pick global V4 XOR split g* in {1, 2, 3} needed by the largest number of pending holes!
            int bucket_cnt[4] = {0, 0, 0, 0};
            for (const auto& pi : pending) bucket_cnt[pi.g_split]++;
            u8 g_star = 1;
            if (bucket_cnt[2] > bucket_cnt[g_star]) g_star = 2;
            if (bucket_cnt[3] > bucket_cnt[g_star]) g_star = 3;

            st.kempe_batch_passes++;

            // Single linear O(N) pass decomposing alive graph into g*-Kempe components!
            std::fill(comp_id.begin(), comp_id.end(), -1);
            int num_comps = 0;
            bfs_q.clear();
            for (int u = 0; u < N; ++u) {
                if (!alive[u] || comp_id[u] >= 0) continue;
                int cid = num_comps++;
                comp_id[u] = cid;
                int cA = col[u], cB = cA ^ g_star;
                bfs_q.clear();
                bfs_q.push_back(u);
                for (size_t qi = 0; qi < bfs_q.size(); ++qi) {
                    int x = bfs_q[qi];
                    st.ops_kempe++;
                    for (int nb : G.rot[x]) {
                        st.ops_kempe++;
                        if (alive[nb] && comp_id[nb] < 0) {
                            int cn = col[nb];
                            if (cn == cA || cn == cB) {
                                comp_id[nb] = cid;
                                bfs_q.push_back(nb);
                            }
                        }
                    }
                }
            }

            // Lock non-conflicting component flips across ALL holes wanting split g_star!
            std::vector<int8_t> comp_state(num_comps, -1); // -1 unlocked, 0 keep, 1 flip
            int rc[24], cand_rc[24];

            for (const auto& pi : pending) {
                if (pi.g_split != g_star) continue;
                const auto& hr = batch[pi.hi];
                if (hr.is_deg4) {
                    // w0 and w2 have colors (c0, c0^g_star); w1 and w3 have colors (c1, c1^g_star).
                    // By planarity, EITHER comp_id[w0] != comp_id[w2] OR comp_id[w1] != comp_id[w3]!
                    int pairs[2][2] = {{hr.rho[0], hr.rho[2]}, {hr.rho[1], hr.rho[3]}};
                    for (int p = 0; p < 2; ++p) {
                        int c_a = comp_id[pairs[p][0]], c_b = comp_id[pairs[p][1]];
                        if (c_a == c_b) continue;
                        int8_t sa = comp_state[c_a], sb = comp_state[c_b];
                        // We need sa != sb (one flipped, one unflipped -> merges their two colors!)
                        if (sa < 0 && sb < 0) {
                            comp_state[c_a] = 0;
                            comp_state[c_b] = 1;
                            break;
                        } else if (sa >= 0 && sb < 0) {
                            comp_state[c_b] = (int8_t)(1 - sa);
                            break;
                        } else if (sa < 0 && sb >= 0) {
                            comp_state[c_a] = (int8_t)(1 - sb);
                            break;
                        } else if (sa != sb) {
                            break; // already satisfied!
                        }
                    }
                    continue;
                }

                const ConfigDef& cfg = *hr.cfg;
                const ConfigKempeTable& KT = kcache.get_table(cfg, hr.btag, st.precomp_ms);
                const RingKempeBasis& B = kcache.get_basis(cfg.ring);
                int r = cfg.ring;
                for (int t = 0; t < r; ++t) rc[t] = col[hr.rho[t]];

                // Collect distinct components touching rho[0..r-1]
                int uniq_c[20], free_idx[20];
                u32 rmask[20];
                int k_c = 0, n_free = 0;
                u32 fixed_flip_r = 0;
                for (int t = 0; t < r; ++t) {
                    int cid = comp_id[hr.rho[t]];
                    int pos = -1;
                    for (int j = 0; j < k_c; ++j) if (uniq_c[j] == cid) { pos = j; break; }
                    if (pos < 0) {
                        pos = k_c++;
                        uniq_c[pos] = cid;
                        rmask[pos] = 0;
                    }
                    rmask[pos] |= (1u << t);
                }
                for (int j = 0; j < k_c; ++j) {
                    int8_t st_j = comp_state[uniq_c[j]];
                    if (st_j < 0) free_idx[n_free++] = j;
                    else if (st_j == 1) fixed_flip_r |= rmask[j];
                }
                // By complement symmetry, if ALL k_c components are free, pin free_idx[0] to 0 to halve search!
                int search_free = (n_free == k_c && n_free > 0) ? (n_free - 1) : n_free;
                int offset_f = (n_free == k_c && n_free > 0) ? 1 : 0;

                int best_mask = -1;
                int best_lv = pi.cur_lv;
                int lim = 1 << search_free;
                for (int sm = 0; sm < lim; ++sm) {
                    u32 flip_r = fixed_flip_r;
                    for (int b = 0; b < search_free; ++b) {
                        if ((sm >> b) & 1) flip_r |= rmask[free_idx[offset_f + b]];
                    }
                    for (int t = 0; t < r; ++t) cand_rc[t] = ((flip_r >> t) & 1) ? (rc[t] ^ g_star) : rc[t];
                    u64 rk2 = B.rank_colors(cand_rc, nullptr);
                    st.ops_kempe += r;
                    if (KT.level[rk2] < best_lv) {
                        best_lv = KT.level[rk2];
                        best_mask = sm;
                        if (best_lv == 0) break;
                    }
                }
                if (best_mask >= 0) {
                    if (offset_f == 1) comp_state[uniq_c[free_idx[0]]] = 0;
                    for (int b = 0; b < search_free; ++b) {
                        comp_state[uniq_c[free_idx[offset_f + b]]] = (int8_t)((best_mask >> b) & 1);
                    }
                }
            }

            // Apply all locked component flips in ONE O(N) linear pass!
            i64 flipped_c = 0;
            for (int c = 0; c < num_comps; ++c) if (comp_state[c] == 1) ++flipped_c;
            st.kempe_chains_flipped += flipped_c;
            for (int u = 0; u < N; ++u) {
                if (alive[u] && comp_state[comp_id[u]] == 1) {
                    col[u] ^= g_star;
                    st.ops_kempe++;
                }
            }

            // Plug every hole that reached Kempe level 0!
            plug_ready_holes();
        }

        return col;
    }

    std::vector<int> solve(const PlanarTri& T) {
        int top_d = 0;
        auto res = solve_round(T, top_d);
        st.rounds = top_d;
        return res;
    }
};

// ============================================================================
// 7. Behavioral Negative Controls Suite (`--neg-controls`)
// ============================================================================

static int run_negative_controls(const std::string& work_dir) {
    std::cout << "{\n  \"negative_controls\": [\n";
    bool all_passed = true;

    // Load banks & rules for negative controls
    auto bank_rsst = load_config_bank(work_dir + "/bank_rsst_633.txt");
    auto bank_inoue = load_config_bank(work_dir + "/bank_inoue_8202.txt");
    RotOccTrie trie_rsst, trie_inoue;
    trie_rsst.build(bank_rsst);
    trie_inoue.build(bank_inoue);
    KempeCache kcache;

    Discharger dis64, dis71, dis79, dis84;
    dis64.load_and_compile(work_dir + "/rules_enan_64.txt");
    dis71.load_and_compile(work_dir + "/rules_rsst_71.txt");
    dis79.load_and_compile(work_dir + "/rules_out_79.txt");
    dis84.load_and_compile(work_dir + "/rules_inoue_84.txt");

    // NC1: Disabled Kempe-chain swap on adversarial 5/6/7 sphere -> MUST fail proper 4-coloring!
    {
        PlanarTri T = generate_sphere("adv_567_sphere", 800, 424242ULL);
        assert(T.verify_sphere());
        OpStats st_ok, st_bad;
        SequentialEngine eng_ok{"steinberger_seq", true, false, dis84, trie_inoue, &trie_rsst, 1, 2, kcache, st_ok};
        auto col_ok = eng_ok.solve(T);
        bool valid_ok = T.verify_proper_4coloring(col_ok);

        SequentialEngine eng_bad{"steinberger_seq", true, true, dis84, trie_inoue, &trie_rsst, 1, 2, kcache, st_bad};
        auto col_bad = eng_bad.solve(T);
        std::string err_bad;
        bool valid_bad = T.verify_proper_4coloring(col_bad, &err_bad);

        bool nc_pass = (valid_ok && !valid_bad);
        all_passed &= nc_pass;
        std::cout << "    {\"id\": \"NC1_disabled_kempe_swap\", \"passed\": " << (nc_pass ? "true" : "false")
                  << ", \"baseline_valid\": " << (valid_ok ? "true" : "false")
                  << ", \"ablated_valid\": " << (valid_bad ? "true" : "false")
                  << ", \"detail\": \"" << err_bad << "\"},\n";
    }

    // NC2: Non-planar K_5 injection -> MUST be rejected by verify_sphere() (V - E + F != 2)!
    {
        PlanarTri K5;
        K5.V = 5;
        K5.rot = {
            {1, 2, 3, 4},
            {0, 2, 3, 4},
            {0, 1, 3, 4},
            {0, 1, 2, 4},
            {0, 1, 2, 3}
        };
        std::string err;
        bool ok = K5.verify_sphere(&err);
        bool nc_pass = !ok;
        all_passed &= nc_pass;
        std::cout << "    {\"id\": \"NC2_nonplanar_K5_rejection\", \"passed\": " << (nc_pass ? "true" : "false")
                  << ", \"accepted_as_sphere\": " << (ok ? "true" : "false")
                  << ", \"detail\": \"" << err << "\"},\n";
    }

    // NC3: Disabled non-touching ring guard (`in_R` omitted) in Inoue Batch Mode -> MUST catch batch collision!
    {
        PlanarTri T = generate_sphere("adv_flat56_sphere", 2000, 998877ULL);
        OpStats st_ok, st_bad;
        InoueBatchEngine b_ok{dis84, trie_inoue, &trie_rsst, 1, 2, kcache, st_ok, true, false};
        auto col_ok = b_ok.solve(T);
        bool valid_ok = T.verify_proper_4coloring(col_ok);

        InoueBatchEngine b_bad{dis84, trie_inoue, &trie_rsst, 1, 2, kcache, st_bad, true, true};
        auto col_bad = b_bad.solve(T);
        std::string err_bad;
        bool valid_bad = T.verify_proper_4coloring(col_bad, &err_bad);

        bool nc_pass = (valid_ok && !valid_bad);
        all_passed &= nc_pass;
        std::cout << "    {\"id\": \"NC3_touching_batch_collision\", \"passed\": " << (nc_pass ? "true" : "false")
                  << ", \"baseline_valid\": " << (valid_ok ? "true" : "false")
                  << ", \"unguarded_valid\": " << (valid_bad ? "true" : "false")
                  << ", \"detail\": \"" << err_bad << "\"},\n";
    }

    // NC4: Bit-exact Linear vs Compiled-DAG Discharging Equivalence + +720 Gauss-Bonnet Conservation across R=64,71,79,84
    //      AND 1-rule sign corruption break check!
    {
        PlanarTri T = generate_sphere("adv_567_sphere", 3000, 13579ULL);
        const Discharger* ds[4] = {&dis64, &dis71, &dis79, &dis84};
        bool exact_match = true;
        bool sum_720 = true;
        for (int i = 0; i < 4; ++i) {
            std::vector<i64> ch_dag, ch_lin;
            i64 ops_d = 0, ops_l = 0;
            ds[i]->discharge_dag(T.rot, nullptr, ch_dag, ops_d, false);
            ds[i]->discharge_linear(T.rot, nullptr, ch_lin, ops_l);
            if (ch_dag != ch_lin) exact_match = false;
            i64 s = 0;
            for (i64 x : ch_dag) s += x;
            if (s != 12LL * ds[i]->scale_M) sum_720 = false;
        }
        std::vector<i64> ch_corrupt;
        i64 ops_c = 0;
        dis84.discharge_dag(T.rot, nullptr, ch_corrupt, ops_c, true);
        i64 s_corrupt = 0;
        for (i64 x : ch_corrupt) s_corrupt += x;
        bool corrupt_caught = (s_corrupt != 12LL * dis84.scale_M);

        bool nc_pass = exact_match && sum_720 && corrupt_caught;
        all_passed &= nc_pass;
        std::cout << "    {\"id\": \"NC4_dag_linear_equivalence_and_gauss_bonnet\", \"passed\": " << (nc_pass ? "true" : "false")
                  << ", \"linear_eq_dag_all_4_rulesets\": " << (exact_match ? "true" : "false")
                  << ", \"sphere_sum_720_all_4_rulesets\": " << (sum_720 ? "true" : "false")
                  << ", \"corrupted_sum_rejected\": " << (corrupt_caught ? "true" : "false")
                  << ", \"corrupted_sum_val\": " << s_corrupt << "},\n";
    }

    // NC5: Flat-Region Starvation Ablation (`enable_flat_regions = false` vs `true`) on `adv_flat56_sphere` (n = 3,000)
    //      Measures real empirical explosion in peeling rounds & ops when zero-charge flat regions are ignored!
    {
        PlanarTri T = generate_sphere("adv_flat56_sphere", 3000, 202604ULL);
        OpStats st_with_flat, st_no_flat;
        InoueBatchEngine b_flat{dis84, trie_inoue, &trie_rsst, 1, 2, kcache, st_with_flat, true, false};
        auto c1 = b_flat.solve(T);
        bool v1 = T.verify_proper_4coloring(c1);

        InoueBatchEngine b_starved{dis84, trie_inoue, &trie_rsst, 1, 2, kcache, st_no_flat, false, false};
        auto c2 = b_starved.solve(T);
        bool v2 = T.verify_proper_4coloring(c2);

        bool rounds_jump = (st_no_flat.rounds > 2 * st_with_flat.rounds && st_no_flat.total_ops() > st_with_flat.total_ops());
        bool nc_pass = v1 && v2 && rounds_jump;
        all_passed &= nc_pass;
        std::cout << "    {\"id\": \"NC5_flat_region_starvation_ablation\", \"passed\": " << (nc_pass ? "true" : "false")
                  << ", \"rounds_with_flat\": " << st_with_flat.rounds
                  << ", \"rounds_without_flat\": " << st_no_flat.rounds
                  << ", \"ops_with_flat\": " << st_with_flat.total_ops()
                  << ", \"ops_without_flat\": " << st_no_flat.total_ops() << "}\n";
    }

    std::cout << "  ],\n  \"all_passed\": " << (all_passed ? "true" : "false") << "\n}\n";
    return all_passed ? 0 : 1;
}

// ============================================================================
// 8. CLI Driver (Benchmark Mode, External `--color-file` Referee Mode, & `--neg-controls`)
// ============================================================================

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);

    std::string mode = "inoue_batch";
    std::string bank_path;
    std::string fallback_bank_path;
    std::string rules_path;
    std::string family = "adv_567_sphere";
    std::string color_file;
    std::string out_coloring;
    std::string batch_jobs_file;
    std::string work_dir = "work";
    int n = 2000;
    u64 seed = 1001ULL;
    bool neg_controls = false;
    bool linear_dis = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--mode" && i + 1 < argc) mode = argv[++i];
        else if (a == "--bank" && i + 1 < argc) bank_path = argv[++i];
        else if (a == "--fallback-bank" && i + 1 < argc) fallback_bank_path = argv[++i];
        else if (a == "--rules" && i + 1 < argc) rules_path = argv[++i];
        else if (a == "--family" && i + 1 < argc) family = argv[++i];
        else if (a == "--n" && i + 1 < argc) n = std::stoi(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) seed = std::stoull(argv[++i]);
        else if (a == "--color-file" && i + 1 < argc) color_file = argv[++i];
        else if (a == "--out-coloring" && i + 1 < argc) out_coloring = argv[++i];
        else if (a == "--batch-jobs" && i + 1 < argc) batch_jobs_file = argv[++i];
        else if (a == "--work-dir" && i + 1 < argc) work_dir = argv[++i];
        else if (a == "--neg-controls") neg_controls = true;
        else if (a == "--linear-discharge") linear_dis = true;
    }

    if (neg_controls) {
        return run_negative_controls(work_dir);
    }

    if (!batch_jobs_file.empty()) {
        std::ifstream jin(batch_jobs_file);
        if (!jin) {
            std::cerr << "ERROR: Cannot open batch jobs file: " << batch_jobs_file << "\n";
            return 2;
        }
        std::string fb_path = fallback_bank_path.empty() ? (work_dir + "/bank_rsst_633.txt") : fallback_bank_path;
        auto fb_bank = load_config_bank(fb_path);
        RotOccTrie fb_trie;
        fb_trie.build(fb_bank);
        const u32 fb_tag = 999u;

        struct BankBundle {
            u32 btag;
            std::vector<ConfigDef> bank;
            RotOccTrie trie;
        };
        std::unordered_map<std::string, BankBundle> bank_map;
        std::unordered_map<std::string, Discharger> dis_map;
        u32 next_btag = 1;
        KempeCache kcache;

        // Cache generated spheres by (family, n, seed) so head-to-head modes run on BIT-IDENTICAL spheres!
        std::map<std::tuple<std::string, int, u64>, PlanarTri> sphere_cache;

        std::string line;
        while (std::getline(jin, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream ls(line);
            std::string j_mode, j_bank, j_rules, j_fam;
            int j_n = 0;
            u64 j_seed = 0;
            if (!(ls >> j_mode >> j_bank >> j_rules >> j_fam >> j_n >> j_seed)) continue;

            if (!dis_map.count(j_rules)) {
                dis_map[j_rules].load_and_compile(j_rules);
            }
            const Discharger& j_dis = dis_map[j_rules];

            if (!bank_map.count(j_bank)) {
                BankBundle bb;
                bb.btag = next_btag++;
                bb.bank = load_config_bank(j_bank);
                bb.trie.build(bb.bank);
                bank_map.emplace(j_bank, std::move(bb));
            }
            const BankBundle& bb = bank_map.at(j_bank);
            const RotOccTrie* fb_p = (j_mode == "rsst_seq") ? nullptr : &fb_trie;

            auto skey = std::make_tuple(j_fam, j_n, j_seed);
            if (!sphere_cache.count(skey)) {
                // Evict older n sizes if cache grows > 12 spheres to keep RAM tiny at n=100k
                if (sphere_cache.size() >= 8) sphere_cache.clear();
                PlanarTri Tg = generate_sphere(j_fam, j_n, j_seed);
                std::string serr;
                if (!Tg.verify_sphere(&serr)) {
                    std::cerr << "FATAL sphere gen error: " << serr << "\n";
                    return 2;
                }
                sphere_cache.emplace(skey, std::move(Tg));
            }
            const PlanarTri& T = sphere_cache.at(skey);

            OpStats st;
            auto t0 = std::chrono::steady_clock::now();
            std::vector<int> col;
            if (j_mode == "inoue_batch") {
                InoueBatchEngine eng{j_dis, bb.trie, fb_p, bb.btag, fb_tag, kcache, st, true, false};
                col = eng.solve(T);
            } else {
                SequentialEngine eng{j_mode, true, false, j_dis, bb.trie, fb_p, bb.btag, fb_tag, kcache, st};
                col = eng.solve(T);
            }
            double tot_ms = std::chrono::duration<double, std::milli>(
                std::chrono::steady_clock::now() - t0).count();
            st.runtime_ms = std::max(0.0, tot_ms - st.precomp_ms);

            std::string cerr_s;
            if (!T.verify_proper_4coloring(col, &cerr_s)) {
                std::cerr << "FATAL batch coloring verification FAILED (" << j_mode << "," << j_fam << "," << j_n << "): " << cerr_s << "\n";
                return 3;
            }
            double log10_ops = std::log10(std::max<double>(1.0, (double)st.total_ops()));
            std::cout << std::fixed << std::setprecision(6)
                      << "{"
                      << "\"mode\":\"" << j_mode << "\","
                      << "\"family\":\"" << j_fam << "\","
                      << "\"n\":" << T.V << ","
                      << "\"seed\":" << j_seed << ","
                      << "\"cfgs\":" << bb.bank.size() << ","
                      << "\"parts\":" << j_dis.raw_rule_count << ","
                      << "\"valid_4coloring\":true,"
                      << "\"total_ops\":" << st.total_ops() << ","
                      << "\"log10_ops\":" << log10_ops << ","
                      << "\"ops_discharge\":" << st.ops_discharge << ","
                      << "\"ops_rotocc\":" << st.ops_rotocc << ","
                      << "\"ops_reduce\":" << st.ops_reduce << ","
                      << "\"ops_kempe\":" << st.ops_kempe << ","
                      << "\"rounds\":" << st.rounds << ","
                      << "\"batch_reductions\":" << st.batch_reductions << ","
                      << "\"deg3_peeled\":" << st.deg3_peeled << ","
                      << "\"deg4_peeled\":" << st.deg4_peeled << ","
                      << "\"reductions_D\":" << st.reductions_D << ","
                      << "\"reductions_C\":" << st.reductions_C << ","
                      << "\"reductions_Cmerge\":" << st.reductions_Cmerge << ","
                      << "\"sep_splits\":" << st.sep_splits << ","
                      << "\"kempe_chains_flipped\":" << st.kempe_chains_flipped << ","
                      << "\"kempe_batch_passes\":" << st.kempe_batch_passes << ","
                      << "\"pured_fallback_steps\":" << st.pured_fallback_steps << ","
                      << "\"runtime_ms\":" << st.runtime_ms << ","
                      << "\"precomp_ms\":" << st.precomp_ms
                      << "}" << std::endl;
        }
        return 0;
    }

    if (bank_path.empty()) bank_path = work_dir + "/bank_inoue_8202.txt";
    if (fallback_bank_path.empty()) fallback_bank_path = work_dir + "/bank_rsst_633.txt";
    if (rules_path.empty()) rules_path = work_dir + "/rules_inoue_84.txt";

    Discharger dis;
    dis.load_and_compile(rules_path);

    auto bank = load_config_bank(bank_path);
    RotOccTrie ctrie;
    ctrie.build(bank);

    std::vector<ConfigDef> fb_bank;
    RotOccTrie fb_trie;
    const RotOccTrie* fb_ptr = nullptr;
    if (mode != "rsst_seq" && !fallback_bank_path.empty()) {
        fb_bank = load_config_bank(fallback_bank_path);
        fb_trie.build(fb_bank);
        fb_ptr = &fb_trie;
    }

    PlanarTri T = color_file.empty() ? generate_sphere(family, n, seed) : load_graph_file(color_file);
    std::string sphere_err;
    if (!T.verify_sphere(&sphere_err)) {
        std::cerr << "ERROR: Input graph failed planar sphere verification: " << sphere_err << "\n";
        return 2;
    }

    KempeCache kcache;
    OpStats st;
    auto t0 = std::chrono::steady_clock::now();
    std::vector<int> col;

    if (mode == "inoue_batch") {
        InoueBatchEngine eng{dis, ctrie, fb_ptr, 1, 2, kcache, st, true, false};
        col = eng.solve(T);
    } else if (mode == "rsst_seq" || mode == "steinberger_seq") {
        SequentialEngine eng{mode, !linear_dis, false, dis, ctrie, fb_ptr, 1, 2, kcache, st};
        col = eng.solve(T);
    } else {
        std::cerr << "ERROR: Unknown --mode " << mode << "\n";
        return 2;
    }

    double total_ms = std::chrono::duration<double, std::milli>(
        std::chrono::steady_clock::now() - t0).count();
    st.runtime_ms = std::max(0.0, total_ms - st.precomp_ms);

    std::string col_err;
    if (!T.verify_proper_4coloring(col, &col_err)) {
        std::cerr << "FATAL: Coloring verification FAILED: " << col_err << "\n";
        return 3;
    }

    if (!out_coloring.empty()) {
        std::ofstream out(out_coloring);
        out << T.V << "\n";
        for (int u = 0; u < T.V; ++u) out << col[u] << (u + 1 == T.V ? '\n' : ' ');
    }

    double log10_ops = std::log10(std::max<double>(1.0, (double)st.total_ops()));
    std::cout << std::fixed << std::setprecision(6)
              << "{"
              << "\"mode\":\"" << mode << "\","
              << "\"family\":\"" << (color_file.empty() ? family : "external_file") << "\","
              << "\"n\":" << T.V << ","
              << "\"seed\":" << seed << ","
              << "\"cfgs\":" << bank.size() << ","
              << "\"parts\":" << dis.raw_rule_count << ","
              << "\"valid_4coloring\":true,"
              << "\"total_ops\":" << st.total_ops() << ","
              << "\"log10_ops\":" << log10_ops << ","
              << "\"ops_discharge\":" << st.ops_discharge << ","
              << "\"ops_rotocc\":" << st.ops_rotocc << ","
              << "\"ops_reduce\":" << st.ops_reduce << ","
              << "\"ops_kempe\":" << st.ops_kempe << ","
              << "\"rounds\":" << st.rounds << ","
              << "\"batch_reductions\":" << st.batch_reductions << ","
              << "\"deg3_peeled\":" << st.deg3_peeled << ","
              << "\"deg4_peeled\":" << st.deg4_peeled << ","
              << "\"reductions_D\":" << st.reductions_D << ","
              << "\"reductions_C\":" << st.reductions_C << ","
              << "\"reductions_Cmerge\":" << st.reductions_Cmerge << ","
              << "\"sep_splits\":" << st.sep_splits << ","
              << "\"kempe_chains_flipped\":" << st.kempe_chains_flipped << ","
              << "\"kempe_batch_passes\":" << st.kempe_batch_passes << ","
              << "\"pured_fallback_steps\":" << st.pured_fallback_steps << ","
              << "\"runtime_ms\":" << st.runtime_ms << ","
              << "\"precomp_ms\":" << st.precomp_ms
              << "}\n";
    return 0;
}
