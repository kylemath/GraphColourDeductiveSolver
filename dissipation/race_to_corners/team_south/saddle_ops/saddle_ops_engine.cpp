// saddle_ops_engine.cpp
// Party D4 (@south-saddle-ops): Empirical Z = log10(ops) & South Hill Saddle-Pass Profiler
//
// Measures real primitive operations (no hardcoded logOps!) across:
//   1. CLASSIC_SEQ_SCAN / CLASSIC_SEQ_INC : Classic South Hill (C=1476..1936, R=487)
//   2. SE_COMPILED_SCAN / SE_COMPILED_INC : South-East Compiled Pass (C=1200, R=800..1200, DAG+RotOccTrie)
//   3. SW_BATCH_MIS                       : South-West Batch-Parallel MIS Pass (C=1500..2200, R=442..487)
//
// Build:
//   clang++ -O3 -march=native -std=c++17 -Wall -Wextra -o saddle_ops_engine saddle_ops_engine.cpp

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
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
#include <utility>
#include <vector>

using u8 = uint8_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;

inline u8 deg_to_code(int d) {
    if (d < 5) return 0;
    if (d >= 9) return 5;
    return (u8)(d - 4); // 5->1, 6->2, 7->3, 8->4
}

// ============================================================================
// 1. Planar Triangulation & Min-Deg-5 Generator
// ============================================================================

struct PlanarTri {
    int V = 0;
    std::vector<std::vector<int>> rot; // CCW neighbors

    bool verify_sphere(std::string* err = nullptr) const {
        if (V < 4 || (int)rot.size() != V) {
            if (err) *err = "bad_V";
            return false;
        }
        i64 dart_cnt = 0;
        for (int u = 0; u < V; ++u) {
            int d = (int)rot[u].size();
            if (d < 3) {
                if (err) *err = "deg_lt_3";
                return false;
            }
            dart_cnt += d;
            std::vector<int> s = rot[u];
            std::sort(s.begin(), s.end());
            for (int i = 0; i < d; ++i) {
                if (s[i] < 0 || s[i] >= V || s[i] == u) {
                    if (err) *err = "bad_nbr";
                    return false;
                }
                if (i > 0 && s[i] == s[i - 1]) {
                    if (err) *err = "multi_edge";
                    return false;
                }
            }
        }
        if (dart_cnt != 6LL * V - 12LL) {
            if (err) *err = "euler_mismatch";
            return false;
        }
        // Verify triangle face consistency: if v is followed by w in rot[u],
        // then u must be followed by v in rot[w]? Wait: in CCW rot around u,
        // triangle (u, v, w) has CCW order u->v->w, so around w, u precedes v,
        // i.e. next_ccw(rot[w], u) == v.
        for (int u = 0; u < V; ++u) {
            int du = (int)rot[u].size();
            for (int i = 0; i < du; ++i) {
                int v = rot[u][i];
                int w = rot[u][(i + 1) % du];
                const auto& rw = rot[w];
                auto it = std::find(rw.begin(), rw.end(), u);
                if (it == rw.end()) {
                    if (err) *err = "missing_back_edge";
                    return false;
                }
                int idx = (int)(it - rw.begin());
                if (rw[(idx + 1) % rw.size()] != v) {
                    if (err) *err = "face_orient_mismatch";
                    return false;
                }
            }
        }
        return true;
    }

    int min_deg() const {
        int md = 1e9;
        for (int u = 0; u < V; ++u) md = std::min(md, (int)rot[u].size());
        return md;
    }
};

static PlanarTri make_icosahedron() {
    PlanarTri G;
    G.V = 12;
    G.rot = {
        {1, 2, 3, 4, 5},
        {0, 5, 6, 7, 2},
        {0, 1, 7, 8, 3},
        {0, 2, 8, 9, 4},
        {0, 3, 9, 10, 5},
        {0, 4, 10, 6, 1},
        {1, 5, 10, 11, 7},
        {1, 6, 11, 8, 2},
        {2, 7, 11, 9, 3},
        {3, 8, 11, 10, 4},
        {4, 9, 11, 6, 5},
        {6, 10, 9, 8, 7}
    };
    return G;
}

// 4-to-1 subdivision of every triangle (maps icosahedron V=12 -> V=42 with deg-5 and deg-6 vertices)
static PlanarTri subdivide_4to1(const PlanarTri& G) {
    PlanarTri H;
    std::map<std::pair<int, int>, int> mid;
    int next_v = G.V;
    for (int u = 0; u < G.V; ++u) {
        for (int v : G.rot[u]) {
            if (u < v) mid[{u, v}] = mid[{v, u}] = next_v++;
        }
    }
    H.V = next_v;
    H.rot.resize(H.V);
    // Original vertices keep their CCW order, replacing each neighbor v with mid(u,v)
    for (int u = 0; u < G.V; ++u) {
        for (int v : G.rot[u]) {
            H.rot[u].push_back(mid[{u, v}]);
        }
    }
    // Each edge midpoint m = mid(u,v) has 6 neighbors in CCW order
    for (int u = 0; u < G.V; ++u) {
        int du = (int)G.rot[u].size();
        for (int i = 0; i < du; ++i) {
            int v = G.rot[u][i];
            if (u > v) continue;
            int w_ccw = G.rot[u][(i + 1) % du];
            int w_cw = G.rot[u][(i - 1 + du) % du];
            int m_uv = mid[{u, v}];
            // Triangle (u, v, w_ccw) and (u, w_cw, v)
            H.rot[m_uv] = {
                u,
                mid[{u, w_cw}],
                mid[{v, w_cw}],
                v,
                mid[{v, w_ccw}],
                mid[{u, w_ccw}]
            };
        }
    }
    return H;
}

// Generate a diverse min-degree-5 simple planar triangulation of exact size target_V >= 42
static PlanarTri generate_min5_sphere(int target_V, uint64_t seed) {
    std::mt19937_64 rng(seed);
    PlanarTri G = make_icosahedron();
    while (G.V < std::min(target_V, 42)) {
        G = subdivide_4to1(G);
    }
    if (G.V > target_V) {
        // Fallback: start from icosahedron + one 4-to-1 -> V=42
        G = subdivide_4to1(make_icosahedron());
    }

    // Track vertices with deg >= 6 for O(1) random vertex-splitting
    std::vector<int> high_deg;
    for (int u = 0; u < G.V; ++u) {
        if ((int)G.rot[u].size() >= 6) high_deg.push_back(u);
    }

    auto has_edge = [&](int a, int b) {
        const auto& ra = G.rot[a];
        return std::find(ra.begin(), ra.end(), b) != ra.end();
    };

    while (G.V < target_V) {
        if (high_deg.empty()) {
            for (int u = 0; u < G.V; ++u) {
                if ((int)G.rot[u].size() >= 6) high_deg.push_back(u);
            }
            assert(!high_deg.empty());
        }
        int hi_idx = (int)(rng() % high_deg.size());
        int u = high_deg[hi_idx];
        int du = (int)G.rot[u].size();
        if (du < 6) {
            high_deg[hi_idx] = high_deg.back();
            high_deg.pop_back();
            continue;
        }
        // Split u at index i and j = (i + half) % du, where half in [3, du - 3]
        int i = (int)(rng() % du);
        int max_half = du - 3;
        int half = 3 + (int)(rng() % (max_half - 3 + 1));
        int j = (i + half) % du;
        int x_i = G.rot[u][i];
        int x_j = G.rot[u][j];

        // New vertex u_new gets slice [j .. i] inclusive plus u
        int u_new = G.V++;
        G.rot.emplace_back();

        std::vector<int> rot_u;
        // Around u: u_new, x_i, ..., x_j
        rot_u.push_back(u_new);
        for (int k = 0; k <= half; ++k) {
            rot_u.push_back(G.rot[u][(i + k) % du]);
        }
        // Around u_new: u, x_j, ..., x_i
        std::vector<int> rot_unew;
        rot_unew.push_back(u);
        for (int k = half; k <= du; ++k) {
            rot_unew.push_back(G.rot[u][(i + k) % du]);
        }

        // Update neighbors in (j .. i) strictly between x_j and x_i to point to u_new
        for (int k = half + 1; k < du; ++k) {
            int w = G.rot[u][(i + k) % du];
            for (int& nb : G.rot[w]) {
                if (nb == u) { nb = u_new; break; }
            }
        }
        // Insert u_new into rot[x_i] right after u
        {
            auto& rx = G.rot[x_i];
            auto it = std::find(rx.begin(), rx.end(), u);
            assert(it != rx.end());
            rx.insert(it + 1, u_new);
            if ((int)rx.size() == 6) high_deg.push_back(x_i);
        }
        // Insert u_new into rot[x_j] right before u
        {
            auto& rx = G.rot[x_j];
            auto it = std::find(rx.begin(), rx.end(), u);
            assert(it != rx.end());
            rx.insert(it, u_new);
            if ((int)rx.size() == 6) high_deg.push_back(x_j);
        }

        G.rot[u] = std::move(rot_u);
        G.rot[u_new] = std::move(rot_unew);
        if ((int)G.rot[u_new].size() >= 6) high_deg.push_back(u_new);
    }

    // Perform random safe diagonal flips (preserving min_deg >= 5 and simplicity) for diversity
    int n_flips = target_V * 2;
    for (int f = 0; f < n_flips; ++f) {
        int u = (int)(rng() % G.V);
        int du = (int)G.rot[u].size();
        if (du < 6) continue;
        int i = (int)(rng() % du);
        int v = G.rot[u][i];
        int dv = (int)G.rot[v].size();
        if (dv < 6) continue;
        int a = G.rot[u][(i + 1) % du];
        int b = G.rot[u][(i - 1 + du) % du];
        if (a == b || has_edge(a, b)) continue;
        // Flip edge (u,v) -> (a,b)
        G.rot[u].erase(G.rot[u].begin() + i);
        {
            auto& rv = G.rot[v];
            auto it = std::find(rv.begin(), rv.end(), u);
            rv.erase(it);
        }
        {
            auto& ra = G.rot[a];
            auto it = std::find(ra.begin(), ra.end(), u);
            ra.insert(it + 1, b);
        }
        {
            auto& rb = G.rot[b];
            auto it = std::find(rb.begin(), rb.end(), v);
            rb.insert(it + 1, a);
        }
    }

    return G;
}

// ============================================================================
// 2. Discharging Rules (Linear & Compiled 6-Way Decision-DAG)
// ============================================================================

struct SubRule {
    u8 sp_lo, sp_hi;
    u8 hat_lo, hat_hi;
    u8 nf;
    std::array<u8, 3> fan_lo{};
    std::array<u8, 3> fan_hi{};
};

struct RulePart {
    std::string name;
    int deg = 0;
    int val = 0;
    std::vector<SubRule> subs;
};

struct RuleSet {
    int scale = 60;
    std::vector<RulePart> parts;

    bool load(const std::string& path) {
        std::ifstream in(path);
        if (!in) return false;
        std::string line;
        parts.clear();
        while (std::getline(in, line)) {
            if (line.empty()) continue;
            std::istringstream iss(line);
            std::string tok;
            iss >> tok;
            if (tok == "SCALE") { iss >> scale; continue; }
            if (tok == "PARTS") { int cnt; iss >> cnt; continue; }
            RulePart p;
            p.name = tok;
            iss >> p.deg >> p.val;
            p.subs.resize(p.deg);
            for (int s = 0; s < p.deg; ++s) {
                int slo, shi, hlo, hhi, nf;
                iss >> slo >> shi >> hlo >> hhi >> nf;
                p.subs[s].sp_lo = (u8)slo;
                p.subs[s].sp_hi = (u8)shi;
                p.subs[s].hat_lo = (u8)hlo;
                p.subs[s].hat_hi = (u8)hhi;
                p.subs[s].nf = (u8)nf;
                for (int f = 0; f < nf; ++f) {
                    int flo, fhi;
                    iss >> flo >> fhi;
                    p.subs[s].fan_lo[f] = (u8)flo;
                    p.subs[s].fan_hi[f] = (u8)fhi;
                }
            }
            parts.push_back(std::move(p));
        }
        return !parts.empty();
    }
};

// Compiled 6-Way Decision-DAG for discharging rules per hub degree (5..15+)
struct TrieNode {
    int child[6] = {-1, -1, -1, -1, -1, -1}; // index by deg_to_code(d) in 0..5
    int leaf_val = 0;
    bool is_leaf = false;
    int kind = -1; // 0=spoke, 1=hat, 2=fan
    int s_idx = 0;
    int f_idx = 0;
};

struct CompiledRuleDAG {
    int max_deg = 16;
    std::vector<int> root_by_deg;
    std::vector<TrieNode> nodes;
    int raw_trie_nodes = 0;

    static bool in_range(u8 code, u8 lo, u8 hi) {
        // code: 1->5, 2->6, 3->7, 4->8, 5->9+
        int d = (code == 5) ? 9 : (code + 4);
        return d >= lo && d <= hi;
    }

    int build_rec(int step_idx, const std::vector<int>& active_parts, const RuleSet& rs,
                  const std::vector<std::tuple<int, int, int>>& schema,
                  std::map<std::pair<int, std::vector<int>>, int>& memo) {
        if (active_parts.empty()) return -1;
        auto mkey = std::make_pair(step_idx, active_parts);
        auto mit = memo.find(mkey);
        if (mit != memo.end()) return mit->second;

        if (step_idx == (int)schema.size()) {
            int sum = 0;
            for (int pid : active_parts) sum += rs.parts[pid].val;
            if (sum == 0) return memo[mkey] = -1;
            int id = (int)nodes.size();
            nodes.push_back(TrieNode{});
            nodes[id].is_leaf = true;
            nodes[id].leaf_val = sum;
            return memo[mkey] = id;
        }
        auto [kind, s_idx, f_idx] = schema[step_idx];
        TrieNode tn;
        tn.kind = kind;
        tn.s_idx = s_idx;
        tn.f_idx = f_idx;
        for (u8 c = 1; c <= 5; ++c) {
            std::vector<int> next_parts;
            for (int pid : active_parts) {
                const SubRule& sr = rs.parts[pid].subs[s_idx];
                bool ok = false;
                if (kind == 0) ok = in_range(c, sr.sp_lo, sr.sp_hi);
                else if (kind == 1) ok = in_range(c, sr.hat_lo, sr.hat_hi);
                else {
                    if (f_idx < sr.nf) ok = in_range(c, sr.fan_lo[f_idx], sr.fan_hi[f_idx]);
                    else ok = true; // unconstrained fan slot
                }
                if (ok) next_parts.push_back(pid);
            }
            tn.child[c] = build_rec(step_idx + 1, next_parts, rs, schema, memo);
        }
        bool all_same = true;
        for (u8 c = 2; c <= 5; ++c) {
            if (tn.child[c] != tn.child[1]) { all_same = false; break; }
        }
        if (all_same) {
            return memo[mkey] = tn.child[1];
        }
        int id = (int)nodes.size();
        nodes.push_back(tn);
        return memo[mkey] = id;
    }

    void compile(const RuleSet& rs) {
        nodes.clear();
        root_by_deg.assign(max_deg + 1, -1);
        for (int deg = 5; deg <= max_deg; ++deg) {
            std::vector<int> p_ids;
            for (int i = 0; i < (int)rs.parts.size(); ++i) {
                if (rs.parts[i].deg == deg) p_ids.push_back(i);
            }
            if (p_ids.empty()) continue;
            std::vector<std::tuple<int, int, int>> schema;
            for (int s = 0; s < deg; ++s) {
                schema.emplace_back(0, s, 0);
                schema.emplace_back(1, s, 0);
                int max_nf = 0;
                for (int pid : p_ids) max_nf = std::max(max_nf, (int)rs.parts[pid].subs[s].nf);
                for (int f = 0; f < max_nf; ++f) schema.emplace_back(2, s, f);
            }
            std::map<std::pair<int, std::vector<int>>, int> memo;
            root_by_deg[deg] = build_rec(0, p_ids, rs, schema, memo);
        }
        raw_trie_nodes = (int)nodes.size();
        // Deduplicate nodes bottom-up into a compact Decision-DAG
        std::map<std::tuple<bool, int, int, int, int, int, int, int, int, int, int>, int> dedup;
        std::vector<int> remap(nodes.size(), -1);
        std::vector<TrieNode> dag_nodes;
        std::function<int(int)> intern = [&](int u) -> int {
            if (u < 0) return -1;
            if (remap[u] != -1) return remap[u];
            TrieNode tn = nodes[u];
            if (!tn.is_leaf) {
                for (int c = 0; c < 6; ++c) tn.child[c] = intern(tn.child[c]);
            }
            auto key = std::make_tuple(tn.is_leaf, tn.leaf_val, tn.kind, tn.s_idx, tn.f_idx,
                                       tn.child[0], tn.child[1], tn.child[2],
                                       tn.child[3], tn.child[4], tn.child[5]);
            auto it = dedup.find(key);
            if (it != dedup.end()) return remap[u] = it->second;
            int nid = (int)dag_nodes.size();
            dag_nodes.push_back(tn);
            dedup[key] = nid;
            return remap[u] = nid;
        };
        for (int d = 5; d <= max_deg; ++d) {
            if (root_by_deg[d] >= 0) root_by_deg[d] = intern(root_by_deg[d]);
        }
        nodes = std::move(dag_nodes);
    }
};

// ============================================================================
// 3. Configuration Pool & RotOccTrie
// ============================================================================

struct Config {
    int id = 0;
    std::string name;
    char kind = 'D'; // 'D', 'C', 'M' (C_merge)
    int ring = 0;
    int m = 0;
    std::vector<std::pair<int, int>> eqR; // (ring_idx, int_idx)
    std::vector<std::pair<int, int>> eqI; // (int_idx_a, int_idx_b)
    std::vector<int> deg;
    std::vector<std::vector<std::pair<int, int>>> rot; // (0=I,1=R, idx)
};

struct ConfigPool {
    std::vector<Config> cfgs;
    // 1st-shell RotOccTrie: map (deg0, packed_nbr_degs) -> list of (cfg_idx, rot_offset)
    std::unordered_map<u64, std::vector<std::pair<int, int>>> shell_index;
    std::vector<std::vector<int>> by_deg0;

    bool load(const std::string& path) {
        std::ifstream in(path);
        if (!in) return false;
        int n = 0;
        in >> n;
        cfgs.resize(n);
        by_deg0.assign(20, {});
        shell_index.clear();
        for (int i = 0; i < n; ++i) {
            Config& c = cfgs[i];
            std::string kind_str;
            int neqR, neqI;
            in >> c.id >> c.name >> kind_str >> c.ring >> c.m >> neqR >> neqI;
            c.kind = (kind_str == "D") ? 'D' : (kind_str == "C_merge" ? 'M' : 'C');
            c.eqR.resize(neqR);
            for (int k = 0; k < neqR; ++k) in >> c.eqR[k].first >> c.eqR[k].second;
            c.eqI.resize(neqI);
            for (int k = 0; k < neqI; ++k) in >> c.eqI[k].first >> c.eqI[k].second;
            c.deg.resize(c.m);
            for (int a = 0; a < c.m; ++a) in >> c.deg[a];
            c.rot.resize(c.m);
            for (int a = 0; a < c.m; ++a) {
                int len;
                in >> len;
                c.rot[a].resize(len);
                for (int k = 0; k < len; ++k) in >> c.rot[a][k].first >> c.rot[a][k].second;
            }
            int d0 = c.deg[0];
            if (d0 < 20) by_deg0[d0].push_back(i);
            // Index all interior-0 neighbor degree patterns (if all neighbors of 0 are interior!)
            // Wait: some neighbors of 0 can be ring vertices (unknown degree), so we only index
            // (d0, mask_of_interior_nbr_degs) or bucket by d0 + first interior neighbor.
            // Even better: bucket by (d0, first_int_deg, second_int_deg) or (d0)!
            // Let's build an exact 6-way key using 3 bits per neighbor of 0: 0 if Ring (wildcard), else deg_to_code(deg[nb])!
            // Actually, since Ring neighbors can have any degree, a 1st-shell Trie over neighbors of 0
            // branches on degree when neighbor is Interior, and wildcard when Ring.
            // We'll build a dedicated 6-way RotOccTrie below!
        }
        build_rotocc_trie();
        return true;
    }

    struct RTNode {
        int child[6] = {-1, -1, -1, -1, -1, -1}; // 1..5 for deg_code, 0 for wildcard/ring
        std::vector<std::pair<int, int>> cfgs;   // (cfg_idx, rot_offset)
    };
    std::vector<int> rt_root_by_deg0;
    std::vector<RTNode> rt_nodes;

    void build_rotocc_trie() {
        rt_nodes.clear();
        rt_root_by_deg0.assign(20, -1);
        for (int d0 = 5; d0 < 16; ++d0) {
            if (by_deg0[d0].empty()) continue;
            int root = (int)rt_nodes.size();
            rt_nodes.push_back(RTNode{});
            rt_root_by_deg0[d0] = root;
            for (int cid : by_deg0[d0]) {
                const Config& c = cfgs[cid];
                // Insert under rotation 0 (graph rotation offset will be tried at query time,
                // or insert all d0 cyclic rotations of c.rot[0] into the trie!)
                // Inserting only rotation 0 and iterating graph offset i=0..d0-1 is clean & compact.
                int cur = root;
                for (int k = 0; k < d0; ++k) {
                    auto [kd, val] = c.rot[0][k];
                    int b = (kd == 0) ? (int)deg_to_code(c.deg[val]) : 0;
                    if (rt_nodes[cur].child[b] < 0) {
                        int nxt = (int)rt_nodes.size();
                        rt_nodes.push_back(RTNode{});
                        rt_nodes[cur].child[b] = nxt;
                    }
                    cur = rt_nodes[cur].child[b];
                }
                rt_nodes[cur].cfgs.emplace_back(cid, 0);
            }
        }
    }
};

// ============================================================================
// 4. Dynamic Planar Graph + Constructive 4-Coloring Engine
// ============================================================================

enum class BenchMode {
    CLASSIC_SEQ_SCAN,
    CLASSIC_SEQ_INC,
    SE_COMPILED_SCAN,
    SE_COMPILED_INC,
    SW_BATCH_MIS
};

struct ColorStats {
    i64 ops_a_discharge = 0;
    i64 ops_b_rotocc = 0;
    i64 ops_c_reduce = 0;
    i64 ops_d_kempe = 0;
    i64 n_rounds = 0;
    i64 n_batches = 0;
    i64 reductions_D = 0;
    i64 reductions_C = 0;
    i64 reductions_M = 0;
    i64 deg34_steps = 0;
    i64 kempe_chains_flipped = 0;
    i64 kempe_bfs_verts = 0;
    double wall_ms = 0.0;
    bool valid_4coloring = false;

    i64 total_ops() const {
        return ops_a_discharge + ops_b_rotocc + ops_c_reduce + ops_d_kempe;
    }
};

struct UndoStep {
    enum Type { DEG3, DEG4, CONFIG_DEL } type;
    int u = -1;
    std::vector<int> ring;
    std::vector<int> interior;
    // Snapshot of interior adjacency to ring + interior for exact restoration
    std::vector<std::vector<int>> int_nbrs;
    std::vector<std::pair<int, int>> added_chords;
};

class SaddleColorEngine {
public:
    const RuleSet& rs;
    const CompiledRuleDAG& dag;
    const ConfigPool& pool;
    ColorStats st;

    int V_orig = 0;
    int V_alive = 0;
    std::vector<std::vector<int>> adj; // unordered neighbor list (or CCW when static; dynamic uses adj + edge lookup)
    std::vector<bool> alive;
    std::vector<int> charge;
    std::vector<int> col;

    SaddleColorEngine(const RuleSet& r, const CompiledRuleDAG& d, const ConfigPool& p)
        : rs(r), dag(d), pool(p) {}

    // Evaluate discharging flow sent along dart (u -> adj[u][off]) using Linear rule list
    int eval_dart_linear(int u, int off) {
        const auto& ru = adj[u];
        int du = (int)ru.size();
        if (du < 5) return 0;
        int flow = 0;
        for (const auto& p : rs.parts) {
            st.ops_a_discharge++; // rule check
            if (p.deg != du) continue;
            bool ok = true;
            for (int s = 0; s < du; ++s) {
                int sp = ru[(off + s) % du];
                int sp_next = ru[(off + s + 1) % du];
                int dsp = (int)adj[sp].size();
                st.ops_a_discharge++;
                const SubRule& sr = p.subs[s];
                int dsp_c = std::min(dsp, 9);
                if (dsp_c < sr.sp_lo || dsp_c > sr.sp_hi) { ok = false; break; }
                const auto& rsp = adj[sp];
                int idx = -1;
                for (int k = 0; k < dsp; ++k) {
                    st.ops_a_discharge++;
                    if (rsp[k] == sp_next) { idx = k; break; }
                }
                if (idx >= 0) {
                    int hat = rsp[(idx + 1) % dsp];
                    int dhat = std::min((int)adj[hat].size(), 9);
                    st.ops_a_discharge++;
                    if (dhat < sr.hat_lo || dhat > sr.hat_hi) { ok = false; break; }
                    for (int f = 0; f < sr.nf; ++f) {
                        int fv = rsp[(idx + 2 + f) % dsp];
                        int dfv = std::min((int)adj[fv].size(), 9);
                        st.ops_a_discharge++;
                        if (dfv < sr.fan_lo[f] || dfv > sr.fan_hi[f]) { ok = false; break; }
                    }
                    if (!ok) break;
                }
            }
            if (ok) flow += p.val;
        }
        return flow;
    }

    // Evaluate discharging flow sent along dart (u -> adj[u][off]) using Compiled 6-Way Decision-DAG
    int eval_dart_dag(int u, int off) {
        const auto& ru = adj[u];
        int du = (int)ru.size();
        if (du < 5 || du > dag.max_deg) return 0;
        int root = dag.root_by_deg[du];
        if (root < 0) return 0;

        int cur = root;
        while (cur >= 0) {
            const TrieNode& tn = dag.nodes[cur];
            st.ops_a_discharge++;
            if (tn.is_leaf) return tn.leaf_val;
            int s = (off + tn.s_idx) % du;
            int sp = ru[s];
            u8 code = 1;
            if (tn.kind == 0) {
                code = deg_to_code((int)adj[sp].size());
                st.ops_a_discharge++;
            } else {
                int sp_next = ru[(s + 1) % du];
                const auto& rsp = adj[sp];
                int dsp = (int)rsp.size();
                int idx = -1;
                for (int k = 0; k < dsp; ++k) {
                    st.ops_a_discharge++;
                    if (rsp[k] == sp_next) { idx = k; break; }
                }
                if (idx >= 0) {
                    if (tn.kind == 1) {
                        int hat = rsp[(idx + 1) % dsp];
                        code = deg_to_code((int)adj[hat].size());
                    } else {
                        int fv = rsp[(idx + 2 + tn.f_idx) % dsp];
                        code = deg_to_code((int)adj[fv].size());
                    }
                    st.ops_a_discharge++;
                }
            }
            cur = tn.child[code];
        }
        return 0;
    }

    void recompute_all_charges(bool use_dag) {
        for (int u = 0; u < V_orig; ++u) {
            if (alive[u]) {
                charge[u] = (6 - (int)adj[u].size()) * rs.scale;
                st.ops_a_discharge++;
            } else {
                charge[u] = 0;
            }
        }
        for (int u = 0; u < V_orig; ++u) {
            if (!alive[u]) continue;
            int du = (int)adj[u].size();
            if (du < 5 || du > dag.max_deg) continue;
            for (int off = 0; off < du; ++off) {
                int flow = use_dag ? eval_dart_dag(u, off) : eval_dart_linear(u, off);
                if (flow != 0) {
                    int v = adj[u][off];
                    charge[u] -= flow;
                    charge[v] += flow;
                }
            }
        }
    }

    // Recompute exact charge[w] for every w in B_3(dirty_list)
    void recompute_local_charges(const std::vector<int>& seeds, bool use_dag, std::vector<bool>& seen) {
        if (seeds.empty()) return;
        std::vector<std::pair<int, int>> q;
        for (int s : seeds) {
            if (alive[s] && !seen[s]) { seen[s] = true; q.push_back({s, 0}); }
        }
        for (size_t qi = 0; qi < q.size(); ++qi) {
            auto [u, d] = q[qi];
            if (d >= 3) continue;
            for (int nb : adj[u]) {
                if (alive[nb] && !seen[nb]) { seen[nb] = true; q.push_back({nb, d + 1}); }
            }
        }
        for (auto [w, _] : q) {
            int dw = (int)adj[w].size();
            int ch = (6 - dw) * rs.scale;
            for (int off = 0; off < dw; ++off) {
                int out_f = use_dag ? eval_dart_dag(w, off) : eval_dart_linear(w, off);
                ch -= out_f;
                int nb = adj[w][off];
                const auto& rnb = adj[nb];
                int dnb = (int)rnb.size();
                int rev_off = -1;
                for (int k = 0; k < dnb; ++k) {
                    if (rnb[k] == w) { rev_off = k; break; }
                }
                if (rev_off >= 0) {
                    int in_f = use_dag ? eval_dart_dag(nb, rev_off) : eval_dart_linear(nb, rev_off);
                    ch += in_f;
                }
            }
            charge[w] = ch;
            seen[w] = false;
        }
    }

    bool has_edge(int u, int v) const {
        const auto& au = adj[u];
        return std::find(au.begin(), au.end(), v) != au.end();
    }

    // Remove vertex u while preserving CCW order in neighbors' adj lists
    void remove_vertex_ccw(int u) {
        alive[u] = false;
        V_alive--;
        for (int v : adj[u]) {
            auto& av = adj[v];
            auto it = std::find(av.begin(), av.end(), u);
            if (it != av.end()) av.erase(it);
            st.ops_c_reduce++;
        }
        adj[u].clear();
    }

    // Match a configuration c at vertex u (interior 0 -> u) with rotation offset off
    bool match_config_at(const Config& c, int u, int off,
                         std::vector<int>& map_I, std::vector<int>& map_R) {
        int d0 = (int)adj[u].size();
        if (d0 != c.deg[0]) return false;
        map_I.assign(c.m, -1);
        map_R.assign(c.ring, -1);
        map_I[0] = u;

        // First assign neighbors of 0 from adj[u]
        for (int k = 0; k < d0; ++k) {
            int nb = adj[u][(off + k) % d0];
            auto [kd, idx] = c.rot[0][k];
            st.ops_b_rotocc++;
            if (kd == 0) {
                if ((int)adj[nb].size() != c.deg[idx]) return false;
                if (map_I[idx] != -1 && map_I[idx] != nb) return false;
                map_I[idx] = nb;
            } else {
                if (map_R[idx] != -1 && map_R[idx] != nb) return false;
                map_R[idx] = nb;
            }
        }

        // BFS/propagate remaining interior vertices
        std::vector<bool> expanded(c.m, false);
        expanded[0] = true;
        bool progress = true;
        while (progress) {
            progress = false;
            for (int a = 1; a < c.m; ++a) {
                if (expanded[a] || map_I[a] == -1) continue;
                int va = map_I[a];
                int dva = (int)adj[va].size();
                if (dva != c.deg[a]) return false;
                // Find an already-mapped neighbor in c.rot[a] to align rotation
                int anchor_k = -1, anchor_pos = -1;
                for (int k = 0; k < dva; ++k) {
                    auto [kd, idx] = c.rot[a][k];
                    int target = (kd == 0) ? map_I[idx] : map_R[idx];
                    if (target != -1) {
                        for (int p = 0; p < dva; ++p) {
                            st.ops_b_rotocc++;
                            if (adj[va][p] == target) {
                                anchor_k = k;
                                anchor_pos = p;
                                break;
                            }
                        }
                        if (anchor_k >= 0) break;
                    }
                }
                if (anchor_k < 0) continue;
                // Try matching CCW order from (anchor_k, anchor_pos)
                bool ok = true;
                for (int step = 0; step < dva; ++step) {
                    auto [kd, idx] = c.rot[a][(anchor_k + step) % dva];
                    int nb = adj[va][(anchor_pos + step) % dva];
                    st.ops_b_rotocc++;
                    if (kd == 0) {
                        if ((int)adj[nb].size() != c.deg[idx]) { ok = false; break; }
                        if (map_I[idx] != -1 && map_I[idx] != nb) { ok = false; break; }
                    } else {
                        if (map_R[idx] != -1 && map_R[idx] != nb) { ok = false; break; }
                    }
                }
                if (!ok) return false;
                for (int step = 0; step < dva; ++step) {
                    auto [kd, idx] = c.rot[a][(anchor_k + step) % dva];
                    int nb = adj[va][(anchor_pos + step) % dva];
                    if (kd == 0) map_I[idx] = nb;
                    else map_R[idx] = nb;
                }
                expanded[a] = true;
                progress = true;
            }
        }
        for (int a = 0; a < c.m; ++a) if (map_I[a] < 0) return false;
        for (int r = 0; r < c.ring; ++r) if (map_R[r] < 0) return false;
        // Verify all mapped vertices are distinct
        std::vector<int> used;
        used.reserve(c.m + c.ring);
        for (int x : map_I) used.push_back(x);
        for (int x : map_R) used.push_back(x);
        std::sort(used.begin(), used.end());
        for (size_t i = 1; i < used.size(); ++i) {
            if (used[i] == used[i - 1]) return false;
        }
        return true;
    }

    // Kempe chain BFS on currently alive/colored vertices to change col[start] from c_from to c_to
    bool kempe_flip(int start, int c_from, int c_to, int avoid_u,
                    std::vector<int>& comp, std::vector<int>& vis, int& vis_tag) {
        vis_tag++;
        comp.clear();
        std::queue<int> q;
        q.push(start);
        vis[start] = vis_tag;
        bool hits_avoid = false;
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            comp.push_back(u);
            st.ops_d_kempe++;
            st.kempe_bfs_verts++;
            for (int v : adj[u]) {
                st.ops_d_kempe++;
                if (v == avoid_u) { hits_avoid = true; continue; }
                if (col[v] == c_from || col[v] == c_to) {
                    if (vis[v] != vis_tag) {
                        vis[v] = vis_tag;
                        q.push(v);
                    }
                }
            }
        }
        if (hits_avoid) return false;
        for (int u : comp) {
            col[u] = (col[u] == c_from) ? c_to : c_from;
            st.ops_d_kempe++;
        }
        st.kempe_chains_flipped++;
        return true;
    }

    // Backtracking exact 4-coloring of a small subgraph (interior vertices with fixed ring colors)
    bool color_subgraph_exact(const std::vector<int>& verts, int idx) {
        if (idx == (int)verts.size()) return true;
        int u = verts[idx];
        bool used[4] = {false, false, false, false};
        for (int v : adj[u]) {
            st.ops_d_kempe++;
            if (col[v] >= 0 && col[v] < 4) used[col[v]] = true;
        }
        for (int c = 0; c < 4; ++c) {
            if (!used[c]) {
                col[u] = c;
                st.ops_d_kempe++;
                if (color_subgraph_exact(verts, idx + 1)) return true;
            }
        }
        col[u] = -1;
        return false;
    }

    // Find any matching config at vertex u using Linear scan of pool
    int match_vertex_linear(int u, std::vector<int>& map_I, std::vector<int>& map_R) {
        int du = (int)adj[u].size();
        for (int cid = 0; cid < (int)pool.cfgs.size(); ++cid) {
            st.ops_b_rotocc++;
            if (pool.cfgs[cid].deg[0] != du) continue;
            for (int off = 0; off < du; ++off) {
                if (match_config_at(pool.cfgs[cid], u, off, map_I, map_R)) return cid;
            }
        }
        return -1;
    }

    // Find any matching config at vertex u using 1st-shell RotOccTrie
    int match_vertex_trie(int u, std::vector<int>& map_I, std::vector<int>& map_R) {
        int du = (int)adj[u].size();
        if (du < 5 || du >= (int)pool.rt_root_by_deg0.size()) return -1;
        int root = pool.rt_root_by_deg0[du];
        if (root < 0) return -1;
        std::array<u8, 20> nbr_c{};
        for (int k = 0; k < du; ++k) {
            nbr_c[k] = deg_to_code((int)adj[adj[u][k]].size());
            st.ops_b_rotocc++;
        }
        std::vector<std::pair<int, int>> cands;
        for (int off = 0; off < du; ++off) {
            // DFS in RotOccTrie following exact nbr_c[(off+k)%du] AND wildcard 0
            struct Frame { int node; int depth; };
            std::vector<Frame> stk = {{root, 0}};
            while (!stk.empty()) {
                auto [nd, dep] = stk.back();
                stk.pop_back();
                st.ops_b_rotocc++;
                if (dep == du) {
                    for (auto [cid, _] : pool.rt_nodes[nd].cfgs) {
                        if (match_config_at(pool.cfgs[cid], u, off, map_I, map_R)) return cid;
                    }
                    continue;
                }
                u8 c = nbr_c[(off + dep) % du];
                if (pool.rt_nodes[nd].child[0] >= 0) stk.push_back({pool.rt_nodes[nd].child[0], dep + 1});
                if (pool.rt_nodes[nd].child[c] >= 0) stk.push_back({pool.rt_nodes[nd].child[c], dep + 1});
            }
        }
        return -1;
    }

    std::vector<UndoStep> undo_stack;
    std::vector<std::vector<int>> saved_adj; // saved full adj before reductions for clean restore

    // Reduce any deg <= 4 vertices in CCW order, pushing to undo_stack
    void reduce_deg34(std::vector<int>* dirty_verts = nullptr) {
        std::queue<int> q;
        std::vector<bool> inq(V_orig, false);
        for (int u = 0; u < V_orig; ++u) {
            if (alive[u] && (int)adj[u].size() <= 4) { q.push(u); inq[u] = true; }
        }
        while (!q.empty() && V_alive > 12) {
            int u = q.front();
            q.pop();
            inq[u] = false;
            if (!alive[u]) continue;
            int du = (int)adj[u].size();
            if (du > 4) continue;
            st.deg34_steps++;
            UndoStep step;
            step.u = u;
            step.ring = adj[u];
            if (du <= 3) {
                step.type = UndoStep::DEG3;
                for (int v : step.ring) {
                    auto& av = adj[v];
                    auto it = std::find(av.begin(), av.end(), u);
                    if (it != av.end()) av.erase(it);
                    st.ops_c_reduce++;
                    if (dirty_verts) dirty_verts->push_back(v);
                    if ((int)av.size() <= 4 && !inq[v]) { q.push(v); inq[v] = true; }
                }
            } else { // du == 4: {a, b, c, d} CCW
                step.type = UndoStep::DEG4;
                int a = step.ring[0], b = step.ring[1], c = step.ring[2], d = step.ring[3];
                int p1 = a, p2 = c, q1 = b, q2 = d;
                if (has_edge(a, c)) { p1 = b; p2 = d; q1 = a; q2 = c; }
                // Remove u from q1, q2
                for (int qv : {q1, q2}) {
                    auto& aq = adj[qv];
                    auto it = std::find(aq.begin(), aq.end(), u);
                    if (it != aq.end()) aq.erase(it);
                    st.ops_c_reduce++;
                    if (dirty_verts) dirty_verts->push_back(qv);
                    if ((int)aq.size() <= 4 && !inq[qv]) { q.push(qv); inq[qv] = true; }
                }
                // Replace u with p2 in p1, and u with p1 in p2 (if not already adjacent)
                if (!has_edge(p1, p2)) {
                    auto& ap1 = adj[p1];
                    auto it1 = std::find(ap1.begin(), ap1.end(), u);
                    if (it1 != ap1.end()) *it1 = p2;
                    auto& ap2 = adj[p2];
                    auto it2 = std::find(ap2.begin(), ap2.end(), u);
                    if (it2 != ap2.end()) *it2 = p1;
                    step.added_chords.emplace_back(p1, p2);
                    st.ops_c_reduce += 2;
                } else {
                    for (int pv : {p1, p2}) {
                        auto& ap = adj[pv];
                        auto it = std::find(ap.begin(), ap.end(), u);
                        if (it != ap.end()) ap.erase(it);
                        st.ops_c_reduce++;
                    }
                }
                if (dirty_verts) { dirty_verts->push_back(p1); dirty_verts->push_back(p2); }
                if ((int)adj[p1].size() <= 4 && !inq[p1]) { q.push(p1); inq[p1] = true; }
                if ((int)adj[p2].size() <= 4 && !inq[p2]) { q.push(p2); inq[p2] = true; }
            }
            alive[u] = false;
            V_alive--;
            adj[u].clear();
            undo_stack.push_back(std::move(step));
        }
    }

    // Reduce matched config (map_I, map_R), preserving CCW triangulation via -1 hole sentinel + ear clipping
    void reduce_config(const Config& cfg, const std::vector<int>& map_I, const std::vector<int>& map_R,
                       std::vector<int>* dirty_verts = nullptr) {
        if (cfg.kind == 'D') st.reductions_D++;
        else if (cfg.kind == 'C') st.reductions_C++;
        else st.reductions_M++;

        UndoStep step;
        step.type = UndoStep::CONFIG_DEL;
        step.interior = map_I;
        step.ring = map_R;
        step.int_nbrs.resize(map_I.size());
        for (size_t i = 0; i < map_I.size(); ++i) step.int_nbrs[i] = adj[map_I[i]];

        std::vector<bool> in_I(V_orig, false);
        for (int u : map_I) in_I[u] = true;

        // Replace contiguous block of map_I neighbors in each r in map_R with -1 sentinel
        for (int r : map_R) {
            auto& ar = adj[r];
            std::vector<int> nar;
            nar.reserve(ar.size());
            bool inserted_sent = false;
            // Rotate so we don't split the in_I block across wrap-around
            int start = 0;
            for (int i = 0; i < (int)ar.size(); ++i) {
                if (!in_I[ar[i]]) { start = i; break; }
            }
            for (int k = 0; k < (int)ar.size(); ++k) {
                int nb = ar[(start + k) % ar.size()];
                if (in_I[nb]) {
                    if (!inserted_sent) { nar.push_back(-1); inserted_sent = true; }
                } else {
                    nar.push_back(nb);
                }
                st.ops_c_reduce++;
            }
            ar = std::move(nar);
            if (dirty_verts) dirty_verts->push_back(r);
        }

        for (int u : map_I) {
            alive[u] = false;
            V_alive--;
            adj[u].clear();
        }

        // Ear-clip hole = map_R down to size 3
        std::vector<int> hole = map_R;
        // Ensure hole is oriented so around a = hole[i-1], -1 is immediately before c = hole[i]
        // (or immediately after c; check once on hole[0], hole[1])
        auto check_orient = [&]() {
            if (hole.size() < 3) return;
            int a = hole[0], c = hole[1];
            const auto& aa = adj[a];
            for (int i = 0; i < (int)aa.size(); ++i) {
                if (aa[i] == -1 && aa[(i + 1) % aa.size()] == c) return; // CCW around hole
            }
            std::reverse(hole.begin(), hole.end());
        };
        check_orient();

        int guard = 0;
        while ((int)hole.size() > 3 && guard < (int)hole.size() * 4) {
            bool clipped = false;
            int sz = (int)hole.size();
            for (int i = 0; i < sz; ++i) {
                int a = hole[(i - 1 + sz) % sz];
                int c = hole[i];
                int b = hole[(i + 1) % sz];
                if (a == b || has_edge(a, b)) continue;
                // Insert b right after -1 in adj[a] (i.e. before c), and a right before -1 in adj[b] (after c)
                {
                    auto& aa = adj[a];
                    auto it = std::find(aa.begin(), aa.end(), -1);
                    if (it != aa.end()) aa.insert(it + 1, b);
                    else aa.push_back(b);
                }
                {
                    auto& ab = adj[b];
                    auto it = std::find(ab.begin(), ab.end(), -1);
                    if (it != ab.end()) ab.insert(it, a);
                    else ab.push_back(a);
                }
                // Remove -1 sentinel from c
                {
                    auto& ac = adj[c];
                    auto it = std::find(ac.begin(), ac.end(), -1);
                    if (it != ac.end()) ac.erase(it);
                }
                st.ops_c_reduce += 4;
                step.added_chords.emplace_back(a, b);
                hole.erase(hole.begin() + i);
                clipped = true;
                break;
            }
            if (!clipped) {
                // Fallback: remove sentinels if any degenerate case
                break;
            }
            guard++;
        }
        // Clean up any remaining -1 sentinels on the final 3-cycle (or fallback)
        for (int r : hole) {
            auto& ar = adj[r];
            ar.erase(std::remove(ar.begin(), ar.end(), -1), ar.end());
        }

        undo_stack.push_back(std::move(step));
    }

    ColorStats solve(const PlanarTri& G, BenchMode mode) {
        auto t0 = std::chrono::steady_clock::now();
        st = ColorStats{};
        V_orig = G.V;
        V_alive = G.V;
        adj = G.rot;
        alive.assign(V_orig, true);
        charge.assign(V_orig, 0);
        col.assign(V_orig, -1);
        undo_stack.clear();

        bool use_dag = (mode == BenchMode::SE_COMPILED_SCAN ||
                        mode == BenchMode::SE_COMPILED_INC ||
                        mode == BenchMode::SW_BATCH_MIS);
        bool full_scan = (mode == BenchMode::CLASSIC_SEQ_SCAN ||
                          mode == BenchMode::SE_COMPILED_SCAN);
        bool batch_mis = (mode == BenchMode::SW_BATCH_MIS);

        auto match_u = [&](int u, std::vector<int>& mI, std::vector<int>& mR) -> int {
            return use_dag ? match_vertex_trie(u, mI, mR) : match_vertex_linear(u, mI, mR);
        };

        std::vector<int> mI, mR;
        std::vector<bool> seen(V_orig, false);
        std::vector<int> dirty_list;
        int pos_cursor = 0;

        if (!full_scan) {
            recompute_all_charges(use_dag);
        }

        while (V_alive > 12) {
            st.n_rounds++;
            if (!full_scan) {
                reduce_deg34(&dirty_list);
                recompute_local_charges(dirty_list, use_dag, seen);
                dirty_list.clear();
            } else {
                reduce_deg34(nullptr);
            }
            if (V_alive <= 12) break;

            if (full_scan) {
                recompute_all_charges(use_dag);
                int chosen_cid = -1;
                std::vector<int> chosen_I, chosen_R;
                for (int u = 0; u < V_orig; ++u) {
                    if (!alive[u] || charge[u] <= 0) continue;
                    int cid = match_u(u, mI, mR);
                    if (cid >= 0) {
                        chosen_cid = cid;
                        chosen_I = mI;
                        chosen_R = mR;
                        break;
                    }
                }
                if (chosen_cid < 0) {
                    for (int u = 0; u < V_orig; ++u) {
                        if (!alive[u]) continue;
                        int cid = match_u(u, mI, mR);
                        if (cid >= 0) {
                            chosen_cid = cid;
                            chosen_I = mI;
                            chosen_R = mR;
                            break;
                        }
                    }
                }
                if (chosen_cid < 0) break;
                reduce_config(pool.cfgs[chosen_cid], chosen_I, chosen_R, nullptr);
            } else if (!batch_mis) {
                int chosen_cid = -1;
                std::vector<int> chosen_I, chosen_R;
                for (int step = 0; step < V_orig; ++step) {
                    int u = (pos_cursor + step) % V_orig;
                    if (!alive[u] || charge[u] <= 0) continue;
                    int cid = match_u(u, mI, mR);
                    if (cid >= 0) {
                        chosen_cid = cid;
                        chosen_I = mI;
                        chosen_R = mR;
                        pos_cursor = (u + 1) % V_orig;
                        break;
                    }
                }
                if (chosen_cid < 0) {
                    for (int u = 0; u < V_orig; ++u) {
                        if (!alive[u]) continue;
                        int cid = match_u(u, mI, mR);
                        if (cid >= 0) {
                            chosen_cid = cid;
                            chosen_I = mI;
                            chosen_R = mR;
                            break;
                        }
                    }
                }
                if (chosen_cid < 0) break;
                reduce_config(pool.cfgs[chosen_cid], chosen_I, chosen_R, &dirty_list);
            } else {
                // SW_BATCH_MIS: Incremental + Maximal Independent Set batch reduction!
                std::vector<bool> locked(V_orig, false);
                struct Match { int cid; std::vector<int> I, R; };
                std::vector<Match> batch;
                for (int u = 0; u < V_orig; ++u) {
                    if (!alive[u] || charge[u] <= 0 || locked[u]) continue;
                    int cid = match_u(u, mI, mR);
                    if (cid >= 0) {
                        bool conflict = false;
                        for (int x : mI) if (locked[x]) { conflict = true; break; }
                        if (!conflict) {
                            for (int x : mR) if (locked[x]) { conflict = true; break; }
                        }
                        if (!conflict) {
                            for (int x : mI) locked[x] = true;
                            for (int x : mR) locked[x] = true;
                            batch.push_back({cid, mI, mR});
                        }
                    }
                }
                if (batch.empty()) {
                    for (int u = 0; u < V_orig; ++u) {
                        if (!alive[u] || locked[u]) continue;
                        int cid = match_u(u, mI, mR);
                        if (cid >= 0) {
                            batch.push_back({cid, mI, mR});
                            break;
                        }
                    }
                }
                if (batch.empty()) break;
                st.n_batches += (i64)batch.size();
                for (const auto& mt : batch) {
                    reduce_config(pool.cfgs[mt.cid], mt.I, mt.R, &dirty_list);
                }
            }
        }

        // Base case: exact 4-coloring of remaining <= 12 vertices
        std::vector<int> base_verts;
        for (int u = 0; u < V_orig; ++u) if (alive[u]) base_verts.push_back(u);
        bool base_ok = color_subgraph_exact(base_verts, 0);

        // Unwind stack & 4-color
        std::vector<int> vis(V_orig, 0);
        std::vector<int> comp;
        int vis_tag = 0;
        std::mt19937 rng(12345);

        bool ok = base_ok;
        for (int idx = (int)undo_stack.size() - 1; idx >= 0 && ok; --idx) {
            const UndoStep& step = undo_stack[idx];
            if (step.type == UndoStep::DEG3) {
                int u = step.u;
                alive[u] = true;
                adj[u] = step.ring;
                for (int v : step.ring) adj[v].push_back(u);
                bool used[4] = {false, false, false, false};
                for (int v : step.ring) if (col[v] >= 0) used[col[v]] = true;
                int c = 0;
                while (c < 4 && used[c]) c++;
                if (c < 4) col[u] = c;
                else ok = false;
                st.ops_c_reduce += 4;
            } else if (step.type == UndoStep::DEG4) {
                for (auto [ca, cb] : step.added_chords) {
                    auto& aa = adj[ca];
                    aa.erase(std::remove(aa.begin(), aa.end(), cb), aa.end());
                    auto& ab = adj[cb];
                    ab.erase(std::remove(ab.begin(), ab.end(), ca), ab.end());
                    st.ops_c_reduce += 2;
                }
                int u = step.u;
                alive[u] = true;
                adj[u] = step.ring;
                for (int v : step.ring) adj[v].push_back(u);
                bool used[4] = {false, false, false, false};
                for (int v : step.ring) if (col[v] >= 0) used[col[v]] = true;
                int c = 0;
                while (c < 4 && used[c]) c++;
                if (c < 4) {
                    col[u] = c;
                } else {
                    // Kempe flip between opposite neighbors step.ring[0] and step.ring[2]
                    int a = step.ring[0], b = step.ring[1], c_v = step.ring[2], d = step.ring[3];
                    if (kempe_flip(a, col[a], col[c_v], c_v, comp, vis, vis_tag)) {
                        col[u] = col[c_v];
                        // Wait: a changed from old_col[a] to col[c_v], so old_col[a] is now free!
                        // Wait: col[a] IS now col[c_v], so we assign u the color a USED to have!
                        // Actually let's recompute used[4]!
                        bool u2[4] = {false, false, false, false};
                        for (int v : step.ring) u2[col[v]] = true;
                        int nc = 0; while (nc < 4 && u2[nc]) nc++;
                        if (nc < 4) col[u] = nc; else ok = false;
                    } else if (kempe_flip(b, col[b], col[d], d, comp, vis, vis_tag)) {
                        bool u2[4] = {false, false, false, false};
                        for (int v : step.ring) u2[col[v]] = true;
                        int nc = 0; while (nc < 4 && u2[nc]) nc++;
                        if (nc < 4) col[u] = nc; else ok = false;
                    } else {
                        ok = false;
                    }
                }
                st.ops_c_reduce += 5;
            } else {
                // CONFIG_DEL: restore map_I and its edges, remove temporary ear-clip chords if needed
                // Actually, any chord added on map_R only constrains col[map_R] MORE, so existing col[map_R]
                // is already valid on G \ map_I! We only need to restore map_I's edges to map_R and each other.
                // Remove temporary ear-clipping chords from G \ map_I before restoring map_I
                for (auto [ca, cb] : step.added_chords) {
                    auto& aa = adj[ca];
                    aa.erase(std::remove(aa.begin(), aa.end(), cb), aa.end());
                    auto& ab = adj[cb];
                    ab.erase(std::remove(ab.begin(), ab.end(), ca), ab.end());
                    st.ops_c_reduce += 2;
                }
                for (size_t i = 0; i < step.interior.size(); ++i) {
                    int u = step.interior[i];
                    alive[u] = true;
                    adj[u] = step.int_nbrs[i];
                    for (int v : adj[u]) {
                        if (alive[v] && !has_edge(v, u)) adj[v].push_back(u);
                    }
                    st.ops_c_reduce += (i64)adj[u].size() + 1;
                }
                if (!color_subgraph_exact(step.interior, 0)) {
                    // Run Kempe flips anchored on ring vertices until extendable
                    bool fixed = false;
                    for (int attempt = 0; attempt < 512 && !fixed; ++attempt) {
                        int r_v = step.ring[rng() % step.ring.size()];
                        int c_from = col[r_v];
                        int c_to = (c_from + 1 + (rng() % 3)) % 4;
                        kempe_flip(r_v, c_from, c_to, -1, comp, vis, vis_tag);
                        fixed = color_subgraph_exact(step.interior, 0);
                    }
                    if (!fixed) ok = false;
                }
            }
        }

        // Verify valid 4-coloring on the original graph G!
        if (ok) {
            for (int u = 0; u < G.V; ++u) {
                if (col[u] < 0 || col[u] >= 4) { ok = false; break; }
                for (int v : G.rot[u]) {
                    if (col[u] == col[v]) { ok = false; break; }
                }
                if (!ok) break;
            }
        }
        st.valid_4coloring = ok;
        auto t1 = std::chrono::steady_clock::now();
        st.wall_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        return st;
    }
};

// ============================================================================
// 5. CLI Subcommands
// ============================================================================

static int cmd_crosscheck(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "Usage: saddle_ops_engine crosscheck <base_rules> <split_rules> [V=1000]\n";
        return 1;
    }
    RuleSet r1, r2;
    if (!r1.load(argv[2]) || !r2.load(argv[3])) {
        std::cerr << "Failed to load rules\n";
        return 1;
    }
    int V = (argc >= 5) ? std::stoi(argv[4]) : 1000;
    CompiledRuleDAG d1, d2;
    d1.compile(r1);
    d2.compile(r2);
    ConfigPool empty_pool;

    PlanarTri G = generate_min5_sphere(V, 42);
    std::string err;
    if (!G.verify_sphere(&err)) {
        std::cerr << "Sphere verification failed: " << err << "\n";
        return 1;
    }

    SaddleColorEngine e1_lin(r1, d1, empty_pool);
    SaddleColorEngine e1_dag(r1, d1, empty_pool);
    SaddleColorEngine e2_lin(r2, d2, empty_pool);
    SaddleColorEngine e2_dag(r2, d2, empty_pool);
    for (auto* e : {&e1_lin, &e1_dag, &e2_lin, &e2_dag}) {
        e->V_orig = G.V; e->adj = G.rot;
        e->alive.assign(G.V, true); e->charge.assign(G.V, 0);
    }
    e1_lin.recompute_all_charges(false);
    e1_dag.recompute_all_charges(true);
    e2_lin.recompute_all_charges(false);
    e2_dag.recompute_all_charges(true);

    i64 sum1 = 0, sum2 = 0;
    int mismatches = 0;
    for (int u = 0; u < G.V; ++u) {
        if (e1_lin.charge[u] != e1_dag.charge[u] ||
            e1_lin.charge[u] != e2_lin.charge[u] ||
            e2_lin.charge[u] != e2_dag.charge[u]) mismatches++;
        sum1 += e1_lin.charge[u];
        sum2 += e2_dag.charge[u];
    }
    std::cout << "crosscheck V=" << V
              << " min_deg=" << G.min_deg()
              << " sum_charge=" << sum1 << " (expected " << 12LL * r1.scale << ")"
              << " dag1_nodes=" << d1.nodes.size()
              << " dag2_nodes=" << d2.nodes.size()
              << " mismatches=" << mismatches << "\n";
    return (mismatches == 0 && sum1 == 12LL * r1.scale && sum2 == 12LL * r2.scale) ? 0 : 1;
}

static int cmd_bench(int argc, char** argv) {
    if (argc < 6) {
        std::cerr << "Usage: saddle_ops_engine bench <rules> <pool> <mode> <V> [seed=1]\n";
        return 1;
    }
    RuleSet rs;
    if (!rs.load(argv[2])) { std::cerr << "Failed to load rules\n"; return 1; }
    ConfigPool pool;
    if (!pool.load(argv[3])) { std::cerr << "Failed to load pool\n"; return 1; }
    std::string mode_str = argv[4];
    BenchMode mode = BenchMode::CLASSIC_SEQ_SCAN;
    if (mode_str == "CLASSIC_SEQ_SCAN") mode = BenchMode::CLASSIC_SEQ_SCAN;
    else if (mode_str == "CLASSIC_SEQ_INC") mode = BenchMode::CLASSIC_SEQ_INC;
    else if (mode_str == "SE_COMPILED_SCAN") mode = BenchMode::SE_COMPILED_SCAN;
    else if (mode_str == "SE_COMPILED_INC") mode = BenchMode::SE_COMPILED_INC;
    else if (mode_str == "SW_BATCH_MIS") mode = BenchMode::SW_BATCH_MIS;
    else { std::cerr << "Unknown mode: " << mode_str << "\n"; return 1; }

    int V = std::stoi(argv[5]);
    uint64_t seed = (argc >= 7) ? std::stoull(argv[6]) : 1ULL;

    CompiledRuleDAG dag;
    dag.compile(rs);

    PlanarTri G = generate_min5_sphere(V, seed);
    SaddleColorEngine eng(rs, dag, pool);
    ColorStats st = eng.solve(G, mode);

    std::cout << "{"
              << "\"mode\":\"" << mode_str << "\","
              << "\"V\":" << V << ","
              << "\"R\":" << rs.parts.size() << ","
              << "\"C\":" << pool.cfgs.size() << ","
              << "\"dag_nodes\":" << dag.nodes.size() << ","
              << "\"valid\":" << (st.valid_4coloring ? "true" : "false") << ","
              << "\"total_ops\":" << st.total_ops() << ","
              << "\"ops_a\":" << st.ops_a_discharge << ","
              << "\"ops_b\":" << st.ops_b_rotocc << ","
              << "\"ops_c\":" << st.ops_c_reduce << ","
              << "\"ops_d\":" << st.ops_d_kempe << ","
              << "\"rounds\":" << st.n_rounds << ","
              << "\"batches\":" << st.n_batches << ","
              << "\"red_D\":" << st.reductions_D << ","
              << "\"red_C\":" << st.reductions_C << ","
              << "\"red_M\":" << st.reductions_M << ","
              << "\"deg34\":" << st.deg34_steps << ","
              << "\"kempe_flips\":" << st.kempe_chains_flipped << ","
              << "\"kempe_bfs_verts\":" << st.kempe_bfs_verts << ","
              << "\"wall_ms\":" << std::fixed << std::setprecision(3) << st.wall_ms
              << "}\n";
    return st.valid_4coloring ? 0 : 2;
}

static int cmd_neg_controls(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "Usage: saddle_ops_engine neg-controls <rules> <pool>\n";
        return 1;
    }
    RuleSet rs;
    if (!rs.load(argv[2])) return 1;
    ConfigPool pool;
    if (!pool.load(argv[3])) return 1;

    // NC1: Drop half the rules -> must break discharging conservation or fail to cover positive vertices
    RuleSet rs_bad = rs;
    rs_bad.parts.resize(rs.parts.size() / 2);
    CompiledRuleDAG dag_bad;
    dag_bad.compile(rs_bad);
    PlanarTri G = generate_min5_sphere(500, 7);
    SaddleColorEngine e_good(rs, dag_bad, pool);
    e_good.V_orig = G.V; e_good.adj = G.rot;
    e_good.alive.assign(G.V, true); e_good.charge.assign(G.V, 0);
    e_good.recompute_all_charges(false);
    SaddleColorEngine e_bad(rs_bad, dag_bad, pool);
    e_bad.V_orig = G.V; e_bad.adj = G.rot;
    e_bad.alive.assign(G.V, true); e_bad.charge.assign(G.V, 0);
    e_bad.recompute_all_charges(true);
    int diff_cnt = 0;
    for (int u = 0; u < G.V; ++u) if (e_good.charge[u] != e_bad.charge[u]) diff_cnt++;
    bool nc1_ok = (diff_cnt > 0);

    // NC2: Empty config pool -> must fail to 4-color V=500 (since min_deg >= 5)
    ConfigPool empty_pool;
    CompiledRuleDAG dag_good;
    dag_good.compile(rs);
    SaddleColorEngine e_nc2(rs, dag_good, empty_pool);
    ColorStats st_nc2 = e_nc2.solve(G, BenchMode::SE_COMPILED_INC);
    bool nc2_ok = (!st_nc2.valid_4coloring);

    // NC3: Corrupted sphere (remove one edge) -> verify_sphere must reject
    PlanarTri G_bad = G;
    G_bad.rot[0].pop_back();
    std::string err;
    bool nc3_ok = (!G_bad.verify_sphere(&err));

    std::cout << "NC1_rule_drop_diff=" << diff_cnt << " (" << (nc1_ok ? "PASS" : "FAIL") << ")\n";
    std::cout << "NC2_empty_pool_valid=" << (st_nc2.valid_4coloring ? "true" : "false") << " (" << (nc2_ok ? "PASS" : "FAIL") << ")\n";
    std::cout << "NC3_bad_sphere_err=" << err << " (" << (nc3_ok ? "PASS" : "FAIL") << ")\n";
    return (nc1_ok && nc2_ok && nc3_ok) ? 0 : 1;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: saddle_ops_engine <crosscheck | bench | neg-controls> ...\n";
        return 1;
    }
    std::string sub = argv[1];
    if (sub == "crosscheck") return cmd_crosscheck(argc, argv);
    if (sub == "bench") return cmd_bench(argc, argv);
    if (sub == "neg-controls") return cmd_neg_controls(argc, argv);
    std::cerr << "Unknown subcommand: " << sub << "\n";
    return 1;
}

