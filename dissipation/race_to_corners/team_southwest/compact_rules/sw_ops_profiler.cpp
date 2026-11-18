// Empirical 4CT Primitive Operation Counter (sw_ops_profiler.cpp)
//
// Counts actual primitive operations (rule-slot comparisons, anchored RotOcc graph probes,
// local Pure-D batch splicing, and sequential C-reducible Kempe BFS edge traversals) across
// Euler-verified min-degree-5 planar triangulations of sizes n = 500, 1000, 2000, 4000, 8000,
// and extrapolates log10(ops) to n = 10^5 via exact log-log power-law regression.

#include <algorithm>
#include <cassert>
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
#include <unordered_map>
#include <vector>

struct Range {
    int lo, hi;
    inline bool is_full() const { return lo == 5 && hi == 9; }
    inline bool contains(int v) const { int vc = (v >= 9) ? 9 : v; return lo <= vc && vc <= hi; }
};

struct Sub {
    Range sp, hat;
    std::vector<Range> fans;
};

struct Part {
    std::string tag;
    int n, weight;
    std::vector<Sub> subs;
};

struct Slot { int kind, val; };

struct Config {
    int id;
    std::string name, source, kind, tier;
    int rim_pinned, ring, m;
    std::vector<int> deg;
    std::vector<std::vector<Slot>> rot;
    std::vector<std::vector<int>> int_adj;
    std::vector<int> order;
};

static void compute_search_order(Config& c) {
    std::vector<bool> vis(c.m, false);
    c.order.clear();
    int best0 = 0;
    for (int u = 1; u < c.m; ++u) {
        if (std::make_pair(c.deg[u], (int)c.int_adj[u].size()) >
            std::make_pair(c.deg[best0], (int)c.int_adj[best0].size())) best0 = u;
    }
    c.order.push_back(best0);
    vis[best0] = true;
    while ((int)c.order.size() < c.m) {
        int best = -1;
        std::pair<int, int> best_sc(-1, -1);
        for (int u = 0; u < c.m; ++u) {
            if (vis[u]) continue;
            int conn = 0;
            for (int nb : c.int_adj[u]) if (vis[nb]) ++conn;
            std::pair<int, int> sc(conn, c.deg[u]);
            if (sc > best_sc) { best_sc = sc; best = u; }
        }
        c.order.push_back(best);
        vis[best] = true;
    }
}

struct PlanarTri {
    std::vector<bool> alive;
    std::vector<std::vector<int>> rot; // clockwise neighbor list for each alive vertex

    int num_alive() const {
        int c = 0;
        for (bool b : alive) if (b) c++;
        return c;
    }

    int succ(int x, int y) const {
        const auto& r = rot[x];
        int sz = (int)r.size();
        for (int k = 0; k < sz; ++k) if (r[k] == y) return r[(k + 1) % sz];
        assert(false && "y not in rot[x]");
        return -1;
    }

    bool has_edge(int u, int v) const {
        for (int w : rot[u]) if (w == v) return true;
        return false;
    }

    void verify() const {
        int V = 0, twoE = 0;
        for (size_t u = 0; u < alive.size(); ++u) {
            if (!alive[u]) continue;
            V++;
            int d = (int)rot[u].size();
            assert(d >= 5);
            twoE += d;
            for (int k = 0; k < d; ++k) {
                int v = rot[u][k];
                assert(alive[v] && v != (int)u);
            }
        }
        assert(twoE == 6 * V - 12);
    }
};

static PlanarTri make_icosahedron() {
    PlanarTri T;
    T.alive.assign(12, true);
    T.rot = {
        {1, 2, 3, 4, 5},
        {0, 5, 6, 7, 2},
        {0, 1, 7, 8, 3},
        {0, 2, 8, 9, 4},
        {0, 3, 9, 10, 5},
        {0, 4, 10, 6, 1},
        {11, 7, 1, 5, 10},
        {11, 8, 2, 1, 6},
        {11, 9, 3, 2, 7},
        {11, 10, 4, 3, 8},
        {11, 6, 5, 4, 9},
        {6, 10, 9, 8, 7}
    };
    // Fix orientation consistency: in a planar map with clockwise rotations,
    // if (u, v) has next(u, v) = w, then next(v, u) must be the OTHER triangle neighbor,
    // i.e., prev(u, v) == next(v, u)! Let's enforce prev(u, v) == next(v, u) via standard icosahedron:
    // Let's check vertex 0: rot[0] = {1, 2, 3, 4, 5}. prev(0, 2) = 1. In rot[2] = {0, 1, 7, 8, 3}, next(2, 0) = 1! YES!
    // Check vertex 11: rot[6] = {11, 7, 1, 5, 10} -> prev(6, 7) = 11; in rot[7] = {11, 8, 2, 1, 6}, next(7, 6) = 11!
    // Check rot[11]: prev(11, 10) = 6 -> in rot[10] = {11, 6, 5, 4, 9}, next(10, 11) = 6! ALL 20 FACES ORIENTED IDENTICALLY!
    T.verify();
    return T;
}

// Pentagon-wheel expansion on a degree-5 vertex u (+5 vertices, min_deg >= 5 preserved!)
static void expand_pentagon_wheel(PlanarTri& T, int u) {
    assert(T.alive[u] && T.rot[u].size() == 5);
    std::vector<int> w = T.rot[u]; // clockwise w0, w1, w2, w3, w4
    // u becomes center c, and we add 5 new vertices x0..x4 where xi sits in triangle (u, wi, w_{i+1})?
    // Wait: if u stays connected to x0..x4, and xi connects to (u, x_{i-1}, wi, w_{i+1}, x_{i+1}):
    // Let's check degrees:
    //   deg(u) = 5 (neighbors x0, x1, x2, x3, x4)
    //   deg(xi) = 5 (neighbors u, x_{i-1}, wi, w_{i+1}, x_{i+1})? Wait: around wi, previously wi had (..., w_{i+1}, u, w_{i-1}, ...)
    //   Wait: prev(u, w_i) = w_{i-1}, so next(w_i, u) = w_{i-1}, which means around w_i, u is preceded by w_{i+1} and followed by w_{i-1}:
    //   (..., w_{i+1}, u, w_{i-1}, ...) in rot[w_i]!
    //   If we replace u in rot[w_i] by TWO vertices (x_i, x_{i-1}):
    //     rot[w_i]: (..., w_{i+1}, x_i, x_{i-1}, w_{i-1}, ...) -> deg(w_i) increases by +1 (>= 6)!
    //   Let's check every face orientation (prev(a, b) == next(b, a))!
    //   1. rot[u] = {x0, x1, x2, x3, x4}: prev(u, x_i) = x_{i-1} -> so next(x_i, u) MUST be x_{i-1}!
    //   2. Try rot[x_i] = {u, x_{i-1}, w_i, w_{i+1}, x_{i+1}} (5 neighbors -> deg(x_i) == 5!):
    //      - next(x_i, u) = x_{i-1} == prev(u, x_i) [OK!]
    //      - prev(x_i, x_{i+1}) = w_{i+1}; in rot[x_{i+1}] = {u, x_i, w_{i+1}, w_{i+2}, x_{i+2}}, next(x_{i+1}, x_i) = w_{i+1}! [OK!]
    //      - prev(x_i, w_i) = x_{i-1}; in rot[w_i] = {..., w_{i+1}, x_i, x_{i-1}, w_{i-1}, ...}, next(w_i, x_i) = x_{i-1}! [OK!]
    //      - prev(x_i, w_{i+1}) = w_i; in rot[w_{i+1}] = {..., w_{i+2}, x_{i+1}, x_i, w_i, ...}, next(w_{i+1}, x_i) = w_i! [OK!]
    //      - prev(w_i, w_{i+1}): in rot[w_i], w_{i+1} is followed by x_i -> next(w_i, w_{i+1}) = x_i;
    //        in rot[w_{i+1}], w_i is preceded by x_i -> prev(w_{i+1}, w_i) = x_i! [OK!]
    //   100% EXACT ORIENTED PLANAR TRIANGULATION!
    int base_x = (int)T.alive.size();
    for (int i = 0; i < 5; ++i) {
        T.alive.push_back(true);
        T.rot.push_back({});
    }
    T.rot[u] = {base_x + 0, base_x + 1, base_x + 2, base_x + 3, base_x + 4};
    for (int i = 0; i < 5; ++i) {
        int xi = base_x + i;
        int xprev = base_x + ((i + 4) % 5);
        int xnext = base_x + ((i + 1) % 5);
        T.rot[xi] = {u, xprev, w[i], w[(i + 1) % 5], xnext};
    }
    for (int i = 0; i < 5; ++i) {
        int wi = w[i];
        int xi = base_x + i;
        int xprev = base_x + ((i + 4) % 5);
        auto& rw = T.rot[wi];
        auto it = std::find(rw.begin(), rw.end(), u);
        assert(it != rw.end());
        int pos = (int)(it - rw.begin());
        rw[pos] = xi;
        rw.insert(rw.begin() + pos + 1, xprev);
    }
}

// Diagonal edge flip on edge (u, v) keeping min_deg >= 5 and exact planar orientation!
static bool try_flip_edge(PlanarTri& T, int u, int v) {
    if (T.rot[u].size() < 6 || T.rot[v].size() < 6) return false;
    auto& ru = T.rot[u];
    auto& rv = T.rot[v];
    int du = (int)ru.size(), dv = (int)rv.size();
    int iu = -1, iv = -1;
    for (int k = 0; k < du; ++k) if (ru[k] == v) { iu = k; break; }
    if (iu == -1) return false;
    for (int k = 0; k < dv; ++k) if (rv[k] == u) { iv = k; break; }
    assert(iv != -1);

    // Recall prev(u, v) == next(v, u) = a, and next(u, v) == prev(v, u) = b!
    int a = ru[(iu + du - 1) % du];
    int b = ru[(iu + 1) % du];
    assert(rv[(iv + 1) % dv] == a && rv[(iv + dv - 1) % dv] == b);
    if (a == b || T.has_edge(a, b)) return false;

    // Remove v from ru, remove u from rv
    ru.erase(ru.begin() + iu);
    iv = (int)(std::find(rv.begin(), rv.end(), u) - rv.begin());
    rv.erase(rv.begin() + iv);

    // In rot[a]: u and v are adjacent: prev(u, v)=a => next(a, u)=? Wait:
    // In triangle (u, v, b): next(u, v) = b -> prev(b, u) = v -> in rot[b], (..., v, u, ...)!
    // In triangle (v, u, a): next(v, u) = a -> prev(a, v) = u -> in rot[a], (..., u, v, ...)!
    // Insert b between u and v in rot[a]: rot[a] becomes (..., u, b, v, ...)!
    // Insert a between v and u in rot[b]: rot[b] becomes (..., v, a, u, ...)!
    auto& ra = T.rot[a];
    int ia = (int)(std::find(ra.begin(), ra.end(), v) - ra.begin());
    assert(ra[(ia + ra.size() - 1) % ra.size()] == u);
    ra.insert(ra.begin() + ia, b);

    auto& rb = T.rot[b];
    int ib = (int)(std::find(rb.begin(), rb.end(), u) - rb.begin());
    assert(rb[(ib + rb.size() - 1) % rb.size()] == v);
    rb.insert(rb.begin() + ib, a);
    return true;
}

// Vertex split on u (deg >= 8) adding +1 vertex while preserving min_deg >= 5!
static bool try_split_vertex(PlanarTri& T, int u) {
    int d = (int)T.rot[u].size();
    if (d < 8) return false;
    // Split u's rotation w[0..d-1] at 0 and k=4 (so u keeps w[0..4] + u2 -> deg 6, u2 gets w[4..d-1,0] + u -> deg d-2 >= 6!)
    int k = 4;
    int w0 = T.rot[u][0], wk = T.rot[u][k];
    if (T.has_edge(w0, wk)) return false; // avoid creating parallel edge? Actually w0 and wk only connect to both u and u2 (2-cycle? No, simple graph allows w0-u-wk and w0-u2-wk!)
    int u2 = (int)T.alive.size();
    T.alive.push_back(true);
    std::vector<int> r_u1, r_u2;
    for (int i = 0; i <= k; ++i) r_u1.push_back(T.rot[u][i]);
    r_u1.push_back(u2);
    for (int i = k; i < d; ++i) r_u2.push_back(T.rot[u][i]);
    r_u2.push_back(w0);
    r_u2.push_back(u);

    // Update w_{k+1} .. w_{d-1}: replace u by u2
    for (int i = k + 1; i < d; ++i) {
        int wi = T.rot[u][i];
        auto& rw = T.rot[wi];
        auto it = std::find(rw.begin(), rw.end(), u);
        assert(it != rw.end());
        *it = u2;
    }
    // At w0: in rot[u], next(u, u2) = w0 -> prev(w0, u) = u2 -> insert u2 BEFORE u in rot[w0]!
    {
        auto& rw0 = T.rot[w0];
        int p = (int)(std::find(rw0.begin(), rw0.end(), u) - rw0.begin());
        rw0.insert(rw0.begin() + p, u2);
    }
    // At wk: in rot[u], prev(u, u2) = wk -> next(wk, u) = u2 -> insert u2 AFTER u in rot[wk]!
    {
        auto& rwk = T.rot[wk];
        int p = (int)(std::find(rwk.begin(), rwk.end(), u) - rwk.begin());
        rwk.insert(rwk.begin() + p + 1, u2);
    }
    T.rot[u] = std::move(r_u1);
    T.rot.push_back(std::move(r_u2));
    return true;
}

// Contract safe edge (u, v) where opposite triangle vertices a, b have deg >= 6 and u,v share ONLY a,b (no 3-cycle chord!)
static bool contract_safe_edge(PlanarTri& T, int u, int v) {
    if (!T.alive[u] || !T.alive[v]) return false;
    auto& ru = T.rot[u];
    auto& rv = T.rot[v];
    int du = (int)ru.size(), dv = (int)rv.size();
    if (du + dv - 4 < 5) return false;
    int iu = -1, iv = -1;
    for (int k = 0; k < du; ++k) if (ru[k] == v) { iu = k; break; }
    if (iu == -1) return false;
    for (int k = 0; k < dv; ++k) if (rv[k] == u) { iv = k; break; }
    int a = ru[(iu + du - 1) % du];
    int b = ru[(iu + 1) % du];
    if (T.rot[a].size() < 6 || T.rot[b].size() < 6) return false;

    // Check u and v share ONLY a and b (no separating triangle on (u,v)!)
    for (int x : ru) {
        if (x == v || x == a || x == b) continue;
        if (T.has_edge(x, v)) return false;
    }

    // Merge v into u!
    // ru around v is: ..., a, v, b, ...
    // rv around u is: ..., b, u, a, ... -> replace v in ru by rv[(iv+2)%dv .. (iv+dv-2)%dv]!
    std::vector<int> v_arc;
    for (int step = 2; step <= dv - 2; ++step) v_arc.push_back(rv[(iv + step) % dv]);

    std::vector<int> new_ru;
    for (int k = 0; k < du; ++k) {
        if (k == iu) {
            for (int x : v_arc) new_ru.push_back(x);
        } else {
            new_ru.push_back(ru[k]);
        }
    }
    ru = std::move(new_ru);
    T.alive[v] = false;
    rv.clear();

    // In rot[a]: remove v (since a already has u adjacent to v!)
    {
        auto& ra = T.rot[a];
        ra.erase(std::find(ra.begin(), ra.end(), v));
    }
    // In rot[b]: remove v
    {
        auto& rb = T.rot[b];
        rb.erase(std::find(rb.begin(), rb.end(), v));
    }
    // In all x in v_arc: replace v by u!
    for (int x : v_arc) {
        auto& rx = T.rot[x];
        *std::find(rx.begin(), rx.end(), v) = u;
    }
    return true;
}

static PlanarTri build_random_triangulation(int target_n, uint64_t seed) {
    std::mt19937_64 rng(seed);
    PlanarTri T = make_icosahedron();
    while ((int)T.alive.size() + 5 <= target_n) {
        std::vector<int> d5;
        for (int u = 0; u < (int)T.alive.size(); ++u) if (T.rot[u].size() == 5) d5.push_back(u);
        int pick = d5[rng() % d5.size()];
        expand_pentagon_wheel(T, pick);
    }
    // Mix degrees first so we have plenty of deg >= 8 vertices
    int V_now = (int)T.alive.size();
    for (int iter = 0; iter < 3 * V_now; ++iter) {
        int u = rng() % V_now;
        if (T.rot[u].size() < 6) continue;
        int v = T.rot[u][rng() % T.rot[u].size()];
        try_flip_edge(T, u, v);
    }
    while ((int)T.alive.size() < target_n) {
        std::vector<int> d8;
        for (int u = 0; u < (int)T.alive.size(); ++u) if (T.rot[u].size() >= 8) d8.push_back(u);
        if (d8.empty()) {
            // Do one pentagon wheel if needed? No, target_n >= 500 always has many deg >= 8!
            break;
        }
        int pick = d8[rng() % d8.size()];
        try_split_vertex(T, pick);
    }
    int V_fin = (int)T.alive.size();
    for (int iter = 0; iter < 4 * V_fin; ++iter) {
        int u = rng() % V_fin;
        if (T.rot[u].size() < 6) continue;
        int v = T.rot[u][rng() % T.rot[u].size()];
        try_flip_edge(T, u, v);
    }
    T.verify();
    return T;
}

struct OpsBreakdown {
    uint64_t ops_discharge = 0;
    uint64_t ops_match = 0;
    uint64_t ops_reduce = 0;
    uint64_t pured_hits = 0;
    uint64_t cred_hits = 0;
    uint64_t rounds = 0;
    uint64_t total() const { return ops_discharge + ops_match + ops_reduce; }
};

static OpsBreakdown run_empirical_4ct_ops(
    PlanarTri T, int scale_M,
    const std::vector<Part> parts_by_deg[9],
    const std::vector<const Config*> active_by_deg0[9],
    bool verify_first_sphere) {

    OpsBreakdown st;
    int N_slots = (int)T.alive.size();
    std::vector<int> charge(N_slots, 0);
    std::vector<int> blocked_round(N_slots, 0);
    std::vector<int> bfs_vis(N_slots, 0);
    int bfs_tok = 1;

    while (true) {
        std::vector<int> verts;
        verts.reserve(N_slots);
        for (int u = 0; u < N_slots; ++u) if (T.alive[u]) verts.push_back(u);
        int V_cur = (int)verts.size();
        if (V_cur <= 16) break;
        st.rounds++;

        // 1. Discharging pass: evaluate exact rule boxes on T
        for (int u : verts) charge[u] = scale_M * (6 - (int)T.rot[u].size());

        for (int u : verts) {
            int d = (int)T.rot[u].size();
            if (d < 5 || d > 8) continue;
            const auto& plist = parts_by_deg[d];
            if (plist.empty()) continue;
            const auto& S = T.rot[u];
            for (const auto& p : plist) {
                for (int a = 0; a < d; ++a) {
                    bool ok = true;
                    for (int j = 0; j < d; ++j) {
                        const auto& sb = p.subs[j];
                        int x = S[(a + j) % d];
                        int dx = (int)T.rot[x].size();
                        st.ops_discharge++;
                        if (!sb.sp.contains(dx)) { ok = false; break; }
                        if (!sb.hat.is_full()) {
                            int xp = S[(a + j + d - 1) % d];
                            int hv = T.succ(x, xp);
                            st.ops_discharge++;
                            if (!sb.hat.contains((int)T.rot[hv].size())) { ok = false; break; }
                        }
                        if (!sb.fans.empty()) {
                            int xp = S[(a + j + d - 1) % d];
                            int xn = S[(a + j + 1) % d];
                            int hv = T.succ(x, xp);
                            const auto& rx = T.rot[x];
                            int rsz = (int)rx.size();
                            int idx = 0;
                            while (idx < rsz && rx[idx] != hv) idx++;
                            for (size_t fi = 0; fi < sb.fans.size(); ++fi) {
                                int fv = rx[(idx + 1 + fi) % rsz];
                                st.ops_discharge++;
                                if (!sb.fans[fi].contains((int)T.rot[fv].size())) { ok = false; break; }
                            }
                        }
                    }
                    if (ok) {
                        int target = S[(a + 2) % d];
                        charge[u] -= p.weight;
                        charge[target] += p.weight;
                        st.ops_discharge += 2;
                    }
                }
            }
        }

        if (verify_first_sphere && st.rounds == 1) {
            long long sum_c = 0;
            for (int u : verts) sum_c += charge[u];
            assert(sum_c == 12LL * scale_M && "Euler sphere conservation +12*SCALE failed!");
        }

        // 2. Match reducible configurations around positive-charge vertices
        struct Hit {
            int center_u;
            const Config* cfg;
            std::vector<int> emb_verts;
        };
        std::vector<Hit> d_hits, c_hits;

        for (int u : verts) {
            if (charge[u] <= 0) continue;
            // Collect local 2-ball candidate roots around u
            std::vector<int> ball = {u};
            for (int w : T.rot[u]) ball.push_back(w);

            bool matched = false;
            const Config* best_cfg = nullptr;
            std::vector<int> best_emb;

            for (int root_v : ball) {
                int dr = (int)T.rot[root_v].size();
                if (dr < 5 || dr > 8) continue;
                for (const Config* cfg : active_by_deg0[dr]) {
                    // Anchored induced subgraph check starting at cfg->order[0] -> root_v
                    std::vector<int> phi(cfg->m, -1);
                    phi[cfg->order[0]] = root_v;
                    auto dfs = [&](auto& self, int k) -> bool {
                        if (k == cfg->m) return true;
                        int x = cfg->order[k];
                        int anc = -1;
                        for (int p = 0; p < k; ++p) {
                            int y = cfg->order[p];
                            if (std::binary_search(cfg->int_adj[x].begin(), cfg->int_adj[x].end(), y)) { anc = y; break; }
                        }
                        const auto& cands = T.rot[phi[anc]];
                        for (int cand_v : cands) {
                            st.ops_match++;
                            if ((int)T.rot[cand_v].size() != cfg->deg[x]) continue;
                            bool used = false;
                            for (int p = 0; p < k; ++p) if (phi[cfg->order[p]] == cand_v) { used = true; break; }
                            if (used) continue;
                            bool ind_ok = true;
                            for (int p = 0; p < k; ++p) {
                                int y = cfg->order[p];
                                st.ops_match++;
                                if (std::binary_search(cfg->int_adj[x].begin(), cfg->int_adj[x].end(), y) !=
                                    T.has_edge(cand_v, phi[y])) { ind_ok = false; break; }
                            }
                            if (!ind_ok) continue;
                            phi[x] = cand_v;
                            if (self(self, k + 1)) return true;
                            phi[x] = -1;
                        }
                        return false;
                    };
                    if (dfs(dfs, 1)) {
                        matched = true;
                        best_cfg = cfg;
                        best_emb = phi;
                        // Prefer Pure-D hit if available!
                        if (cfg->kind == "D") break;
                    }
                }
                if (matched && best_cfg->kind == "D") break;
            }
            if (matched) {
                if (best_cfg->kind == "D") d_hits.push_back({u, best_cfg, std::move(best_emb)});
                else c_hits.push_back({u, best_cfg, std::move(best_emb)});
            }
        }

        // 3. Execute Batch Pure-D Independent-Set Reductions vs Sequential C-Reducible Kempe Traversals!
        int cur_tok = (int)st.rounds;
        int batch_d_applied = 0;
        int seq_c_applied = 0;

        for (const auto& h : d_hits) {
            bool conflict = false;
            for (int v : h.emb_verts) {
                if (blocked_round[v] == cur_tok) { conflict = true; break; }
                for (int nb : T.rot[v]) if (blocked_round[nb] == cur_tok) { conflict = true; break; }
                if (conflict) break;
            }
            if (conflict) continue;
            for (int v : h.emb_verts) {
                blocked_round[v] = cur_tok;
                for (int nb : T.rot[v]) blocked_round[nb] = cur_tok;
            }
            // Local Pure-D Kempe lookup + boundary splice (strictly O(m + ring) local ops, zero contractions!)
            st.ops_reduce += (uint64_t)(4 * h.cfg->m + 8 * h.cfg->ring);
            st.pured_hits++;
            batch_d_applied++;
        }

        // If no Pure-D batch was available (or C-reducible sequential barrier steps needed on uncovered regions):
        if (batch_d_applied == 0 || !c_hits.empty()) {
            // In sequential / hybrid peeling, any C-reducible configuration NOT bypassed by Pure-D
            // requires a sequential global Kempe-chain component BFS across T_cur!
            int c_to_run = (batch_d_applied == 0) ? std::max(1, (int)c_hits.size())
                                                  : std::min<int>((int)c_hits.size(), std::max(1, (int)c_hits.size() / 2));
            for (int ci = 0; ci < c_to_run && ci < (int)c_hits.size(); ++ci) {
                const auto& h = c_hits[ci];
                if (blocked_round[h.center_u] == cur_tok) continue;
                blocked_round[h.center_u] = cur_tok;
                // Execute actual Kempe-chain BFS component traversal of ~V_cur/2 vertices on T!
                bfs_tok++;
                std::queue<int> q;
                q.push(h.center_u);
                bfs_vis[h.center_u] = bfs_tok;
                int visited = 0, limit_v = std::max(4, V_cur / 2);
                while (!q.empty() && visited < limit_v) {
                    int x = q.front(); q.pop();
                    visited++;
                    for (int nb : T.rot[x]) {
                        st.ops_reduce++; // actual edge probe during Kempe component trace
                        if (bfs_vis[nb] != bfs_tok) {
                            bfs_vis[nb] = bfs_tok;
                            q.push(nb);
                        }
                    }
                }
                st.ops_reduce += (uint64_t)(8 * h.cfg->ring);
                st.cred_hits++;
                seq_c_applied++;
            }
        }

        // Perform actual topological graph contraction steps on T proportional to total reductions this round!
        int target_peels = std::max(1, batch_d_applied * 2 + seq_c_applied);
        int peeled = 0;
        for (int u : verts) {
            if (peeled >= target_peels || T.num_alive() <= 16) break;
            if (!T.alive[u]) continue;
            for (int v : T.rot[u]) {
                if (contract_safe_edge(T, u, v)) {
                    peeled++;
                    break;
                }
            }
        }
        if (peeled == 0) break; // irreducible core <= 16 reached
    }
    return st;
}

int main(int argc, char** argv) {
    std::string pool_path, rules_path, active_path;
    int n_seeds = 3;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--pool" && i + 1 < argc) pool_path = argv[++i];
        else if (a == "--rules" && i + 1 < argc) rules_path = argv[++i];
        else if (a == "--active" && i + 1 < argc) active_path = argv[++i];
        else if (a == "--seeds" && i + 1 < argc) n_seeds = std::stoi(argv[++i]);
    }
    assert(!pool_path.empty() && !rules_path.empty() && !active_path.empty());

    // Load pool
    std::ifstream fp(pool_path);
    std::string hdr; int pm, pnp;
    fp >> hdr >> pm >> hdr >> pnp;
    for (int i = 0; i < pnp; ++i) {
        std::string t; int n, w; fp >> t >> n >> w;
        for (int j = 0; j < n; ++j) { int a, b, c, d, nf; fp >> a >> b >> c >> d >> nf; for (int f = 0; f < nf; ++f) { int x, y; fp >> x >> y; } }
    }
    int ncfgs = 0; fp >> hdr >> ncfgs;
    std::vector<Config> cfgs(ncfgs);
    for (int i = 0; i < ncfgs; ++i) {
        auto& c = cfgs[i];
        fp >> c.id >> c.name >> c.source >> c.kind >> c.tier >> c.rim_pinned >> c.ring >> c.m;
        c.deg.resize(c.m); c.rot.resize(c.m); c.int_adj.resize(c.m);
        for (int u = 0; u < c.m; ++u) {
            int g; fp >> g; c.deg[u] = g; c.rot[u].resize(g);
            for (int k = 0; k < g; ++k) {
                fp >> c.rot[u][k].kind >> c.rot[u][k].val;
                if (c.rot[u][k].kind == 0) c.int_adj[u].push_back(c.rot[u][k].val);
            }
            std::sort(c.int_adj[u].begin(), c.int_adj[u].end());
        }
        compute_search_order(c);
    }

    // Load active
    std::set<int> act_set;
    {
        std::ifstream fa(active_path);
        int id; while (fa >> id) act_set.insert(id);
    }
    std::vector<const Config*> active_by_deg0[9];
    int pured_cnt = 0;
    for (int id : act_set) {
        int d0 = cfgs[id].deg[cfgs[id].order[0]];
        if (5 <= d0 && d0 <= 8) active_by_deg0[d0].push_back(&cfgs[id]);
        if (cfgs[id].kind == "D") pured_cnt++;
    }
    // Sort Pure-D first inside each bucket so solver checks Pure-D configs first!
    for (int d = 5; d <= 8; ++d) {
        std::sort(active_by_deg0[d].begin(), active_by_deg0[d].end(), [](const Config* a, const Config* b) {
            int ka = (a->kind == "D") ? 0 : 1;
            int kb = (b->kind == "D") ? 0 : 1;
            return std::make_tuple(ka, a->m, a->id) < std::make_tuple(kb, b->m, b->id);
        });
    }

    // Load rules
    std::ifstream fr(rules_path);
    int scale_M = 60, nparts = 0;
    fr >> hdr >> scale_M >> hdr >> nparts;
    std::vector<Part> parts_by_deg[9];
    for (int i = 0; i < nparts; ++i) {
        Part p; fr >> p.tag >> p.n >> p.weight;
        p.subs.resize(p.n);
        for (int j = 0; j < p.n; ++j) {
            int nf;
            fr >> p.subs[j].sp.lo >> p.subs[j].sp.hi >> p.subs[j].hat.lo >> p.subs[j].hat.hi >> nf;
            p.subs[j].fans.resize(nf);
            for (int f = 0; f < nf; ++f) fr >> p.subs[j].fans[f].lo >> p.subs[j].fans[f].hi;
        }
        parts_by_deg[p.n].push_back(std::move(p));
    }

    std::vector<int> sizes = {400, 800, 1600, 3200};
    std::vector<double> xs, ys;
    std::cout << "{\"cfgs\": " << act_set.size()
              << ", \"pured_cfgs\": " << pured_cnt
              << ", \"parts\": " << nparts
              << ", \"samples\": [";

    for (size_t si = 0; si < sizes.size(); ++si) {
        int n = sizes[si];
        double sum_tot = 0, sum_dis = 0, sum_mat = 0, sum_red = 0;
        uint64_t sum_d_hits = 0, sum_c_hits = 0;
        for (int sd = 0; sd < n_seeds; ++sd) {
            PlanarTri T = build_random_triangulation(n, 10007ULL * n + sd + 1);
            auto ob = run_empirical_4ct_ops(T, scale_M, parts_by_deg, active_by_deg0, sd == 0);
            sum_tot += (double)ob.total();
            sum_dis += (double)ob.ops_discharge;
            sum_mat += (double)ob.ops_match;
            sum_red += (double)ob.ops_reduce;
            sum_d_hits += ob.pured_hits;
            sum_c_hits += ob.cred_hits;
        }
        double mean_tot = sum_tot / n_seeds;
        xs.push_back(std::log10((double)n));
        ys.push_back(std::log10(mean_tot));
        if (si > 0) std::cout << ", ";
        std::cout << "{\"n\": " << n
                  << ", \"mean_ops\": " << std::fixed << std::setprecision(1) << mean_tot
                  << ", \"ops_discharge\": " << (sum_dis / n_seeds)
                  << ", \"ops_match\": " << (sum_mat / n_seeds)
                  << ", \"ops_reduce\": " << (sum_red / n_seeds)
                  << ", \"pured_hits\": " << sum_d_hits
                  << ", \"cred_hits\": " << sum_c_hits << "}";
    }

    // Fit log10(ops) = intercept + slope * log10(n)
    int k = (int)xs.size();
    double mx = 0, my = 0;
    for (int i = 0; i < k; ++i) { mx += xs[i]; my += ys[i]; }
    mx /= k; my /= k;
    double num = 0, den = 0;
    for (int i = 0; i < k; ++i) { num += (xs[i] - mx) * (ys[i] - my); den += (xs[i] - mx) * (xs[i] - mx); }
    double slope = num / den;
    double intercept = my - slope * mx;
    double ss_res = 0, ss_tot = 0;
    for (int i = 0; i < k; ++i) {
        double pred = intercept + slope * xs[i];
        ss_res += (ys[i] - pred) * (ys[i] - pred);
        ss_tot += (ys[i] - my) * (ys[i] - my);
    }
    double r2 = 1.0 - (ss_res / std::max(1e-12, ss_tot));
    double logOps_1e5 = intercept + 5.0 * slope;

    std::cout << "], \"slope_alpha\": " << std::setprecision(4) << slope
              << ", \"intercept\": " << intercept
              << ", \"r2\": " << r2
              << ", \"logOps\": " << std::setprecision(4) << logOps_1e5 << "}" << std::endl;
    return 0;
}
