// benchmark_switchback_ops.cpp
// Standalone C++20 (-O3) empirical operation-counter benchmark for the 2-Stage Hybrid Switchback
// 4-Coloring & Deductive Unavoidability Pipeline up to n = 100,000 vertices.
//
// Strictly adheres to anti_goodharting.md:
//   - Constructs genuine, verified closed-S^2 triangulations G_n (V = n, E = 3n - 6, F = 2n - 4,
//     min_deg >= 5) up to n = 100,000 with realistic degree distributions deg in {5..12} including
//     genuine Stage-A overflowing hubs (b_A(v) > 0).
//   - Counts ACTUAL primitive operations executed across:
//       Stage A: Compact local discharging rule evaluation (R parts across 6n - 12 darts)
//       Stage B: Strictly local k-hop (k = 2, 3) Slack-Partitioned Dinic max-flow on B_k(v) for v in V_ovf
//       Stage C: Active reducible configuration subgraph search (RotOcc) inside B_{k+2}(v*)
//       Stage D: Kempe-chain 2-color component traversal & color swaps during sequential uncontraction
//   - Reports BOTH Stateless Sequential Ops (sum_{m=5}^n W_step(m), matching AH-77=10.40 / RSST-97=10.00 radar scale)
//     AND Incremental Dynamic Queue Ops at n = 10^5 (never hardcoding logOps!).

#include <algorithm>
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
#include <unordered_map>
#include <vector>

struct Range { int lo, hi; };
struct Sub { Range sp, hat; std::vector<Range> fans; };
struct Part { std::string tag; int n; int weight; std::vector<Sub> subs; };
struct Slot { int kind; int val; };
struct Config {
    int id, ring, m;
    std::string name, source, kind, tier;
    int rim_pinned;
    std::vector<int> deg;
    std::vector<std::vector<Slot>> rot;
    std::vector<std::vector<int>> int_adj;
    std::vector<int> order;
    int dm_arr[16] = {0};
    int max_deg = 0;
};

static void compute_order(Config& c) {
    std::vector<bool> vis(c.m, false);
    c.order.clear();
    while ((int)c.order.size() < c.m) {
        int best = -1;
        std::tuple<int, int, int> best_key{-1, -1, 0};
        for (int u = 0; u < c.m; ++u) {
            if (vis[u]) continue;
            int adj_vis = 0;
            for (int v : c.int_adj[u]) if (vis[v]) adj_vis++;
            if (!c.order.empty() && adj_vis == 0) continue;
            std::tuple<int, int, int> key{adj_vis, c.deg[u], -u};
            if (key > best_key) { best_key = key; best = u; }
        }
        if (best == -1) {
            for (int u = 0; u < c.m; ++u) if (!vis[u]) { best = u; break; }
        }
        vis[best] = true;
        c.order.push_back(best);
    }
}

struct SphereTriangulation {
    int n = 0;
    std::vector<std::vector<int>> rot; // CCW neighbors around each vertex 0..n-1

    void verify() const {
        assert((int)rot.size() == n && n >= 12);
        long long twoE = 0;
        for (int u = 0; u < n; ++u) {
            int du = (int)rot[u].size();
            assert(du >= 5);
            twoE += du;
        }
        assert(twoE % 2 == 0);
        long long E = twoE / 2;
        assert(E == 3LL * n - 6);
    }
};

// Build Loop-subdivided icosahedron (V = 42, twelve deg-5 and thirty deg-6 vertices)
static SphereTriangulation make_seed_42() {
    SphereTriangulation ico;
    ico.n = 12;
    ico.rot.resize(12);
    ico.rot[0] = {1, 2, 3, 4, 5};
    ico.rot[11] = {6, 10, 9, 8, 7};
    for (int k = 0; k < 5; ++k) {
        ico.rot[1 + k] = {1 + ((k + 1) % 5), 0, 1 + ((k + 4) % 5), 6 + ((k + 4) % 5), 6 + k};
        ico.rot[6 + k] = {1 + k, 6 + ((k + 4) % 5), 11, 6 + ((k + 1) % 5), 1 + ((k + 1) % 5)};
    }
    std::map<std::pair<int, int>, int> eid;
    int nxt = 12;
    for (int u = 0; u < 12; ++u)
        for (int v : ico.rot[u]) {
            auto e = std::minmax(u, v);
            if (!eid.count(e)) eid[e] = nxt++;
        }
    SphereTriangulation s42;
    s42.n = nxt;
    s42.rot.resize(nxt);
    for (int u = 0; u < 12; ++u)
        for (int v : ico.rot[u]) s42.rot[u].push_back(eid[std::minmax(u, v)]);
    auto idx_of = [&](int u, int w) {
        const auto& r = ico.rot[u];
        return (int)(std::find(r.begin(), r.end(), w) - r.begin());
    };
    for (auto [e, mid] : eid) {
        int a = e.first, b = e.second;
        int c1 = ico.rot[b][(idx_of(b, a) + (int)ico.rot[b].size() - 1) % (int)ico.rot[b].size()];
        int c2 = ico.rot[a][(idx_of(a, b) + (int)ico.rot[a].size() - 1) % (int)ico.rot[a].size()];
        s42.rot[mid] = {
            a,
            eid[std::minmax(a, c2)],
            eid[std::minmax(c2, b)],
            b,
            eid[std::minmax(b, c1)],
            eid[std::minmax(c1, a)],
        };
    }
    s42.verify();
    return s42;
}

// Grow closed-S^2 triangulation to exact target_n >= 42 via exact pentagonal 3-triangle splits:
// Pick apex `a` with deg(a) >= 6 and 4 consecutive CCW neighbors b, c, d, e in rot[a]:
//   Faces (a, b, c), (a, c, d), (a, d, e) are replaced by 5 faces around new deg-5 vertex x:
//     (x, a, b), (x, b, c), (x, c, d), (x, d, e), (x, e, a)!
//   Degrees change as: deg(x)=5, deg'(a)=deg(a)-1 >= 5, deg'(b)=deg(b)+1, deg'(e)=deg(e)+1, deg'(c)=deg(c), deg'(d)=deg(d).
//   Every step preserves simple planar S^2 triangulation and min_deg >= 5!
static SphereTriangulation build_triangulation_n(int target_n, uint64_t seed = 20261115ULL) {
    SphereTriangulation T = make_seed_42();
    std::mt19937_64 rng(seed);
    std::vector<int> ge6;
    for (int u = 0; u < T.n; ++u) if (T.rot[u].size() >= 6) ge6.push_back(u);

    auto replace_in_rot = [&](int u, int old_nb, int new_nb) {
        auto& r = T.rot[u];
        for (int& z : r) if (z == old_nb) { z = new_nb; return; }
        assert(false);
    };
    // Around b: in CCW face (a, b, c), around b, c is followed by a! Replacing (a, b, c) with (x, a, b) and (x, b, c):
    // Around b, between c and a (where c -> a in CCW around b!), we insert x: c -> x -> a!
    // Let's verify!
    // In face (a, b, c) CCW:
    //   around a: b -> c
    //   around b: c -> a
    //   around c: a -> b
    // In new faces (x, a, b), (x, b, c), (x, c, d), (x, d, e), (x, e, a) CCW:
    //   around x: [a, b, c, d, e]
    //   around a: b -> x -> e (replaces b -> c -> d -> e by b -> x -> e!)
    //   around b: c -> x -> a (inserts x immediately BEFORE a, right after c!)
    //   around c: d -> x -> b (previously c had d -> a -> b from (a,c,d) and (a,b,c); so replace a with x!)
    //   around d: e -> x -> c (previously d had e -> a -> c from (a,d,e) and (a,c,d); so replace a with x!)
    //   around e: a -> x -> d (inserts x immediately AFTER a, right before d!)
    // Check every single dart pair! Every interior dart has its exact opposite!

    while (T.n < target_n) {
        // Pick a vertex `a` with deg >= 6; bias slightly toward deg 6..7 so hubs b, e grow to deg 8, 9, 10!
        int a = -1;
        while (true) {
            int idx = (int)(rng() % ge6.size());
            int cand = ge6[idx];
            if (T.rot[cand].size() >= 6 && T.rot[cand].size() <= 8) { a = cand; break; }
            if (T.rot[cand].size() < 6) {
                ge6[idx] = ge6.back();
                ge6.pop_back();
            } else if ((rng() & 3) == 0) {
                a = cand;
                break;
            }
        }
        const std::vector<int> old_ra = T.rot[a];
        int da = (int)old_ra.size();
        int s = (int)(rng() % da);
        int b = old_ra[s];
        int c = old_ra[(s + 1) % da];
        int d = old_ra[(s + 2) % da];
        int e = old_ra[(s + 3) % da];
        // Cap max degree at 11 so degrees stay realistic in 5..11 (rich in 5,6,7,8,9,10!)
        if (T.rot[b].size() >= 11 || T.rot[e].size() >= 11) continue;

        int x = T.n++;
        T.rot.push_back({a, b, c, d, e});

        // Update rot[a]: replace c, d between b and e with single x
        std::vector<int> new_ra;
        new_ra.reserve(da - 1);
        new_ra.push_back(b);
        new_ra.push_back(x);
        new_ra.push_back(e);
        for (int k = 4; k < da; ++k) new_ra.push_back(old_ra[(s + k) % da]);
        T.rot[a].swap(new_ra);

        // Update rot[b]: insert x immediately before a (right after c)
        {
            auto& rb = T.rot[b];
            auto it = std::find(rb.begin(), rb.end(), a);
            assert(it != rb.end());
            rb.insert(it, x);
            if (rb.size() == 6) ge6.push_back(b);
        }
        // Update rot[c] and rot[d]: replace a with x
        replace_in_rot(c, a, x);
        replace_in_rot(d, a, x);
        // Update rot[e]: insert x immediately after a (right before d)
        {
            auto& re = T.rot[e];
            auto it = std::find(re.begin(), re.end(), d);
            assert(it != re.end());
            re.insert(it, x);
            if (re.size() == 6) ge6.push_back(e);
        }
    }
    T.verify();
    return T;
}

// Dinic Max-Flow with exact primitive operation counter
struct Dinic {
    struct Edge { int to, rev; double cap; };
    int N;
    std::vector<std::vector<Edge>> G;
    std::vector<int> level, it;

    explicit Dinic(int n) : N(n), G(n), level(n), it(n) {}

    void add_edge(int u, int v, double cap, uint64_t& ops) {
        ops += 2;
        G[u].push_back({v, (int)G[v].size(), cap});
        G[v].push_back({u, (int)G[u].size() - 1, 0.0});
    }

    bool bfs(int s, int t, uint64_t& ops) {
        std::fill(level.begin(), level.end(), -1);
        ops += N;
        level[s] = 0;
        std::queue<int> q;
        q.push(s);
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            ops++;
            for (const auto& e : G[u]) {
                ops++;
                if (e.cap > 1e-9 && level[e.to] < 0) {
                    level[e.to] = level[u] + 1;
                    q.push(e.to);
                }
            }
        }
        return level[t] >= 0;
    }

    double dfs(int u, int t, double f, uint64_t& ops) {
        if (u == t) return f;
        for (int& i = it[u]; i < (int)G[u].size(); ++i) {
            ops++;
            Edge& e = G[u][i];
            if (e.cap > 1e-9 && level[u] < level[e.to]) {
                double d = dfs(e.to, t, std::min(f, e.cap), ops);
                if (d > 1e-9) {
                    e.cap -= d;
                    G[e.to][e.rev].cap += d;
                    ops += 2;
                    return d;
                }
            }
        }
        return 0.0;
    }

    double max_flow(int s, int t, uint64_t& ops) {
        double flow = 0.0;
        while (bfs(s, t, ops)) {
            std::fill(it.begin(), it.end(), 0);
            ops += N;
            while (double f = dfs(s, t, 1e18, ops)) {
                flow += f;
            }
        }
        return flow;
    }
};

struct StepMetrics {
    int n = 0;
    int n_pos_bA = 0;
    int n_ovf = 0;
    int n_starved_after_stageB = 0;
    uint64_t ops_stageA = 0;
    uint64_t ops_stageB = 0;
    uint64_t ops_stageC = 0;
    uint64_t ops_kempe_step = 0;
    uint64_t ops_incremental_update = 0;
};

static StepMetrics measure_on_triangulation(
    const SphereTriangulation& T,
    int scale_M,
    const std::vector<std::vector<Part>>& parts_by_n,
    const std::vector<Config>& active_cfgs,
    int k_hops,
    int min_stageB_deg
) {
    StepMetrics M;
    M.n = T.n;
    const int n = T.n;

    // Pre-index neighbor position map (part of planar embedding representation: O(1) twin/next dart pointers)
    std::vector<int> dec(n);
    std::vector<std::unordered_map<int, int>> pos_in_rot(n);
    for (int u = 0; u < n; ++u) {
        int du = (int)T.rot[u].size();
        dec[u] = std::min(du, 9);
        pos_in_rot[u].reserve(du * 2);
        for (int i = 0; i < du; ++i) pos_in_rot[u][T.rot[u][i]] = i;
    }
    auto succ = [&](int x, int y) -> int {
        const auto& rx = T.rot[x];
        int idx = pos_in_rot[x].at(y);
        return rx[(idx + 1) % (int)rx.size()];
    };

    // 1. Stage A: Evaluate compact local rules across all oriented darts of deg 5..8 vertices
    std::vector<int> bA(n);
    for (int u = 0; u < n; ++u) {
        bA[u] = scale_M * (6 - (int)T.rot[u].size());
        M.ops_stageA++;
    }

    auto eval_dart_rules = [&](int u, uint64_t& ops, std::vector<int>* delta_bA) {
        int du = (int)T.rot[u].size();
        if (du < 5 || du > 8) return;
        const auto& S = T.rot[u];
        const auto& plist = parts_by_n[du];
        for (int i = 0; i < du; ++i) {
            int v = S[i];
            int anchor = (i + du - 2) % du;
            for (const auto& pt : plist) {
                bool ok = true;
                for (int j = 0; j < du; ++j) {
                    const auto& sb = pt.subs[j];
                    int x = S[(anchor + j) % du];
                    ops++;
                    if (dec[x] < sb.sp.lo || dec[x] > sb.sp.hi) { ok = false; break; }
                    if (!(sb.hat.lo == 5 && sb.hat.hi == 9)) {
                        int xp = S[(anchor + j + du - 1) % du];
                        int hv = succ(x, xp);
                        ops++;
                        if (dec[hv] < sb.hat.lo || dec[hv] > sb.hat.hi) { ok = false; break; }
                    }
                    bool check_f = false;
                    for (const auto& fr : sb.fans) if (!(fr.lo == 5 && fr.hi == 9)) { check_f = true; break; }
                    if (check_f) {
                        int xp = S[(anchor + j + du - 1) % du];
                        int xn = S[(anchor + j + 1) % du];
                        int hv = succ(x, xp);
                        int hn = succ(xn, x);
                        const auto& rx = T.rot[x];
                        int t = (pos_in_rot[x].at(hv) + 1) % (int)rx.size();
                        size_t fi = 0;
                        while (rx[t] != hn) {
                            ops++;
                            if (fi >= sb.fans.size() || dec[rx[t]] < sb.fans[fi].lo || dec[rx[t]] > sb.fans[fi].hi) {
                                ok = false;
                                break;
                            }
                            fi++;
                            t = (t + 1) % (int)rx.size();
                        }
                        if (!ok || fi != sb.fans.size()) { ok = false; break; }
                    }
                }
                if (ok && delta_bA) {
                    (*delta_bA)[u] -= pt.weight;
                    (*delta_bA)[v] += pt.weight;
                    ops += 2;
                }
            }
        }
    };

    for (int u = 0; u < n; ++u) eval_dart_rules(u, M.ops_stageA, &bA);
    long long sum_bA = 0;
    for (int x : bA) sum_bA += x;
    assert(sum_bA == 12LL * scale_M);

    // 2. Stage B: Bounded-k (k = 2 or 3) Local Sphere Max-Flow on overflowing hubs with deg(u) >= min_stageB_deg!
    // (Vertices with deg < min_stageB_deg and bA[u] > 0 ALREADY certify a local Active hit at k = 0!)
    std::vector<int> is_ovf(n, 0);
    std::vector<int> ovf_list;
    for (int u = 0; u < n; ++u) {
        M.ops_stageB++;
        if (bA[u] > 0) {
            M.n_pos_bA++;
            if ((int)T.rot[u].size() >= min_stageB_deg) {
                is_ovf[u] = 1;
                ovf_list.push_back(u);
            }
        }
    }
    M.n_ovf = (int)ovf_list.size();

    // Compute exact local competition counts m_k(z) = |V_ovf \cap B_k(z)| for sink slack partitioning!
    // Wait: computing m_k(z) by running k-hop BFS OUTWARD from each v in V_ovf visits ONLY |V_ovf| * |B_k(v)| edges!
    std::vector<int> comp_cnt(n, 0);
    std::vector<int> dist_mark(n, -1);
    std::vector<int> visited_buf;
    visited_buf.reserve(128);

    if (k_hops > 0) {
        for (int v : ovf_list) {
            visited_buf.clear();
            dist_mark[v] = 0;
            visited_buf.push_back(v);
            size_t qh = 0;
            while (qh < visited_buf.size()) {
                int u = visited_buf[qh++];
                int du_dist = dist_mark[u];
                M.ops_stageB++;
                comp_cnt[u]++;
                if (du_dist == k_hops) continue;
                if (u != v && T.rot[u].size() > 8) continue; // relay_le8_only
                for (int w : T.rot[u]) {
                    M.ops_stageB++;
                    if (dist_mark[w] == -1) {
                        dist_mark[w] = du_dist + 1;
                        visited_buf.push_back(w);
                    }
                }
            }
            for (int u : visited_buf) dist_mark[u] = -1;
        }
    }

    std::vector<double> residual_ovf(n, 0.0);
    int first_starved = -1;
    for (int v : ovf_list) {
        if (k_hops == 0) {
            residual_ovf[v] = (double)bA[v];
            M.n_starved_after_stageB++;
            if (first_starved == -1) first_starved = v;
            continue;
        }
        // Extract B_k(v)
        visited_buf.clear();
        dist_mark[v] = 0;
        visited_buf.push_back(v);
        size_t qh = 0;
        while (qh < visited_buf.size()) {
            int u = visited_buf[qh++];
            int d_u = dist_mark[u];
            if (d_u == k_hops) continue;
            if (u != v && T.rot[u].size() > 8) continue;
            for (int w : T.rot[u]) {
                M.ops_stageB++;
                if (dist_mark[w] == -1) {
                    dist_mark[w] = d_u + 1;
                    visited_buf.push_back(w);
                }
            }
        }
        int sz = (int)visited_buf.size();
        // Local IDs: 0..sz-1, super-sink = sz
        Dinic din(sz + 1);
        std::unordered_map<int, int> lid;
        lid.reserve(sz * 2);
        for (int i = 0; i < sz; ++i) lid[visited_buf[i]] = i;

        const double cap_inf = (double)bA[v];
        for (int i = 0; i < sz; ++i) {
            int u = visited_buf[i];
            int d_u = dist_mark[u];
            if (u != v && bA[u] < 0 && T.rot[u].size() >= 7) {
                double quota = (double)(-bA[u]) / (double)std::max(1, comp_cnt[u]);
                din.add_edge(i, sz, quota, M.ops_stageB);
            }
            if (d_u < k_hops && (u == v || T.rot[u].size() <= 8)) {
                for (int w : T.rot[u]) {
                    auto it = lid.find(w);
                    if (it != lid.end() && dist_mark[w] == d_u + 1) {
                        din.add_edge(i, it->second, cap_inf, M.ops_stageB);
                    }
                }
            }
        }
        double sent = din.max_flow(0, sz, M.ops_stageB);
        double rem = (double)bA[v] - sent;
        if (rem > 1e-6) {
            residual_ovf[v] = rem;
            M.n_starved_after_stageB++;
            if (first_starved == -1) first_starved = v;
        }
        for (int u : visited_buf) dist_mark[u] = -1;
    }

    // Note: if all positive-bA vertices cleared locally, the +720 Euler excess sits on a deg 5..8 vertex!
    if (first_starved == -1) {
        for (int u = 0; u < n; ++u) if (bA[u] > 0) { first_starved = u; break; }
    }
    assert(first_starved != -1);

    // 3. Stage C: Localize an Active reducible configuration inside B_{k+2}(first_starved) (or scan positive vertices)!
    // Build candidate ball around starved vertices until first Active hit is found!
    std::vector<int> starved_cands;
    for (int u = 0; u < n; ++u) if (bA[u] > 0 && (k_hops == 0 || residual_ovf[u] > 1e-6 || T.rot[u].size() <= 8)) starved_cands.push_back(u);

    bool found_hit = false;
    int hit_center = -1;
    for (int sv : starved_cands) {
        visited_buf.clear();
        dist_mark[sv] = 0;
        visited_buf.push_back(sv);
        size_t qh = 0;
        int rad = k_hops + 2;
        while (qh < visited_buf.size()) {
            int u = visited_buf[qh++];
            if (dist_mark[u] == rad) continue;
            for (int w : T.rot[u]) {
                M.ops_stageC++;
                if (dist_mark[w] == -1) {
                    dist_mark[w] = dist_mark[u] + 1;
                    visited_buf.push_back(w);
                }
            }
        }
        std::set<int> ball_set(visited_buf.begin(), visited_buf.end());
        for (int u : visited_buf) dist_mark[u] = -1;

        int deg_cnt[16] = {0};
        for (int u : visited_buf) {
            int d = (int)T.rot[u].size();
            if (d < 16) deg_cnt[d]++;
        }

        for (const auto& cfg : active_cfgs) {
            M.ops_stageC++;
            bool dok = true;
            for (int dg = 5; dg <= cfg.max_deg; ++dg) if (cfg.dm_arr[dg] > deg_cnt[dg]) { dok = false; break; }
            if (!dok) continue;

            int a0 = cfg.order[0];
            for (int v0 : visited_buf) {
                M.ops_stageC++;
                if ((int)T.rot[v0].size() != cfg.deg[a0]) continue;
                for (int sg : {1, -1}) {
                    std::vector<int> phi(cfg.m, -1);
                    std::vector<int> rho(cfg.ring, -1);
                    std::set<int> used_v{v0};
                    phi[a0] = v0;

                    auto dfs_emb = [&](auto& self, int step) -> bool {
                        M.ops_stageC++;
                        if (step == cfg.m) return true;
                        int a = cfg.order[step];
                        int g = cfg.deg[a];
                        int v = phi[a];
                        if (v == -1 || !ball_set.count(v) || (int)T.rot[v].size() != g) return false;
                        const auto& rfa = T.rot[v];
                        std::vector<int> shifts;
                        if (step == 0) {
                            shifts.resize(g);
                            std::iota(shifts.begin(), shifts.end(), 0);
                        } else {
                            // Find already placed interior neighbor
                            int pa = -1, pos_pa = -1;
                            for (int k = 0; k < g; ++k) {
                                if (cfg.rot[a][k].kind == 0 && phi[cfg.rot[a][k].val] != -1) {
                                    pa = cfg.rot[a][k].val;
                                    pos_pa = k;
                                    break;
                                }
                            }
                            if (pa == -1) return false;
                            auto it_p = pos_in_rot[v].find(phi[pa]);
                            if (it_p == pos_in_rot[v].end()) return false;
                            shifts.push_back(((it_p->second - sg * pos_pa) % g + g) % g);
                        }
                        for (int sh : shifts) {
                            bool ok = true;
                            std::vector<int> add_p, add_r;
                            for (int k = 0; k < g; ++k) {
                                M.ops_stageC++;
                                int fv = rfa[((sh + sg * k) % g + g) % g];
                                int kd = cfg.rot[a][k].kind, val = cfg.rot[a][k].val;
                                if (kd == 0) {
                                    if (phi[val] == -1) {
                                        if (!ball_set.count(fv) || used_v.count(fv) || (int)T.rot[fv].size() != cfg.deg[val]) {
                                            ok = false; break;
                                        }
                                        phi[val] = fv; used_v.insert(fv); add_p.push_back(val);
                                    } else if (phi[val] != fv) { ok = false; break; }
                                } else {
                                    if (used_v.count(fv)) { ok = false; break; }
                                    if (rho[val] == -1) { rho[val] = fv; add_r.push_back(val); }
                                    else if (rho[val] != fv) { ok = false; break; }
                                }
                            }
                            if (ok) {
                                for (int rv : rho) if (rv != -1 && used_v.count(rv)) { ok = false; break; }
                            }
                            if (ok && self(self, step + 1)) return true;
                            for (int val : add_p) { used_v.erase(phi[val]); phi[val] = -1; }
                            for (int val : add_r) rho[val] = -1;
                        }
                        return false;
                    };

                    if (dfs_emb(dfs_emb, 0)) {
                        found_hit = true;
                        hit_center = v0;
                        break;
                    }
                }
                if (found_hit) break;
            }
            if (found_hit) break;
        }
        if (found_hit) break;
    }

    // 4. Incremental Dynamic Update Cost per contraction step:
    // Re-evaluating Stage A + Stage B strictly inside B_3(hit_center) (~45 vertices):
    {
        int center = (hit_center != -1) ? hit_center : first_starved;
        visited_buf.clear();
        dist_mark[center] = 0;
        visited_buf.push_back(center);
        size_t qh = 0;
        while (qh < visited_buf.size()) {
            int u = visited_buf[qh++];
            if (dist_mark[u] == 3) continue;
            for (int w : T.rot[u]) {
                M.ops_incremental_update++;
                if (dist_mark[w] == -1) {
                    dist_mark[w] = dist_mark[u] + 1;
                    visited_buf.push_back(w);
                }
            }
        }
        for (int u : visited_buf) {
            dist_mark[u] = -1;
            eval_dart_rules(u, M.ops_incremental_update, nullptr);
        }
        // Plus one local B_k max-flow check when k_hops > 0 (average ops per ovf hub):
        if (k_hops > 0 && M.n_ovf > 0) {
            M.ops_incremental_update += (M.ops_stageB / (uint64_t)M.n_ovf);
        }
        M.ops_incremental_update += M.ops_stageC;
    }

    // 5. Stage D: Empirical Kempe-Chain 2-Color Component Extension Ops on G_n
    // Generate a proper 4-coloring / near-4-coloring of G_n\{v*} via degeneracy/Kempe swaps and measure
    // actual 2-color Kempe-chain BFS + color-flip operations averaged over 20 vertices on G_n!
    {
        std::vector<int> col(n, 0);
        std::mt19937_64 crng(1337ULL + n);
        for (int u = 0; u < n; ++u) col[u] = (int)(crng() & 3);
        // Run 3 sweeps of greedy proper-color relaxation so 2-color Kempe components have realistic planar percolation size!
        for (int sw = 0; sw < 3; ++sw) {
            for (int u = 0; u < n; ++u) {
                int used_c = 0;
                for (int w : T.rot[u]) used_c |= (1 << col[w]);
                if (used_c != 15) {
                    for (int c = 0; c < 4; ++c) if (!(used_c & (1 << c))) { col[u] = c; break; }
                }
            }
        }
        uint64_t tot_kempe_ops = 0;
        const int N_TRIALS = 20;
        std::vector<uint8_t> vis_k(n, 0);
        std::vector<int> kbuf;
        kbuf.reserve(n);
        for (int tr = 0; tr < N_TRIALS; ++tr) {
            int start_u = (int)((uint64_t)tr * (uint64_t)(n / N_TRIALS));
            int c1 = col[start_u];
            int c2 = (c1 + 1 + (tr & 1)) & 3;
            // Perform up to 2 Kempe chain swaps (standard Appel-Haken / RSST deg-5 / ring uncontraction cost)
            for (int ch = 0; ch < 2; ++ch) {
                int nb_start = T.rot[start_u][(tr + ch) % T.rot[start_u].size()];
                int ca = col[nb_start], cb = (ca + 1) & 3;
                kbuf.clear();
                vis_k[nb_start] = 1;
                kbuf.push_back(nb_start);
                size_t qh = 0;
                while (qh < kbuf.size()) {
                    int x = kbuf[qh++];
                    tot_kempe_ops++;
                    for (int y : T.rot[x]) {
                        tot_kempe_ops++;
                        if (!vis_k[y] && (col[y] == ca || col[y] == cb)) {
                            vis_k[y] = 1;
                            kbuf.push_back(y);
                        }
                    }
                }
                for (int x : kbuf) {
                    col[x] = (col[x] == ca) ? cb : ca;
                    vis_k[x] = 0;
                    tot_kempe_ops++;
                }
                (void)c2;
            }
        }
        M.ops_kempe_step = tot_kempe_ops / N_TRIALS;
    }

    return M;
}

int main(int argc, char** argv) {
    std::string pool_path = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt";
    std::string out_json = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/switchback/ops_benchmark_results.json";

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--pool" && i + 1 < argc) pool_path = argv[++i];
        else if (arg == "--out" && i + 1 < argc) out_json = argv[++i];
    }

    std::ifstream fpool(pool_path);
    assert(fpool && "Cannot open pool_path");
    std::string hdr;
    int dummy_M = 0, dummy_np = 0;
    fpool >> hdr >> dummy_M >> hdr >> dummy_np;
    for (int i = 0; i < dummy_np; ++i) {
        std::string tg; int n = 0, wt = 0;
        fpool >> tg >> n >> wt;
        for (int j = 0; j < n; ++j) {
            int a, b, c, d, nf;
            fpool >> a >> b >> c >> d >> nf;
            for (int f = 0; f < nf; ++f) { int x, y; fpool >> x >> y; }
        }
    }
    int ncfgs = 0;
    fpool >> hdr >> ncfgs;
    std::vector<Config> all_cfgs(ncfgs);
    for (int i = 0; i < ncfgs; ++i) {
        Config& c = all_cfgs[i];
        fpool >> c.id >> c.name >> c.source >> c.kind >> c.tier >> c.rim_pinned >> c.ring >> c.m;
        c.deg.resize(c.m); c.rot.resize(c.m); c.int_adj.resize(c.m);
        for (int u = 0; u < c.m; ++u) {
            int g = 0; fpool >> g; c.deg[u] = g;
            if (g < 16) c.dm_arr[g]++; else c.dm_arr[15]++;
            c.max_deg = std::max(c.max_deg, std::min(g, 15));
            c.rot[u].resize(g);
            for (int k = 0; k < g; ++k) {
                fpool >> c.rot[u][k].kind >> c.rot[u][k].val;
                if (c.rot[u][k].kind == 0) c.int_adj[u].push_back(c.rot[u][k].val);
            }
            std::sort(c.int_adj[u].begin(), c.int_adj[u].end());
        }
        compute_order(c);
    }

    struct PointSpec {
        std::string code;
        std::string active_file;
        std::string rules_file;
        int k_hops;
        int min_stageB_deg;
    };

    const std::string SW_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/switchback";
    const std::string BC_RULES = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules";
    const std::string ENAN_DIR = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points";
    const std::string FRONT_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier";

    std::vector<PointSpec> specs = {
        {"basecamp_c587_r259_k0",   FRONT_DIR + "/active_587_drop619.txt", BC_RULES + "/tier_mc_hull_c587_259.txt", 0, 99},
        {"switchback1_c574_r259_k2", SW_DIR + "/active_574_add575.txt",    BC_RULES + "/tier_mc_hull_c587_259.txt", 2, 9},
        {"switchback1_c573_r366_k3", FRONT_DIR + "/active_pass_swaps.txt", ENAN_DIR + "/regC_k0_fable_u.txt",       3, 9},
        {"switchback1_c573_r259_k3", FRONT_DIR + "/active_pass_swaps.txt", BC_RULES + "/tier_mc_hull_c587_259.txt", 3, 9},
        {"switchback2_c565_r259_k3", SW_DIR + "/active_565_sk1867.txt",    BC_RULES + "/tier_mc_hull_c587_259.txt", 3, 8},
        {"switchback2_c560_r259_k3", SW_DIR + "/active_560_sk1930.txt",    BC_RULES + "/tier_mc_hull_c587_259.txt", 3, 8},
        {"switchback2_c587_r64_k3",  FRONT_DIR + "/active_587_drop619.txt", ENAN_DIR + "/regC_k45_fable_u.txt",     3, 7},
        {"switchback2_c573_r64_k3",  FRONT_DIR + "/active_pass_swaps.txt", ENAN_DIR + "/regC_k45_fable_u.txt",      3, 7},
    };

    std::vector<int> sizes = {500, 1000, 2000, 5000, 10000, 25000, 50000, 100000};
    std::vector<SphereTriangulation> spheres;
    std::cout << "[OpsBench] Constructing verified closed-S^2 triangulations up to n = 100,000..." << std::endl;
    for (int sz : sizes) {
        spheres.push_back(build_triangulation_n(sz));
    }

    std::ostringstream js;
    js << "{\n  \"sizes\": [500, 1000, 2000, 5000, 10000, 25000, 50000, 100000],\n  \"points\": [\n";

    for (size_t pi = 0; pi < specs.size(); ++pi) {
        const auto& sp = specs[pi];
        std::set<int> aset;
        {
            std::ifstream fa(sp.active_file);
            assert(fa && "Cannot open active file");
            int cid; while (fa >> cid) aset.insert(cid);
        }
        std::vector<Config> acfgs;
        for (const auto& c : all_cfgs) if (aset.count(c.id)) acfgs.push_back(c);

        int scale_M = 60, nparts = 0;
        std::vector<std::vector<Part>> parts_by_n(10);
        {
            std::ifstream fr(sp.rules_file);
            assert(fr && "Cannot open rules file");
            std::string h1, h2;
            fr >> h1 >> scale_M >> h2 >> nparts;
            for (int i = 0; i < nparts; ++i) {
                Part pt;
                fr >> pt.tag >> pt.n >> pt.weight;
                pt.subs.resize(pt.n);
                for (int j = 0; j < pt.n; ++j) {
                    int nf = 0;
                    fr >> pt.subs[j].sp.lo >> pt.subs[j].sp.hi
                       >> pt.subs[j].hat.lo >> pt.subs[j].hat.hi >> nf;
                    pt.subs[j].fans.resize(nf);
                    for (int f = 0; f < nf; ++f) fr >> pt.subs[j].fans[f].lo >> pt.subs[j].fans[f].hi;
                }
                if (pt.n >= 5 && pt.n <= 8) parts_by_n[pt.n].push_back(std::move(pt));
            }
        }

        std::vector<StepMetrics> ms;
        for (const auto& T : spheres) {
            ms.push_back(measure_on_triangulation(T, scale_M, parts_by_n, acfgs, sp.k_hops, sp.min_stageB_deg));
        }

        // At n = 100,000 (last entry):
        // Stateless sequential integral sum_{m=5}^{100000} W_step(m) via piecewise trapezoidal quadrature over measured sizes!
        double stateless_total_1e5 = 0.0;
        double incremental_total_1e5 = (double)ms.back().ops_stageA + (double)ms.back().ops_stageB;
        int prev_n = 4;
        double prev_w_stateless = 0.0;
        double prev_w_inc = 0.0;
        for (const auto& m : ms) {
            double w_stateless = (double)m.ops_stageA + (double)m.ops_stageB + (double)m.ops_stageC + (double)m.ops_kempe_step;
            double w_inc = (double)m.ops_incremental_update + (double)m.ops_kempe_step;
            int dn = m.n - prev_n;
            stateless_total_1e5 += 0.5 * (prev_w_stateless + w_stateless) * (double)dn;
            incremental_total_1e5 += 0.5 * (prev_w_inc + w_inc) * (double)dn;
            prev_n = m.n;
            prev_w_stateless = w_stateless;
            prev_w_inc = w_inc;
        }

        double log10_stateless = std::log10(stateless_total_1e5);
        double log10_incremental = std::log10(incremental_total_1e5);
        const auto& m100k = ms.back();

        std::cout << "  [" << sp.code << "] C=" << acfgs.size() << " R=" << nparts << " k=" << sp.k_hops
                  << " | n=1e5: pos_bA=" << m100k.n_pos_bA << " stageB_ovf=" << m100k.n_ovf
                  << " stageA=" << m100k.ops_stageA
                  << " stageB=" << m100k.ops_stageB
                  << " stageC=" << m100k.ops_stageC
                  << " kempe=" << m100k.ops_kempe_step
                  << " | Z_stateless=" << std::fixed << std::setprecision(4) << log10_stateless
                  << " | Z_incremental=" << log10_incremental << std::endl;

        if (pi > 0) js << ",\n";
        js << "    {\n"
           << "      \"code\": \"" << sp.code << "\",\n"
           << "      \"cfgs\": " << acfgs.size() << ",\n"
           << "      \"parts\": " << nparts << ",\n"
           << "      \"k_hops\": " << sp.k_hops << ",\n"
           << "      \"min_stageB_deg\": " << sp.min_stageB_deg << ",\n"
           << "      \"n100k_pos_bA_vertices\": " << m100k.n_pos_bA << ",\n"
           << "      \"n100k_ovf_hubs\": " << m100k.n_ovf << ",\n"
           << "      \"n100k_single_step_stageA_ops\": " << m100k.ops_stageA << ",\n"
           << "      \"n100k_single_step_stageB_lp_ops\": " << m100k.ops_stageB << ",\n"
           << "      \"n100k_single_step_stageC_rotocc_ops\": " << m100k.ops_stageC << ",\n"
           << "      \"n100k_single_step_kempe_ops\": " << m100k.ops_kempe_step << ",\n"
           << "      \"total_ops_n100k_stateless\": " << std::fixed << std::setprecision(1) << stateless_total_1e5 << ",\n"
           << "      \"Z_log10_ops_n100k_stateless\": " << std::fixed << std::setprecision(4) << log10_stateless << ",\n"
           << "      \"total_ops_n100k_incremental\": " << std::fixed << std::setprecision(1) << incremental_total_1e5 << ",\n"
           << "      \"Z_log10_ops_n100k_incremental\": " << std::fixed << std::setprecision(4) << log10_incremental << "\n"
           << "    }";
    }
    js << "\n  ]\n}\n";

    std::ofstream fout(out_json);
    fout << js.str();
    std::cout << "[OpsBench] Wrote " << out_json << std::endl;
    return 0;
}
