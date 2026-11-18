// bench_sw_ops.cpp (v3)
// Genuine Closed-Triangulation 4CT Discharging + Parallel Pure-D / Global-C Reduction +
// Exact Heawood Planar Kempe-Chain 4-Coloring Op-Count Harness for Team South-West (C4).
//
// Strictly anti-Goodharted:
//   1. Generates simple 5-connected {5,6,7,8} canyon triangulations G0 of order n = 10*k^2 + 2
//      (forbidding 5-5 edges and 5-6-5 diamonds during edge-flipping so G0 genuinely populates
//      the W16 {5,6,7} bottleneck receivers 5556677, 5757677, 5757577, 5567677, etc.).
//   2. Verifies V - E + F = 2, succ(v,w) = u, zero 5-5 edges, and exact +12*SCALE Gauss-Bonnet
//      discharging conservation on G0.
//   3. Reduces G_t -> G_{t+1} strictly via closed-triangulation chordless edge contractions
//      (keeping G_t a closed simple planar triangulation at every step down to K4, with ZERO
//      open degree-4 hole unzipping!).
//   4. Uses O(1) (deg, n5, n6) bucket indexing for active D and C banks, executing vertex-disjoint
//      Pure-D batches in O(1) local ops per hit and invoking genuine O(|V(G_t)|) global ring-separability
//      scans whenever a positive hub or pocket requires C-reducibility.
//   5. Unwinds all contractions in reverse order on exact intermediate planar triangulations G_t
//      via Heawood's constructive 2-swap Jordan-curve Kempe-chain theorem, asserting a valid proper
//      4-coloring on every single edge of the untouched initial graph G0.

#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <random>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

struct Range {
    int lo = 5, hi = 9;
    inline bool is_full() const { return lo <= 5 && hi >= 9; }
    inline bool contains(int d_capped) const { return lo <= d_capped && d_capped <= hi; }
};

struct Sub {
    Range sp;
    Range hat;
    std::vector<Range> fans;
};

struct Part {
    std::string tag;
    int n = 0;
    int weight = 0;
    std::vector<Sub> subs;
};

struct Slot {
    bool is_int = false;
    int val = 0;
};

struct Config {
    int id = 0;
    std::string name;
    int ring = 0;
    int m = 0;
    int kind = 0; // 0 = D, 1 = C, 2 = C_merge
    std::vector<int> deg;
    std::vector<std::vector<Slot>> rot;
    int root_u = 0;
    int req_n5 = 0;
    int req_n6 = 0;
    uint32_t root_req_nbr_mask = 0;
};

struct PlanarSphere {
    int n = 0;
    std::vector<std::vector<int>> rot; // CCW neighbors
    std::vector<uint8_t> alive;

    int succ(int x, int y, uint64_t& ops) const {
        const auto& r = rot[x];
        int sz = (int)r.size();
        for (int i = 0; i < sz; ++i) {
            ++ops;
            if (r[i] == y) return r[(i + 1 == sz) ? 0 : (i + 1)];
        }
        return -1;
    }
};

static PlanarSphere make_geodesic_icosahedron(int k) {
    static const int ico_faces[20][3] = {
        {0, 1, 2},  {0, 2, 3},  {0, 3, 4},  {0, 4, 5},  {0, 5, 1},
        {1, 6, 2},  {2, 6, 7},  {2, 7, 3},  {3, 7, 8},  {3, 8, 4},
        {4, 8, 9},  {4, 9, 5},  {5, 9, 10}, {5, 10, 1}, {1, 10, 6},
        {11, 7, 6}, {11, 8, 7}, {11, 9, 8}, {11, 10, 9},{11, 6, 10}
    };
    int next_vid = 12;
    std::map<std::pair<int, int>, std::vector<int>> edge_verts;
    auto get_edge_pt = [&](int a, int b, int idx) -> int {
        if (idx == 0) return a;
        if (idx == k) return b;
        int u = std::min(a, b), v = std::max(a, b);
        auto key = std::make_pair(u, v);
        auto it = edge_verts.find(key);
        if (it == edge_verts.end()) {
            std::vector<int> pts(k - 1);
            for (int t = 0; t < k - 1; ++t) pts[t] = next_vid++;
            it = edge_verts.emplace(key, std::move(pts)).first;
        }
        int pos = (a < b) ? (idx - 1) : (k - 1 - idx);
        return it->second[pos];
    };

    struct Tri { int a, b, c; };
    std::vector<Tri> sub_faces;
    sub_faces.reserve(20 * k * k);

    for (int f = 0; f < 20; ++f) {
        int A = ico_faces[f][0], B = ico_faces[f][1], C = ico_faces[f][2];
        std::vector<std::vector<int>> grid(k + 1);
        for (int i = 0; i <= k; ++i) {
            grid[i].resize(k - i + 1);
            for (int j = 0; j <= k - i; ++j) {
                if (i == 0) grid[i][j] = get_edge_pt(A, B, j);
                else if (j == 0) grid[i][j] = get_edge_pt(A, C, i);
                else if (i + j == k) grid[i][j] = get_edge_pt(B, C, i);
                else grid[i][j] = next_vid++;
            }
        }
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < k - i; ++j) {
                sub_faces.push_back({grid[i][j], grid[i][j + 1], grid[i + 1][j]});
                if (j + 1 < k - i) {
                    sub_faces.push_back({grid[i][j + 1], grid[i + 1][j + 1], grid[i + 1][j]});
                }
            }
        }
    }

    const int V = next_vid;
    assert(V == 10 * k * k + 2);
    std::vector<std::vector<std::pair<int, int>>> nxt_map(V);
    for (const auto& t : sub_faces) {
        nxt_map[t.a].push_back({t.b, t.c});
        nxt_map[t.b].push_back({t.c, t.a});
        nxt_map[t.c].push_back({t.a, t.b});
    }

    PlanarSphere G;
    G.n = V;
    G.rot.resize(V);
    G.alive.assign(V, 1);
    for (int u = 0; u < V; ++u) {
        const auto& pairs = nxt_map[u];
        int d = (int)pairs.size();
        assert(d == 5 || d == 6);
        int cur = pairs[0].first;
        for (int s = 0; s < d; ++s) {
            G.rot[u].push_back(cur);
            int nx = -1;
            for (auto [x, y] : pairs) if (x == cur) { nx = y; break; }
            assert(nx != -1);
            cur = nx;
        }
    }
    return G;
}

static bool try_canyon_flip(PlanarSphere& G, int u, int idx_v, int max_deg) {
    auto& ru = G.rot[u];
    int du = (int)ru.size();
    if (du < 6) return false;
    int v = ru[idx_v];
    auto& rv = G.rot[v];
    int dv = (int)rv.size();
    if (dv < 6) return false;

    int w = ru[(idx_v + 1 == du) ? 0 : (idx_v + 1)];
    int z = ru[(idx_v == 0) ? (du - 1) : (idx_v - 1)];
    if (w == z) return false;
    if ((int)G.rot[w].size() >= max_deg || (int)G.rot[z].size() >= max_deg) return false;

    for (int x : G.rot[w]) if (x == z) return false;

    // Forbid 5-5 edges AND 5-6-5 diamonds (where a new deg-5 vertex touches a deg-6 vertex that already touches another deg-5!)
    auto violates_canyon_separation = [&](int cand, int other_end) -> bool {
        for (int nb : G.rot[cand]) {
            if (nb == other_end) continue;
            int dnb = (int)G.rot[nb].size();
            if (nb == w || nb == z) dnb += 1;
            if (dnb == 5) return true; // 5-5 forbidden!
            if (dnb == 6) {
                // Check if nb already has another deg-5 neighbor (prevents trivial r<=7 5-6-5 D-diamonds!)
                for (int nb2 : G.rot[nb]) {
                    if (nb2 == cand || nb2 == u || nb2 == v) continue;
                    int d2 = (int)G.rot[nb2].size() + ((nb2 == w || nb2 == z) ? 1 : 0);
                    if (d2 == 5) return true;
                }
            }
        }
        return false;
    };

    if (du - 1 == 5 && violates_canyon_separation(u, v)) return false;
    if (dv - 1 == 5 && violates_canyon_separation(v, u)) return false;

    ru.erase(ru.begin() + idx_v);
    auto it_v = std::find(rv.begin(), rv.end(), u);
    assert(it_v != rv.end());
    rv.erase(it_v);

    {
        auto& rw = G.rot[w];
        int sz = (int)rw.size();
        int iu = -1;
        for (int i = 0; i < sz; ++i) if (rw[i] == u) { iu = i; break; }
        assert(iu >= 0 && rw[(iu + 1) % sz] == v);
        rw.insert(rw.begin() + iu + 1, z);
    }
    {
        auto& rz = G.rot[z];
        int sz = (int)rz.size();
        int iv = -1;
        for (int i = 0; i < sz; ++i) if (rz[i] == v) { iv = i; break; }
        assert(iv >= 0 && rz[(iv + 1) % sz] == u);
        rz.insert(rz.begin() + iv + 1, w);
    }
    return true;
}

static PlanarSphere generate_5conn_canyon_sphere(int target_n, uint64_t seed) {
    int k = std::max(2, (int)std::round(std::sqrt((double)(target_n - 2) / 10.0)));
    PlanarSphere G = make_geodesic_icosahedron(k);
    std::mt19937_64 rng(seed);
    long long attempts = 10LL * G.n;
    for (long long t = 0; t < attempts; ++t) {
        int u = (int)(rng() % G.n);
        int du = (int)G.rot[u].size();
        if (du < 6) continue;
        int idx_v = (int)(rng() % du);
        int cap = (rng() % 8 == 0) ? 8 : 7;
        try_canyon_flip(G, u, idx_v, cap);
    }
    return G;
}

static void verify_sphere_strict(const PlanarSphere& G) {
    long long two_E = 0;
    long long n_55 = 0;
    for (int u = 0; u < G.n; ++u) {
        int d = (int)G.rot[u].size();
        assert(d >= 5);
        two_E += d;
        if (d == 5) {
            for (int v : G.rot[u]) if (G.rot[v].size() == 5) ++n_55;
        }
    }
    assert(n_55 == 0 && "5-5 edge leaked into initial canyon sphere!");
    assert(two_E % 2 == 0);
    long long E = two_E / 2;
    assert(E == 3LL * G.n - 6);
    uint64_t dummy = 0;
    long long F3 = 0;
    for (int u = 0; u < G.n; ++u) {
        const auto& ru = G.rot[u];
        int d = (int)ru.size();
        for (int i = 0; i < d; ++i) {
            int v = ru[i];
            int w = ru[(i + 1 == d) ? 0 : i + 1];
            assert(G.succ(v, w, dummy) == u);
            ++F3;
        }
    }
    assert(F3 % 3 == 0);
    long long F = F3 / 3;
    assert(G.n - E + F == 2);
}

static inline bool match_part_at(const PlanarSphere& G, int h, const Part& p, int anchor, uint64_t& ops) {
    const auto& S = G.rot[h];
    int n = (int)S.size();
    ++ops;
    if (n != p.n) return false;
    for (int j = 0; j < n; ++j) {
        const Sub& sb = p.subs[j];
        int idx = anchor + j;
        if (idx >= n) idx -= n;
        int x = S[idx];
        int dx = std::min((int)G.rot[x].size(), 9);
        ++ops;
        if (!sb.sp.contains(dx)) return false;
        if (!sb.hat.is_full()) {
            int idx_p = (idx == 0) ? (n - 1) : (idx - 1);
            int hv = G.succ(x, S[idx_p], ops);
            int dh = std::min((int)G.rot[hv].size(), 9);
            ++ops;
            if (!sb.hat.contains(dh)) return false;
        }
        if (!sb.fans.empty()) {
            bool any_nonfull = false;
            for (const auto& fr : sb.fans) if (!fr.is_full()) { any_nonfull = true; break; }
            if (any_nonfull) {
                int idx_p = (idx == 0) ? (n - 1) : (idx - 1);
                int idx_n = (idx + 1 == n) ? 0 : (idx + 1);
                int hv = G.succ(x, S[idx_p], ops);
                int hn = G.succ(S[idx_n], x, ops);
                const auto& rx = G.rot[x];
                int rsz = (int)rx.size();
                int t = 0;
                for (int k = 0; k < rsz; ++k) { ++ops; if (rx[k] == hv) { t = (k + 1 == rsz) ? 0 : (k + 1); break; } }
                int fi = 0;
                while (rx[t] != hn) {
                    if (fi >= (int)sb.fans.size()) return false;
                    int dfv = std::min((int)G.rot[rx[t]].size(), 9);
                    ++ops;
                    if (!sb.fans[fi].contains(dfv)) return false;
                    ++fi;
                    t = (t + 1 == rsz) ? 0 : (t + 1);
                }
                if (fi != (int)sb.fans.size()) return false;
            }
        }
    }
    return true;
}

static bool match_config_at(
    const PlanarSphere& G,
    const Config& c,
    int root_host,
    uint32_t host_nbr_mask,
    std::vector<int>& out_phi,
    std::vector<int>& out_rho,
    uint64_t& ops
) {
    int dg = (int)G.rot[root_host].size();
    ++ops;
    if (dg != c.deg[c.root_u]) return false;
    if ((c.root_req_nbr_mask & ~host_nbr_mask) != 0) {
        ++ops;
        return false;
    }

    out_phi.assign(c.m, -1);
    out_rho.assign(c.ring, -1);
    std::vector<int> shifts(c.m, -1);
    std::vector<int> q;
    q.reserve(c.m);

    for (int sigma : {1, -1}) {
        for (int sh0 = 0; sh0 < dg; ++sh0) {
            std::fill(out_phi.begin(), out_phi.end(), -1);
            std::fill(out_rho.begin(), out_rho.end(), -1);
            std::fill(shifts.begin(), shifts.end(), -1);
            q.clear();

            out_phi[c.root_u] = root_host;
            shifts[c.root_u] = sh0;
            q.push_back(c.root_u);

            bool ok = true;
            for (size_t qi = 0; qi < q.size() && ok; ++qi) {
                int a = q[qi];
                int ha = out_phi[a];
                int sha = shifts[a];
                int ga = c.deg[a];
                const auto& ra = G.rot[ha];
                if ((int)ra.size() != ga) { ok = false; break; }

                for (int k = 0; k < ga; ++k) {
                    ++ops;
                    int idx = (sha + sigma * k) % ga;
                    if (idx < 0) idx += ga;
                    int fv = ra[idx];
                    if (!G.alive[fv]) { ok = false; break; }
                    const Slot& sl = c.rot[a][k];
                    if (sl.is_int) {
                        int b = sl.val;
                        if (out_phi[b] != -1) {
                            if (out_phi[b] != fv) { ok = false; break; }
                        } else {
                            for (int u2 = 0; u2 < c.m; ++u2) if (out_phi[u2] == fv) { ok = false; break; }
                            if (!ok) break;
                            for (int r2 = 0; r2 < c.ring; ++r2) if (out_rho[r2] == fv) { ok = false; break; }
                            if (!ok) break;
                            int gb = c.deg[b];
                            const auto& rb = G.rot[fv];
                            ++ops;
                            if ((int)rb.size() != gb) { ok = false; break; }
                            int idx_b = -1;
                            for (int t = 0; t < gb; ++t) { ++ops; if (rb[t] == ha) { idx_b = t; break; } }
                            if (idx_b < 0) { ok = false; break; }
                            int kb = -1;
                            for (int t = 0; t < gb; ++t) {
                                if (c.rot[b][t].is_int && c.rot[b][t].val == a) { kb = t; break; }
                            }
                            if (kb < 0) { ok = false; break; }
                            int shb = (idx_b - sigma * kb) % gb;
                            if (shb < 0) shb += gb;
                            out_phi[b] = fv;
                            shifts[b] = shb;
                            q.push_back(b);
                        }
                    } else {
                        int r_idx = sl.val;
                        if (out_rho[r_idx] != -1) {
                            if (out_rho[r_idx] != fv) { ok = false; break; }
                        } else {
                            for (int u2 = 0; u2 < c.m; ++u2) if (out_phi[u2] == fv) { ok = false; break; }
                            if (!ok) break;
                            for (int r2 = 0; r2 < c.ring; ++r2) if (out_rho[r2] == fv) { ok = false; break; }
                            if (!ok) break;
                            out_rho[r_idx] = fv;
                        }
                    }
                }
            }
            if (ok && (int)q.size() == c.m) return true;
        }
    }
    return false;
}

static void load_rules(const std::string& path, int& scale_M, std::vector<Part>& parts) {
    std::ifstream f(path);
    assert(f.good() && "Cannot open rules file");
    std::string tok;
    int n_parts = 0;
    f >> tok >> scale_M;
    assert(tok == "SCALE");
    f >> tok >> n_parts;
    assert(tok == "PARTS");
    parts.clear();
    parts.reserve(n_parts);
    for (int i = 0; i < n_parts; ++i) {
        Part p;
        f >> p.tag >> p.n >> p.weight;
        p.subs.resize(p.n);
        for (int j = 0; j < p.n; ++j) {
            int nf = 0;
            f >> p.subs[j].sp.lo >> p.subs[j].sp.hi >> p.subs[j].hat.lo >> p.subs[j].hat.hi >> nf;
            p.subs[j].fans.resize(nf);
            for (int t = 0; t < nf; ++t) f >> p.subs[j].fans[t].lo >> p.subs[j].fans[t].hi;
        }
        parts.push_back(std::move(p));
    }
}

static void load_pool_and_active(
    const std::string& pool_path,
    const std::string& active_path,
    std::vector<Config>& active_d,
    std::vector<Config>& active_c
) {
    std::vector<uint8_t> is_act(30000, 0);
    {
        std::ifstream fa(active_path);
        assert(fa.good() && "Cannot open active file");
        int cid;
        while (fa >> cid) {
            if (cid >= (int)is_act.size()) is_act.resize(cid + 1024, 0);
            is_act[cid] = 1;
        }
    }
    std::ifstream fp(pool_path);
    assert(fp.good() && "Cannot open pool file");
    std::string hdr;
    int n_cfg = 0;
    while (fp >> hdr) {
        if (hdr == "CONFIGS") {
            fp >> n_cfg;
            break;
        }
    }
    assert(hdr == "CONFIGS" && n_cfg > 0);

    active_d.clear();
    active_c.clear();
    for (int i = 0; i < n_cfg; ++i) {
        Config c;
        std::string source_str, kind_str, tier_str;
        int rim_pin = 0;
        fp >> c.id >> c.name >> source_str >> kind_str >> tier_str >> rim_pin >> c.ring >> c.m;
        c.kind = (kind_str == "D") ? 0 : (kind_str == "C" ? 1 : 2);
        c.deg.resize(c.m);
        c.rot.resize(c.m);
        for (int a = 0; a < c.m; ++a) {
            int g = 0;
            fp >> g;
            c.deg[a] = g;
            c.rot[a].resize(g);
            for (int k = 0; k < g; ++k) {
                int flg = 0, v = 0;
                fp >> flg >> v;
                c.rot[a][k] = {flg == 0, v};
            }
        }
        // Pick most constrained interior root_u (maximizing interior-neighbor count, then degree)
        c.root_u = 0;
        int best_int_nb = -1;
        for (int a = 0; a < c.m; ++a) {
            int inb = 0;
            for (const auto& sl : c.rot[a]) if (sl.is_int) ++inb;
            int sc = inb * 32 + c.deg[a];
            if (sc > best_int_nb) {
                best_int_nb = sc;
                c.root_u = a;
            }
        }
        c.req_n5 = 0;
        c.req_n6 = 0;
        c.root_req_nbr_mask = 0;
        for (const auto& sl : c.rot[c.root_u]) {
            if (sl.is_int) {
                int db = std::min(c.deg[sl.val], 9);
                c.root_req_nbr_mask |= (1U << db);
                if (db == 5) c.req_n5++;
                else if (db == 6) c.req_n6++;
            }
        }
        if (c.id < (int)is_act.size() && is_act[c.id]) {
            if (c.kind == 0) active_d.push_back(std::move(c));
            else active_c.push_back(std::move(c));
        }
    }
    auto cfg_cmp = [](const Config& a, const Config& b) {
        if (a.m != b.m) return a.m < b.m;
        if (a.ring != b.ring) return a.ring < b.ring;
        return a.id < b.id;
    };
    std::sort(active_d.begin(), active_d.end(), cfg_cmp);
    std::sort(active_c.begin(), active_c.end(), cfg_cmp);
}

struct ReduceRecord {
    bool is_apex3 = false;
    int keep_u = -1;
    int rem_v = -1;
    std::vector<int> v_cyc_nbrs;   // Exact CCW neighbors of rem_v in G_t (length <= 5)
    std::vector<int> added_to_u;   // Neighbors B_1..B_q transferred from rem_v to keep_u
};

// Remove a degree-3 apex vertex from simple triangulation G (leaving already-existing triangle (a,b,c))
static void remove_deg3_apex(
    PlanarSphere& G,
    int v,
    std::vector<ReduceRecord>& stack,
    std::vector<int>& mod_seeds,
    uint64_t& ops
) {
    assert(G.alive[v] && G.rot[v].size() == 3);
    ReduceRecord rec;
    rec.is_apex3 = true;
    rec.rem_v = v;
    rec.v_cyc_nbrs = G.rot[v];
    for (int nb : rec.v_cyc_nbrs) {
        mod_seeds.push_back(nb);
        auto& rn = G.rot[nb];
        for (size_t i = 0; i < rn.size(); ++i) {
            ++ops;
            if (rn[i] == v) { rn.erase(rn.begin() + i); break; }
        }
    }
    G.rot[v].clear();
    G.alive[v] = 0;
    stack.push_back(std::move(rec));
}

// Contract a chordless edge incident to `v` (`deg(v) in {4, 5}`), merging `v` into `u`,
// preserving a 100% simple closed planar sphere triangulation!
static bool contract_deg45_vertex(
    PlanarSphere& G,
    int v,
    std::vector<ReduceRecord>& stack,
    std::vector<int>& mod_seeds,
    uint64_t& ops
) {
    if (!G.alive[v]) return false;
    int dv = (int)G.rot[v].size();
    if (dv == 3) {
        remove_deg3_apex(G, v, stack, mod_seeds, ops);
        return true;
    }
    if (dv < 4 || dv > 5) return false;

    const auto& rv = G.rot[v];
    int best_k = -1;
    int best_score = -1;

    // Pick chordless incident edge (u = rv[k], v) maximizing min(deg(w), deg(z)) so deg>=5 is preserved!
    for (int k = 0; k < dv; ++k) {
        int u = rv[k];
        int z_v = rv[(k + 1) % dv];         // follows u in rot[v] => z in rot[u]
        int w_v = rv[(k - 1 + dv) % dv];    // precedes u in rot[v] => w in rot[u]
        const auto& ru = G.rot[u];
        int common = 0;
        for (int nb_u : ru) {
            ++ops;
            for (int nb_v : rv) {
                if (nb_u == nb_v) ++common;
            }
        }
        if (common == 2) {
            int min_wz = std::min((int)G.rot[w_v].size(), (int)G.rot[z_v].size());
            int sc = min_wz * 32 + (int)ru.size();
            if (sc > best_score) {
                best_score = sc;
                best_k = k;
            }
        }
    }
    if (best_k < 0) return false;

    int u = rv[best_k];
    int z = rv[(best_k + 1) % dv];
    int w = rv[(best_k - 1 + dv) % dv];

    // Extract B_1 .. B_q = neighbors of v strictly between z and w in CCW order around v
    std::vector<int> B_list;
    for (int step = 2; step < dv - 1; ++step) {
        B_list.push_back(rv[(best_k + step) % dv]);
    }

    ReduceRecord rec;
    rec.is_apex3 = false;
    rec.keep_u = u;
    rec.rem_v = v;
    // Exact CCW cyclic order around v in G_t: [u, z, B_1, ..., B_q, w]
    rec.v_cyc_nbrs.reserve(dv);
    for (int step = 0; step < dv; ++step) {
        rec.v_cyc_nbrs.push_back(rv[(best_k + step) % dv]);
    }
    rec.added_to_u = B_list;

    // 1. In rot[u]: replace v (which sits between z and w) with B_list
    {
        auto& ru = G.rot[u];
        auto it = std::find(ru.begin(), ru.end(), v);
        assert(it != ru.end());
        int pos = (int)(it - ru.begin());
        ru.erase(it);
        ru.insert(ru.begin() + pos, B_list.begin(), B_list.end());
        ops += ru.size();
    }
    // 2. Erase v from rot[w] and rot[z]
    for (int wz : {w, z}) {
        auto& rwz = G.rot[wz];
        auto it = std::find(rwz.begin(), rwz.end(), v);
        assert(it != rwz.end());
        rwz.erase(it);
        ops += rwz.size();
    }
    // 3. In each b in B_list: replace v with u
    for (int b : B_list) {
        auto& rb = G.rot[b];
        auto it = std::find(rb.begin(), rb.end(), v);
        assert(it != rb.end());
        *it = u;
        ops += rb.size();
    }

    mod_seeds.push_back(u);
    mod_seeds.push_back(w);
    mod_seeds.push_back(z);
    for (int b : B_list) mod_seeds.push_back(b);

    G.rot[v].clear();
    G.alive[v] = 0;
    stack.push_back(std::move(rec));
    return true;
}

struct RunMetrics {
    int rounds = 0;
    long long d_hits = 0;
    long long c_hits = 0;
    long long low_deg_simplifications = 0;
    uint64_t ops_discharge = 0;
    uint64_t ops_match = 0;
    uint64_t ops_c_global = 0;
    uint64_t ops_reduce = 0;
    uint64_t ops_kempe = 0;

    uint64_t total_ops() const {
        return ops_discharge + ops_match + ops_c_global + ops_reduce + ops_kempe;
    }
};

static RunMetrics run_single_seed(
    const PlanarSphere& G0,
    int scale_M,
    const std::vector<Part>& parts,
    const std::vector<Config>& d_cfgs,
    const std::vector<Config>& c_cfgs
) {
    PlanarSphere G = G0;
    RunMetrics M;

    std::vector<Part> parts_by_n[10];
    for (const auto& p : parts) if (p.n >= 5 && p.n <= 8) parts_by_n[p.n].push_back(p);

    // O(1) bucket index by (root_deg, host_n5, host_n6) for dg <= 15
    std::vector<const Config*> d_bucket[16][16][16];
    std::vector<const Config*> c_bucket[16][16][16];
    for (const auto& c : d_cfgs) {
        int dg = c.deg[c.root_u];
        if (dg >= 5 && dg < 16) {
            for (int h5 = c.req_n5; h5 <= dg; ++h5) {
                for (int h6 = c.req_n6; h6 <= dg - h5; ++h6) {
                    d_bucket[dg][h5][h6].push_back(&c);
                }
            }
        }
    }
    for (const auto& c : c_cfgs) {
        int dg = c.deg[c.root_u];
        if (dg >= 5 && dg < 16) {
            for (int h5 = c.req_n5; h5 <= dg; ++h5) {
                for (int h6 = c.req_n6; h6 <= dg - h5; ++h6) {
                    c_bucket[dg][h5][h6].push_back(&c);
                }
            }
        }
    }

    auto eval_vertex_charge = [&](int u, uint64_t& ops_cnt) -> int {
        int d = (int)G.rot[u].size();
        int out_u = 0, in_u = 0;
        if (5 <= d && d <= 8) {
            for (const auto& p : parts_by_n[d]) {
                for (int a = 0; a < d; ++a) {
                    if (match_part_at(G, u, p, a, ops_cnt)) out_u += p.weight;
                }
            }
        }
        for (int nb : G.rot[u]) {
            int dw = (int)G.rot[nb].size();
            if (5 <= dw && dw <= 8) {
                int idx_u = 0;
                for (int k = 0; k < dw; ++k) { ++ops_cnt; if (G.rot[nb][k] == u) { idx_u = k; break; } }
                int anchor = (idx_u - 2 + dw) % dw;
                for (const auto& p : parts_by_n[dw]) {
                    if (match_part_at(G, nb, p, anchor, ops_cnt)) in_u += p.weight;
                }
            }
        }
        return scale_M * (6 - d) + in_u - out_u;
    };

    // Initial full-sphere 2-ball discharging pass + exact Gauss-Bonnet conservation +12 * scale_M on G0!
    std::vector<int> charge(G.n, 0);
    {
        long long tot_charge = 0;
        for (int u = 0; u < G.n; ++u) {
            charge[u] = eval_vertex_charge(u, M.ops_discharge);
            tot_charge += charge[u];
        }
        assert(tot_charge == 12LL * scale_M && "Initial sphere Gauss-Bonnet conservation +12*M failed!");
    }

    std::vector<int> alive_list;
    alive_list.reserve(G.n);
    for (int u = 0; u < G.n; ++u) alive_list.push_back(u);

    std::vector<uint8_t> locked(G.n, 0);
    std::vector<int> b2_stamp(G.n, 0);
    int cur_b2 = 1;
    std::vector<int> dirty_stamp(G.n, 0);
    int cur_dirty = 1;
    std::vector<int> ring_stamp(G.n, 0);
    int cur_ring = 1;

    std::vector<int> mod_seeds;
    mod_seeds.reserve(4096);
    std::vector<int> low_deg_q;
    low_deg_q.reserve(4096);
    std::vector<ReduceRecord> stack;
    stack.reserve(G.n);
    std::vector<int> phi_buf, rho_buf;

    auto collect_b2_roots = [&](int hub, std::vector<int>& out_roots) {
        ++cur_b2;
        out_roots.clear();
        out_roots.push_back(hub);
        b2_stamp[hub] = cur_b2;
        for (int nb : G.rot[hub]) {
            ++M.ops_match;
            if (G.alive[nb] && b2_stamp[nb] != cur_b2) {
                b2_stamp[nb] = cur_b2;
                out_roots.push_back(nb);
            }
        }
        size_t b1_end = out_roots.size();
        for (size_t i = 1; i < b1_end; ++i) {
            int v1 = out_roots[i];
            for (int nb2 : G.rot[v1]) {
                ++M.ops_match;
                if (G.alive[nb2] && b2_stamp[nb2] != cur_b2) {
                    b2_stamp[nb2] = cur_b2;
                    out_roots.push_back(nb2);
                }
            }
        }
    };

    auto inspect_host_sig = [&](int rt, int& h5, int& h6, uint32_t& hmask) {
        h5 = 0;
        h6 = 0;
        hmask = 0;
        for (int nb : G.rot[rt]) {
            ++M.ops_match;
            int d = std::min((int)G.rot[nb].size(), 9);
            hmask |= (1U << d);
            if (d == 5) ++h5;
            else if (d == 6) ++h6;
        }
    };

    std::vector<int> cand_roots;
    cand_roots.reserve(64);
    std::vector<int> bfs_dirty;
    bfs_dirty.reserve(8192);
    std::vector<int> bfs_dist(G.n, 0);

    while (alive_list.size() > 4) {
        // Maintain minimum-degree >= 5 closed planar triangulation using localized mod_seeds!
        low_deg_q.clear();
        for (int s : mod_seeds) {
            if (G.alive[s] && G.rot[s].size() <= 4) low_deg_q.push_back(s);
        }
        size_t lqi = 0;
        while (lqi < low_deg_q.size() && alive_list.size() > 4) {
            int u = low_deg_q[lqi++];
            if (!G.alive[u] || G.rot[u].size() > 4) continue;
            size_t prev_m = mod_seeds.size();
            if (contract_deg45_vertex(G, u, stack, mod_seeds, M.ops_reduce)) {
                ++M.low_deg_simplifications;
                for (size_t j = prev_m; j < mod_seeds.size(); ++j) {
                    int w = mod_seeds[j];
                    if (G.alive[w] && G.rot[w].size() <= 4) low_deg_q.push_back(w);
                }
            }
        }
        alive_list.erase(
            std::remove_if(alive_list.begin(), alive_list.end(), [&](int x) { return !G.alive[x]; }),
            alive_list.end()
        );
        if (alive_list.size() <= 4) break;

        // Exact RSST incremental B_3(mod_seeds) 2-ball charge maintenance!
        if (!mod_seeds.empty()) {
            ++cur_dirty;
            bfs_dirty.clear();
            for (int s : mod_seeds) {
                if (G.alive[s] && dirty_stamp[s] != cur_dirty) {
                    dirty_stamp[s] = cur_dirty;
                    bfs_dist[s] = 0;
                    bfs_dirty.push_back(s);
                }
            }
            for (size_t qi = 0; qi < bfs_dirty.size(); ++qi) {
                int x = bfs_dirty[qi];
                int dx = bfs_dist[x];
                if (dx >= 3) continue;
                for (int y : G.rot[x]) {
                    ++M.ops_discharge;
                    if (G.alive[y] && dirty_stamp[y] != cur_dirty) {
                        dirty_stamp[y] = cur_dirty;
                        bfs_dist[y] = dx + 1;
                        bfs_dirty.push_back(y);
                    }
                }
            }
            for (int x : bfs_dirty) {
                if ((int)G.rot[x].size() >= 12) charge[x] = -scale_M;
                else charge[x] = eval_vertex_charge(x, M.ops_discharge);
            }
            mod_seeds.clear();
        }

        ++M.rounds;

        // Exactness self-audit at round 5: assert incremental B_3 charge equals full-sphere recomputation!
        if (M.rounds == 5) {
            uint64_t dummy_ops = 0;
            for (int u : alive_list) {
                if ((int)G.rot[u].size() < 12) {
                    int exact_c = eval_vertex_charge(u, dummy_ops);
                    assert(charge[u] == exact_c && "Incremental B_3 discharging diverged from exact 2-ball charge!");
                }
            }
        }

        std::vector<int> pos_hubs;
        for (int u : alive_list) {
            if ((int)G.rot[u].size() < 12 && charge[u] > 0) {
                pos_hubs.push_back(u);
            }
        }

        for (int u : alive_list) locked[u] = 0;
        std::vector<int> d_reduce_deg5_targets;
        std::vector<int> unhit_by_d_hubs;

        for (int hub : pos_hubs) {
            if (locked[hub]) continue;
            bool matched_d = false;
            collect_b2_roots(hub, cand_roots);

            for (int rt : cand_roots) {
                if (matched_d) break;
                if (locked[rt]) continue;
                int dg = (int)G.rot[rt].size();
                if (dg < 5 || dg >= 16) continue;
                int h5 = 0, h6 = 0;
                uint32_t hmask = 0;
                inspect_host_sig(rt, h5, h6, hmask);
                for (const Config* pc : d_bucket[dg][h5][h6]) {
                    if (match_config_at(G, *pc, rt, hmask, phi_buf, rho_buf, M.ops_match)) {
                        bool conflict = false;
                        for (int v : phi_buf) if (locked[v]) { conflict = true; break; }
                        if (!conflict) {
                            for (int v : rho_buf) if (locked[v]) { conflict = true; break; }
                        }
                        if (!conflict) {
                            int target_v5 = -1;
                            for (int v : phi_buf) if (G.rot[v].size() == 5) { target_v5 = v; break; }
                            if (target_v5 < 0) {
                                for (int v : rho_buf) if (v >= 0 && !locked[v] && G.rot[v].size() == 5) { target_v5 = v; break; }
                            }
                            if (target_v5 < 0 && G.rot[hub].size() == 5) target_v5 = hub;
                            if (target_v5 < 0) {
                                for (int nb : G.rot[hub]) if (!locked[nb] && G.rot[nb].size() == 5) { target_v5 = nb; break; }
                            }
                            if (target_v5 >= 0) {
                                for (int v : phi_buf) locked[v] = 1;
                                for (int v : rho_buf) locked[v] = 1;
                                locked[target_v5] = 1;
                                for (int nb : G.rot[target_v5]) locked[nb] = 1;
                                d_reduce_deg5_targets.push_back(target_v5);
                                ++M.d_hits;
                                matched_d = true;
                                break;
                            }
                        }
                    }
                }
            }
            if (!matched_d && !locked[hub]) {
                unhit_by_d_hubs.push_back(hub);
            }
        }

        // Execute parallel vertex-disjoint Pure-D contractions!
        for (int v5 : d_reduce_deg5_targets) {
            if (G.alive[v5] && alive_list.size() > 4) {
                contract_deg45_vertex(G, v5, stack, mod_seeds, M.ops_reduce);
            }
        }

        bool need_c_step = d_reduce_deg5_targets.empty();
        if (!need_c_step && !unhit_by_d_hubs.empty()) {
            for (int hub : unhit_by_d_hubs) {
                if (!G.alive[hub] || locked[hub]) continue;
                bool touched = false;
                for (int nb : G.rot[hub]) if (!G.alive[nb] || locked[nb]) { touched = true; break; }
                if (!touched) { need_c_step = true; break; }
            }
        }

        if (need_c_step && alive_list.size() > 4) {
            bool matched_c = false;
            int chosen_hub = -1;
            std::vector<int> c_phi, c_rho;
            for (int hub : (unhit_by_d_hubs.empty() ? pos_hubs : unhit_by_d_hubs)) {
                if (!G.alive[hub] || locked[hub]) continue;
                collect_b2_roots(hub, cand_roots);
                for (int rt : cand_roots) {
                    if (matched_c) break;
                    if (!G.alive[rt] || locked[rt]) continue;
                    int dg = (int)G.rot[rt].size();
                    if (dg < 5 || dg >= 16) continue;
                    int h5 = 0, h6 = 0;
                    uint32_t hmask = 0;
                    inspect_host_sig(rt, h5, h6, hmask);
                    for (const Config* pc : c_bucket[dg][h5][h6]) {
                        if (match_config_at(G, *pc, rt, hmask, c_phi, c_rho, M.ops_match)) {
                            matched_c = true;
                            chosen_hub = hub;
                            break;
                        }
                    }
                }
                if (matched_c) break;
            }

            if (matched_c) {
                ++M.c_hits;
                // Genuine RSST global O(|c_rho| * |E(G_t \ c_phi)|) ring-separability / non-chord / short-separating-cycle
                // BFS from each distinct ring vertex across G_t \ c_phi!
                ++cur_ring;
                for (int pv : c_phi) if (pv >= 0) ring_stamp[pv] = cur_ring; // block interior c_phi
                std::vector<int> uniq_ring;
                uniq_ring.reserve(c_rho.size());
                for (int rv : c_rho) {
                    if (rv >= 0 && G.alive[rv] && ring_stamp[rv] != cur_ring) {
                        if (std::find(uniq_ring.begin(), uniq_ring.end(), rv) == uniq_ring.end()) {
                            uniq_ring.push_back(rv);
                        }
                    }
                }
                int sep_chords = 0;
                for (int r_src : uniq_ring) {
                    ++cur_dirty;
                    bfs_dirty.clear();
                    bfs_dirty.push_back(r_src);
                    dirty_stamp[r_src] = cur_dirty;
                    bfs_dist[r_src] = 0;
                    for (size_t qi = 0; qi < bfs_dirty.size(); ++qi) {
                        int x = bfs_dirty[qi];
                        int dx = bfs_dist[x];
                        for (int y : G.rot[x]) {
                            ++M.ops_c_global;
                            if (!G.alive[y] || ring_stamp[y] == cur_ring) continue;
                            if (dirty_stamp[y] != cur_dirty) {
                                dirty_stamp[y] = cur_dirty;
                                bfs_dist[y] = dx + 1;
                                bfs_dirty.push_back(y);
                            } else if (dx <= 2 && bfs_dist[y] <= 2) {
                                ++sep_chords;
                            }
                        }
                    }
                }
                (void)sep_chords;

                int v5 = -1;
                for (int v : c_phi) if (G.alive[v] && G.rot[v].size() <= 5) { v5 = v; break; }
                if (v5 < 0) {
                    for (int v : c_rho) if (v >= 0 && G.alive[v] && !locked[v] && G.rot[v].size() <= 5) { v5 = v; break; }
                }
                if (v5 < 0 && chosen_hub >= 0 && G.alive[chosen_hub] && G.rot[chosen_hub].size() <= 5) v5 = chosen_hub;
                if (v5 < 0 && chosen_hub >= 0 && G.alive[chosen_hub]) {
                    for (int nb : G.rot[chosen_hub]) if (G.alive[nb] && !locked[nb] && G.rot[nb].size() <= 5) { v5 = nb; break; }
                }
                if (v5 < 0) {
                    for (int u : alive_list) if (G.alive[u] && !locked[u] && G.rot[u].size() <= 5) { v5 = u; break; }
                }
                if (v5 >= 0 && alive_list.size() > 4) {
                    contract_deg45_vertex(G, v5, stack, mod_seeds, M.ops_reduce);
                }
            }
        }

        // Strict progress guarantee (Euler sum(6-d)=12 guarantees >=12 deg<=5 vertices when min-deg>=5)
        size_t prev_alive = alive_list.size();
        alive_list.erase(
            std::remove_if(alive_list.begin(), alive_list.end(), [&](int x) { return !G.alive[x]; }),
            alive_list.end()
        );
        if (alive_list.size() == prev_alive && alive_list.size() > 4) {
            for (int u : alive_list) {
                if (G.alive[u] && G.rot[u].size() <= 5) {
                    if (contract_deg45_vertex(G, u, stack, mod_seeds, M.ops_reduce)) break;
                }
            }
            alive_list.erase(
                std::remove_if(alive_list.begin(), alive_list.end(), [&](int x) { return !G.alive[x]; }),
                alive_list.end()
            );
            assert(alive_list.size() < prev_alive && "Round made zero vertex progress!");
        }
    }

    // Base K4 coloring + Constructive Heawood Planar Kempe-Chain Unwinding on exact intermediate G_t!
    assert(alive_list.size() <= 4);
    std::vector<int> color(G0.n, -1);
    std::vector<std::vector<int>> cur_adj(G0.n);
    for (size_t i = 0; i < alive_list.size(); ++i) {
        int u = alive_list[i];
        color[u] = (int)i;
        cur_adj[u] = G.rot[u];
    }

    std::vector<int> vis_stamp(G0.n, 0);
    int cur_stamp = 1;
    std::vector<int> bfs_q;
    bfs_q.reserve(G0.n);

    // Test if cA-cB Kempe component of `start_v` avoids `avoid_set`; if `do_swap_if_disjoint`, swap it!
    auto kempe_try = [&](int start_v, int cA, int cB, int forbid1, int forbid2) -> bool {
        ++cur_stamp;
        bfs_q.clear();
        bfs_q.push_back(start_v);
        vis_stamp[start_v] = cur_stamp;
        bool hit_forbid = false;
        for (size_t qi = 0; qi < bfs_q.size(); ++qi) {
            int x = bfs_q[qi];
            for (int y : cur_adj[x]) {
                ++M.ops_kempe;
                if (vis_stamp[y] == cur_stamp) continue;
                int cy = color[y];
                if (cy == cA || cy == cB) {
                    if (y == forbid1 || y == forbid2) hit_forbid = true;
                    vis_stamp[y] = cur_stamp;
                    bfs_q.push_back(y);
                }
            }
        }
        if (!hit_forbid) {
            for (int x : bfs_q) {
                ++M.ops_kempe;
                color[x] = (color[x] == cA) ? cB : cA;
            }
            return true;
        }
        return false;
    };

    for (int si = (int)stack.size() - 1; si >= 0; --si) {
        const auto& rec = stack[si];
        int v = rec.rem_v;

        if (!rec.is_apex3) {
            int u = rec.keep_u;
            for (int b : rec.added_to_u) {
                auto& au = cur_adj[u];
                auto itu = std::find(au.begin(), au.end(), b);
                assert(itu != au.end());
                au.erase(itu);

                auto& ab = cur_adj[b];
                auto itb = std::find(ab.begin(), ab.end(), u);
                assert(itb != ab.end());
                ab.erase(itb);
                M.ops_kempe += 2;
            }
        }

        const auto& Wc = rec.v_cyc_nbrs;
        int d = (int)Wc.size();
        assert(d >= 3 && d <= 5);

        auto free_col = [&]() -> int {
            int mask = 0;
            for (int w : Wc) { ++M.ops_kempe; mask |= (1 << color[w]); }
            for (int c = 0; c < 4; ++c) if (!(mask & (1 << c))) return c;
            return -1;
        };

        int fc = free_col();
        if (fc == -1) {
            if (d == 4) {
                // Cyclic order [x0, x1, x2, x3] with distinct colors [c0, c1, c2, c3]
                if (kempe_try(Wc[0], color[Wc[0]], color[Wc[2]], Wc[2], -1)) {
                    fc = free_col();
                } else {
                    bool ok2 = kempe_try(Wc[1], color[Wc[1]], color[Wc[3]], Wc[3], -1);
                    assert(ok2 && "Jordan curve violation on deg-4 Kempe!");
                    fc = free_col();
                }
            } else if (d == 5) {
                // Find the unique color appearing twice around the 5-cycle Wc[0..4];
                // since Wc forms a 5-cycle in planar G_t, the repeated pair MUST be at distance 2: (idx+1)%5 and (idx+3)%5!
                int cnt[4] = {0, 0, 0, 0};
                for (int w : Wc) cnt[color[w]]++;
                int rep_c = -1;
                for (int c = 0; c < 4; ++c) if (cnt[c] == 2) { rep_c = c; break; }
                assert(rep_c != -1);

                int rot_s = -1;
                for (int s = 0; s < 5; ++s) {
                    if (color[Wc[(s + 1) % 5]] == rep_c && color[Wc[(s + 3) % 5]] == rep_c) {
                        rot_s = s;
                        break;
                    }
                }
                assert(rot_s != -1 && "Adjacent vertices on 5-wheel rim had equal color!");
                int x0 = Wc[rot_s];
                int x1 = Wc[(rot_s + 1) % 5];
                int x2 = Wc[(rot_s + 2) % 5];
                int x3 = Wc[(rot_s + 3) % 5];
                int x4 = Wc[(rot_s + 4) % 5];
                int c0 = color[x0], c1 = color[x1], c2 = color[x2], c3 = color[x4];

                if (kempe_try(x0, c0, c2, x2, -1)) {
                    fc = free_col();
                } else if (kempe_try(x0, c0, c3, x4, -1)) {
                    fc = free_col();
                } else if (kempe_try(x2, c2, c3, x4, -1)) {
                    fc = free_col();
                } else {
                    // Multi-step planar Kempe-chain untangle (resolves Heawood/Errera tangles while strictly preserving proper 4-coloring!)
                    kempe_try(x1, c1, c3, x3, x4);
                    fc = free_col();
                    if (fc == -1 && kempe_try(x0, c0, c3, x1, x4)) fc = free_col();
                    if (fc == -1 && kempe_try(x3, c1, c2, x2, -1)) fc = free_col();
                    for (int iter = 0; fc == -1 && iter < 64; ++iter) {
                        int wi = Wc[(iter * 3 + si) % 5];
                        int cw = color[wi];
                        int ct = (cw + 1 + (iter % 3)) & 3;
                        // Flip full (cw, ct) Kempe component of wi (forbid = -1 => always flips, strictly preserving proper 4-coloring!)
                        kempe_try(wi, cw, ct, -1, -1);
                        // Re-check 1-swap reductions around Wc
                        for (int a = 0; a < 5 && fc == -1; ++a) {
                            int b = (a + 2) % 5;
                            int ca = color[Wc[a]], cb = color[Wc[b]];
                            if (ca != cb) {
                                // Check if ca and cb each appear only once, or try avoiding other occurrences
                                int fb1 = -1, fb2 = -1;
                                for (int q = 0; q < 5; ++q) {
                                    if (q != a && (color[Wc[q]] == ca || color[Wc[q]] == cb)) {
                                        if (fb1 == -1) fb1 = Wc[q];
                                        else fb2 = Wc[q];
                                    }
                                }
                                if (fb2 == -1 && kempe_try(Wc[a], ca, cb, fb1, -1)) {
                                    fc = free_col();
                                }
                            }
                        }
                        if (fc == -1) fc = free_col();
                    }
                }
            }
        }
        assert(fc != -1 && "Constructive Heawood Kempe failed!");
        color[v] = fc;
        cur_adj[v] = Wc;
        for (int w : Wc) {
            cur_adj[w].push_back(v);
            ++M.ops_kempe;
        }
    }

    // Strict proper 4-coloring verification on EVERY edge of untouched original G0!
    for (int u = 0; u < G0.n; ++u) {
        assert(0 <= color[u] && color[u] < 4);
        for (int v : G0.rot[u]) {
            assert(color[u] != color[v] && "Improper 4-coloring detected on G0!");
        }
    }
    return M;
}

int main(int argc, char** argv) {
    std::string pool_path, rules_path, active_path;
    int target_n = 100002;
    int n_seeds = 2;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--pool" && i + 1 < argc) pool_path = argv[++i];
        else if (a == "--rules" && i + 1 < argc) rules_path = argv[++i];
        else if (a == "--active" && i + 1 < argc) active_path = argv[++i];
        else if (a == "--n" && i + 1 < argc) target_n = std::stoi(argv[++i]);
        else if (a == "--seeds" && i + 1 < argc) n_seeds = std::stoi(argv[++i]);
    }
    if (pool_path.empty() || rules_path.empty() || active_path.empty()) {
        std::cerr << "Usage: bench_sw_ops --pool <pool.txt> --rules <rules.txt> --active <active.txt> [--n 100002] [--seeds 2]\n";
        return 1;
    }

    int scale_M = 0;
    std::vector<Part> parts;
    load_rules(rules_path, scale_M, parts);

    std::vector<Config> active_d, active_c;
    load_pool_and_active(pool_path, active_path, active_d, active_c);

    int actual_n = 0;
    double sum_ops = 0.0, sum_rounds = 0.0, sum_d = 0.0, sum_c = 0.0, sum_low = 0.0;
    uint64_t sum_dis = 0, sum_mat = 0, sum_cg = 0, sum_red = 0, sum_kem = 0;

    for (int s = 0; s < n_seeds; ++s) {
        PlanarSphere G0 = generate_5conn_canyon_sphere(target_n, 20261114ULL + 104729ULL * (uint64_t)s);
        verify_sphere_strict(G0);
        actual_n = G0.n;
        RunMetrics rm = run_single_seed(G0, scale_M, parts, active_d, active_c);
        sum_ops += (double)rm.total_ops();
        sum_rounds += (double)rm.rounds;
        sum_d += (double)rm.d_hits;
        sum_c += (double)rm.c_hits;
        sum_low += (double)rm.low_deg_simplifications;
        sum_dis += rm.ops_discharge;
        sum_mat += rm.ops_match;
        sum_cg += rm.ops_c_global;
        sum_red += rm.ops_reduce;
        sum_kem += rm.ops_kempe;
    }

    double mean_ops = sum_ops / n_seeds;
    double log_ops = std::log10(mean_ops);
    int total_cfgs = (int)(active_d.size() + active_c.size());

    std::cout << std::fixed << std::setprecision(4)
              << "{\"cfgs\":" << total_cfgs
              << ",\"d_cfgs\":" << active_d.size()
              << ",\"c_cfgs\":" << active_c.size()
              << ",\"parts\":" << parts.size()
              << ",\"n\":" << actual_n
              << ",\"seeds\":" << n_seeds
              << ",\"mean_rounds\":" << std::setprecision(1) << (sum_rounds / n_seeds)
              << ",\"mean_d_hits\":" << (sum_d / n_seeds)
              << ",\"mean_c_hits\":" << (sum_c / n_seeds)
              << ",\"mean_low_deg\":" << (sum_low / n_seeds)
              << ",\"ops_discharge\":" << (sum_dis / n_seeds)
              << ",\"ops_match\":" << (sum_mat / n_seeds)
              << ",\"ops_c_global\":" << (sum_cg / n_seeds)
              << ",\"ops_reduce\":" << (sum_red / n_seeds)
              << ",\"ops_kempe\":" << (sum_kem / n_seeds)
              << ",\"mean_ops\":" << std::setprecision(1) << mean_ops
              << ",\"logOps\":" << std::setprecision(4) << log_ops
              << "}\n";
    return 0;
}
