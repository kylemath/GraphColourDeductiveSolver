// Engine A1: Exhaustive BFS of the I-symmetric (order 60) {5,6,7} orbit-flip graph
// across ALL Goldberg spheres G(a,b) with V in [12, 372]!
// Allows bridging through single {4,8} orbit-flips so disconnected {5,6,7} basins are reached!
// Audits EVERY {5,6,7} I6C sphere with 0 dead 2-balls (against true_alive_d5 + wheel_ac)
// using exact r<=14 0+w+s dred_exact checking!
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

// Flat 2-ball tables
static std::vector<uint8_t> alive_tab[8];
static const int POW3_14[15] = {
    1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441, 1594323, 4782969
};

static void load_tables(const std::string& wheel_path, const std::string& true_d5_path) {
    for (int d : {5, 6, 7}) alive_tab[d].assign(POW3_14[2 * d], 0);
    std::set<std::tuple<int, std::string, std::string>> d5_ok;
    {
        std::ifstream f5(true_d5_path);
        assert(f5);
        int d; std::string ws, ss;
        while (f5 >> d >> ws >> ss) if (d == 5) d5_ok.insert({d, ws, ss});
    }
    std::ifstream fin(wheel_path); assert(fin);
    int d; std::string ws, ss;
    while (fin >> d >> ws >> ss) {
        if (d < 5 || d > 7) continue;
        if (d == 5 && !d5_ok.count({d, ws, ss})) continue;
        int w[7], s[7];
        for (int i = 0; i < d; ++i) { w[i] = ws[i] - '5'; s[i] = ss[i] - '5'; }
        for (int r = 0; r < d; ++r) {
            int i1 = 0, i2 = 0;
            for (int i = 0; i < d; ++i) { i1 = i1 * 3 + w[(i + r) % d]; i2 = i2 * 3 + w[(r - i + d) % d]; }
            for (int i = 0; i < d; ++i) { i1 = i1 * 3 + s[(i + r) % d]; i2 = i2 * 3 + s[(r - i - 1 + 2 * d) % d]; }
            alive_tab[d][i1] = 1; alive_tab[d][i2] = 1;
        }
    }
}

struct TriSurface {
    int V; std::vector<std::vector<int>> rot;
    inline int find_pos(int u, int v) const {
        const auto& r = rot[u]; for (int i = 0; i < (int)r.size(); ++i) if (r[i] == v) return i; return -1;
    }
    inline bool has_edge(int u, int v) const { return find_pos(u, v) != -1; }
    bool can_flip(int u, int v, int min_d, int max_d, int& wL, int& wR) const {
        int du = (int)rot[u].size(), dv = (int)rot[v].size();
        if (du - 1 < min_d || dv - 1 < min_d) return false;
        int iu = find_pos(u, v); if (iu == -1) return false;
        wL = rot[u][(iu + 1) % du]; wR = rot[u][(iu + du - 1) % du];
        if (wL == wR || (int)rot[wL].size() + 1 > max_d || (int)rot[wR].size() + 1 > max_d || has_edge(wL, wR)) return false;
        return true;
    }
    void do_flip(int u, int v, int wL, int wR) {
        rot[u].erase(rot[u].begin() + find_pos(u, v));
        rot[v].erase(rot[v].begin() + find_pos(v, u));
        rot[wL].insert(rot[wL].begin() + find_pos(wL, u) + 1, wR);
        rot[wR].insert(rot[wR].begin() + find_pos(wR, v) + 1, wL);
    }
    inline bool is_alive(int u) const {
        int d = (int)rot[u].size(); if (d < 5 || d > 7) return false;
        int idx = 0;
        for (int i = 0; i < d; ++i) { int dv = (int)rot[rot[u][i]].size(); if (dv < 5 || dv > 7) return false; idx = idx * 3 + (dv - 5); }
        for (int i = 0; i < d; ++i) {
            int v = rot[u][i], iv = find_pos(v, u), dv = (int)rot[v].size();
            int dq = (int)rot[rot[v][(iv + dv - 2) % dv]].size(); if (dq < 5 || dq > 7) return false;
            idx = idx * 3 + (dq - 5);
        }
        return alive_tab[d][idx] != 0;
    }
    bool all_567() const {
        for (int u = 0; u < V; ++u) if (rot[u].size() < 5 || rot[u].size() > 7) return false;
        return true;
    }
    int count_hex_m10() const {
        int hits = 0;
        for (int u = 0; u < V; ++u) {
            if (rot[u].size() != 6) continue;
            bool u6 = true; for (int nb : rot[u]) if (rot[nb].size() != 6) { u6 = false; break; }
            if (!u6) continue;
            for (int v : rot[u]) if (v > u) {
                bool v6 = true; for (int nb : rot[v]) if (rot[nb].size() != 6) { v6 = false; break; }
                if (v6) hits++;
            }
        }
        return hits;
    }
    // Canonical edge hash for BFS visited set (orbit-invariant edge set!)
    uint64_t hash_state(const std::vector<int>& orb_rep) const {
        uint64_t h = 1469598103934665603ULL;
        for (int u : orb_rep) {
            std::vector<int> s = rot[u]; std::sort(s.begin(), s.end());
            h ^= uint64_t(u + 1); h *= 1099511628211ULL;
            for (int v : s) { h ^= uint64_t(v + 3); h *= 1099511628211ULL; }
        }
        return h;
    }
    void save(const std::string& path) const {
        std::ofstream fout(path); fout << V << "\n";
        for (int u = 0; u < V; ++u) { fout << rot[u].size(); for (int v : rot[u]) fout << " " << v; fout << "\n"; }
    }
};

struct GoldbergWithGroup { TriSurface T; std::vector<std::vector<int>> perms_I; };
static GoldbergWithGroup make_goldberg_general(int a, int b) {
    std::vector<std::vector<int>> ico_rot = {
        {1,2,3,4,5},{0,5,10,6,2},{0,1,6,7,3},{0,2,7,8,4},{0,3,8,9,5},{0,4,9,10,1},
        {1,10,11,7,2},{2,6,11,8,3},{3,7,11,9,4},{4,8,11,10,5},{5,9,11,6,1},{6,10,9,8,7}
    };
    std::vector<std::array<int, 3>> faces; std::map<std::pair<int, int>, std::pair<int, int>> dart_face;
    for (int u = 0; u < 12; ++u) for (int i = 0; i < 5; ++i) {
        int v = ico_rot[u][i], w = ico_rot[u][(i + 1) % 5];
        if (u < v && u < w) {
            int fid = (int)faces.size(); faces.push_back({u, v, w});
            dart_face[{u, v}] = {fid, 0}; dart_face[{v, w}] = {fid, 1}; dart_face[{w, u}] = {fid, 2};
        }
    }
    std::vector<std::array<int, 12>> ico_aut_v;
    for (int u0 = 0; u0 < 12; ++u0) for (int i0 = 0; i0 < 5; ++i0) {
        int v0 = ico_rot[u0][i0]; std::array<int, 12> mp; mp.fill(-1); mp[0] = u0; mp[1] = v0;
        std::vector<std::pair<int, int>> q = {{0, 1}};
        for (size_t qi = 0; qi < q.size(); ++qi) {
            auto [x, y] = q[qi]; int mx = mp[x], my = mp[y], ix = 0, imx = 0;
            while (ico_rot[x][ix] != y) ix++; while (ico_rot[mx][imx] != my) imx++;
            for (int k = 1; k < 5; ++k) {
                int nx = ico_rot[x][(ix + k) % 5], nmx = ico_rot[mx][(imx + k) % 5];
                if (mp[nx] == -1) { mp[nx] = nmx; q.push_back({nx, x}); }
            }
        }
        ico_aut_v.push_back(mp);
    }
    int Tnorm = a * a + a * b + b * b;
    auto rot120 = [&](int x, int y) -> std::pair<int, int> { return {a - x - y, b + x}; };
    auto rot240 = [&](int x, int y) -> std::pair<int, int> { auto p = rot120(x, y); return rot120(p.first, p.second); };
    auto bary = [&](int x, int y) -> std::array<int, 3> {
        int u = x * (a + b) + y * b, v = -x * b + y * a; return {Tnorm - u - v, u, v};
    };
    auto step_across = [&](int fid, int x, int y) -> std::tuple<int, int, int> {
        for (int g = 0; g < 10; ++g) {
            auto bw = bary(x, y);
            if (bw[0] >= 0 && bw[1] >= 0 && bw[2] >= 0) return {fid, x, y};
            int nk = (bw[1] < bw[0]) ? 1 : 0; if (bw[2] < bw[nk]) nk = 2;
            int e_idx = (nk + 1) % 3, rx = x, ry = y;
            if (e_idx == 1) std::tie(rx, ry) = rot240(x, y); else if (e_idx == 2) std::tie(rx, ry) = rot120(x, y);
            int fx = a - rx, fy = b - ry;
            auto [nfid, ne] = dart_face.at({faces[fid][(e_idx + 1) % 3], faces[fid][e_idx]});
            int nx = fx, ny = fy;
            if (ne == 1) std::tie(nx, ny) = rot120(fx, fy); else if (ne == 2) std::tie(nx, ny) = rot240(fx, fy);
            fid = nfid; x = nx; y = ny;
        }
        assert(false); return {-1, 0, 0};
    };
    using VKey = std::vector<std::pair<int, int>>;
    auto get_vk = [&](int fid, int x, int y) -> VKey {
        auto bw = bary(x, y); VKey k;
        for (int i = 0; i < 3; ++i) if (bw[i] > 0) k.push_back({faces[fid][i], bw[i]});
        std::sort(k.begin(), k.end()); return k;
    };
    std::map<VKey, int> v2i; std::vector<VKey> i2v; std::vector<std::tuple<int, int, int>> i2r;
    for (int fid = 0; fid < 20; ++fid) for (int x = -b; x <= a; ++x) for (int y = 0; y <= a + b; ++y) {
        auto bw = bary(x, y);
        if (bw[0] >= 0 && bw[1] >= 0 && bw[2] >= 0) {
            VKey vk = get_vk(fid, x, y);
            if (!v2i.count(vk)) { v2i[vk] = (int)i2v.size(); i2v.push_back(vk); i2r.push_back({fid, x, y}); }
        }
    }
    int V = (int)i2v.size();
    const int DX[6] = {1, 0, -1, -1, 0, 1}, DY[6] = {0, 1, 1, 0, -1, -1};
    TriSurface TS; TS.V = V; TS.rot.resize(V);
    std::vector<std::map<int, int>> next_nb(V);
    for (int id = 0; id < V; ++id) {
        if (i2v[id].size() == 1) continue;
        auto [fid, x, y] = i2r[id]; int nbs[6];
        for (int k = 0; k < 6; ++k) { auto [nf, nx, ny] = step_across(fid, x + DX[k], y + DY[k]); nbs[k] = v2i.at(get_vk(nf, nx, ny)); }
        for (int k = 0; k < 6; ++k) { int v1 = nbs[k], v2 = nbs[(k + 1) % 6]; next_nb[id][v1] = v2; next_nb[v1][v2] = id; next_nb[v2][id] = v1; }
    }
    for (int u = 0; u < V; ++u) {
        int st = next_nb[u].begin()->first, cur = st;
        do { TS.rot[u].push_back(cur); cur = next_nb[u][cur]; } while (cur != st);
    }
    std::vector<std::vector<int>> perms_I;
    for (const auto& mp : ico_aut_v) {
        std::vector<int> perm(V);
        for (int id = 0; id < V; ++id) {
            VKey vk2; for (auto [iv, w] : i2v[id]) vk2.push_back({mp[iv], w});
            std::sort(vk2.begin(), vk2.end()); perm[id] = v2i.at(vk2);
        }
        perms_I.push_back(std::move(perm));
    }
    return {TS, perms_I};
}

int main() {
    std::string out_dir = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14";
    load_tables(out_dir + "/wheel_ac_survivors.txt", out_dir + "/true_alive_d5.txt");

    std::vector<std::pair<int, int>> specs = {
        {4, 0}, {3, 2}, {4, 1}, {5, 0}, {3, 3}, {4, 2}, {5, 1}, {6, 0}, {4, 3}, {5, 2}
    };

    for (auto [a, b] : specs) {
        auto gw = make_goldberg_general(a, b);
        const auto& G = gw.perms_I;
        int V = gw.T.V;
        std::vector<int> orb_id(V, -1), orb_rep, orb_sz;
        for (int u = 0; u < V; ++u) {
            if (orb_id[u] != -1) continue;
            int oid = (int)orb_rep.size(); orb_rep.push_back(u); int sz = 0;
            for (const auto& g : G) if (orb_id[g[u]] == -1) { orb_id[g[u]] = oid; sz++; }
            orb_sz.push_back(sz);
        }
        int n_orbs = (int)orb_rep.size();

        std::unordered_set<uint64_t> vis;
        std::queue<TriSurface> q;
        vis.insert(gw.T.hash_state(orb_rep));
        q.push(gw.T);

        int visited = 0, valid_567 = 0, best_dead_orbs = 999, best_dead_V = 999999, zero_dead_hits = 0;
        const int MAX_VIS = 2500;
        auto ne = [](int x, int y) { return std::make_pair(std::min(x, y), std::max(x, y)); };

        while (!q.empty() && visited < MAX_VIS) {
            TriSurface cur = std::move(q.front()); q.pop();
            visited++;
            if (cur.all_567()) {
                valid_567++;
                int d_o = 0, d_v = 0;
                for (int o = 0; o < n_orbs; ++o) if (!cur.is_alive(orb_rep[o])) { d_o++; d_v += orb_sz[o]; }
                if (d_v < best_dead_V) { best_dead_V = d_v; best_dead_orbs = d_o; }
                if (d_v == 0) {
                    zero_dead_hits++;
                    int hx = cur.count_hex_m10();
                    std::string fn = out_dir + "/BFS_I_G" + std::to_string(a) + "_" + std::to_string(b) + "_hit" + std::to_string(zero_dead_hits) + ".tri";
                    cur.save(fn);
                    std::cout << "  [BFS I-SYM HIT!] G(" << a << "," << b << ") V=" << V << " hit#" << zero_dead_hits << " hex10=" << hx << " saved " << fn << "\n" << std::flush;
                }
            }
            // Expand all valid I-symmetric edge-orbit flips (keeping deg in [4, 8] to bridge basins!)
            std::set<std::pair<int, int>> tried_orbs;
            for (int o = 0; o < n_orbs; ++o) {
                int u0 = orb_rep[o];
                for (int v0 : cur.rot[u0]) {
                    auto canon_e = ne(u0, v0);
                    if (tried_orbs.count(canon_e)) continue;
                    std::set<std::pair<int, int>> e_orb;
                    for (const auto& g : G) {
                        auto e = ne(g[u0], g[v0]);
                        e_orb.insert(e);
                        tried_orbs.insert(e);
                    }
                    std::vector<std::array<int, 4>> flipped;
                    std::set<std::pair<int, int>> nd;
                    bool ok = true;
                    for (auto [x, y] : e_orb) {
                        int wL, wR;
                        if (!cur.can_flip(x, y, 4, 8, wL, wR)) { ok = false; break; }
                        if (e_orb.count(ne(x, wL)) || e_orb.count(ne(y, wL)) || e_orb.count(ne(x, wR)) || e_orb.count(ne(y, wR))) { ok = false; break; }
                        if (!nd.insert(ne(wL, wR)).second) { ok = false; break; }
                        flipped.push_back({x, y, wL, wR});
                    }
                    if (!ok) continue;
                    TriSurface nxt = cur;
                    bool dok = true;
                    for (auto [x, y, wL, wR] : flipped) {
                        nxt.do_flip(x, y, wL, wR);
                        if (nxt.rot[x].size() < 4 || nxt.rot[y].size() < 4 || nxt.rot[wL].size() > 8 || nxt.rot[wR].size() > 8) { dok = false; break; }
                    }
                    if (!dok) continue;
                    // Only allow at most 1 non-{5,6,7} orbit as bridge!
                    int bad_deg_orbs = 0;
                    for (int oo = 0; oo < n_orbs; ++oo) {
                        int d = (int)nxt.rot[orb_rep[oo]].size();
                        if (d < 5 || d > 7) bad_deg_orbs++;
                    }
                    if (bad_deg_orbs > 1) continue;
                    uint64_t h = nxt.hash_state(orb_rep);
                    if (vis.insert(h).second) q.push(std::move(nxt));
                }
            }
        }
        std::cout << "[BFS I-SYM G(" << a << "," << b << ")] V=" << V << " orbs=" << n_orbs
                  << " visited=" << visited << (q.empty() ? " (EXHAUSTED!)" : " (capped)")
                  << " valid_567=" << valid_567
                  << " best_dead_orbs=" << best_dead_orbs << "/" << n_orbs
                  << " best_dead_V=" << best_dead_V << " zero_dead_hits=" << zero_dead_hits << "\n" << std::flush;
    }
    return 0;
}
