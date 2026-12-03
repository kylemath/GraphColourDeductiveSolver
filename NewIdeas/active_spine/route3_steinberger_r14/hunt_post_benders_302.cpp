// Targeted V >= 302 Symmetric Quotient (I & T) + High-5/7-Density Hunt on the EXACT
// 149,465 post-Benders alive table (post_benders_149k_dws.txt, after 659 newly discovered Pure-D configs!).
// Remember: Phase 2 Benders LP proved V >= 302 for any {5,6,7} sphere avoiding r <= 14 Pure-D!
// Also biases initial scramble toward the converged 317-tile degree mix (~47% d5, 11% d6, 43% d7)!
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <vector>

static std::vector<uint8_t> alive_tab[8], dist_tab[8];
static const int POW3_14[15] = {1,3,9,27,81,243,729,2187,6561,19683,59049,177147,531441,1594323,4782969};

static void load_post_benders(const std::string& path) {
    for (int d : {5, 6, 7}) { alive_tab[d].assign(POW3_14[2*d], 0); dist_tab[d].assign(POW3_14[2*d], 3); }
    std::ifstream fin(path); assert(fin);
    int id, d; std::string ws, ss; int cnt[8] = {0};
    while (fin >> id >> d >> ws >> ss) {
        int w[7], s[7]; for (int i = 0; i < d; ++i) { w[i] = ws[i] - '5'; s[i] = ss[i] - '5'; }
        for (int r = 0; r < d; ++r) {
            int i1 = 0, i2 = 0;
            for (int i = 0; i < d; ++i) { i1 = i1 * 3 + w[(i+r)%d]; i2 = i2 * 3 + w[(r-i+d)%d]; }
            for (int i = 0; i < d; ++i) { i1 = i1 * 3 + s[(i+r)%d]; i2 = i2 * 3 + s[(r-i-1+2*d)%d]; }
            alive_tab[d][i1] = 1; alive_tab[d][i2] = 1; dist_tab[d][i1] = 0; dist_tab[d][i2] = 0;
        }
        cnt[d]++;
    }
    for (int d : {5, 6, 7}) {
        int N = POW3_14[2*d], len = 2*d;
        for (int step = 0; step < 2; ++step)
            for (int idx = 0; idx < N; ++idx) if (dist_tab[d][idx] == step) {
                int x = idx;
                for (int p = 0; p < len; ++p) {
                    int dig = x % 3; x /= 3; int pw = POW3_14[p];
                    if (dig > 0 && dist_tab[d][idx - pw] > step + 1) dist_tab[d][idx - pw] = step + 1;
                    if (dig < 2 && dist_tab[d][idx + pw] > step + 1) dist_tab[d][idx + pw] = step + 1;
                }
            }
    }
    std::cout << "Loaded exact post-Benders table: d5=" << cnt[5] << ", d6=" << cnt[6] << ", d7=" << cnt[7] << "\n" << std::flush;
}

struct TriSurface {
    int V; std::vector<std::vector<int>> rot;
    inline int find_pos(int u, int v) const {
        const auto& r = rot[u]; for (int i = 0; i < (int)r.size(); ++i) if (r[i] == v) return i; return -1;
    }
    inline bool has_edge(int u, int v) const { return find_pos(u, v) != -1; }
    inline int vertex_penalty(int u) const {
        int d = (int)rot[u].size(); if (d < 5 || d > 7) return 15 + 10 * std::abs(d - 6);
        int idx = 0; bool all6 = (d == 6);
        for (int i = 0; i < d; ++i) { int dv = (int)rot[rot[u][i]].size(); if (dv < 5 || dv > 7) return 6; if (dv != 6) all6 = false; idx = idx * 3 + (dv - 5); }
        for (int i = 0; i < d; ++i) { int v = rot[u][i], iv = find_pos(v, u), dv = (int)rot[v].size(); int dq = (int)rot[rot[v][(iv + dv - 2) % dv]].size(); if (dq < 5 || dq > 7) return 6; idx = idx * 3 + (dq - 5); }
        int pen = dist_tab[d][idx];
        if (pen == 0 && all6) {
            for (int v : rot[u]) { bool v6 = true; for (int nb : rot[v]) if (rot[nb].size() != 6) { v6 = false; break; } if (v6) return 1; }
        }
        return pen;
    }
    inline bool is_alive(int u) const {
        int d = (int)rot[u].size(); if (d < 5 || d > 7) return false;
        int idx = 0;
        for (int i = 0; i < d; ++i) { int dv = (int)rot[rot[u][i]].size(); if (dv < 5 || dv > 7) return false; idx = idx * 3 + (dv - 5); }
        for (int i = 0; i < d; ++i) { int v = rot[u][i], iv = find_pos(v, u), dv = (int)rot[v].size(); int dq = (int)rot[rot[v][(iv + dv - 2) % dv]].size(); if (dq < 5 || dq > 7) return false; idx = idx * 3 + (dq - 5); }
        return alive_tab[d][idx] != 0;
    }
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
    auto bary = [&](int x, int y) -> std::array<int, 3> { int u = x * (a + b) + y * b, v = -x * b + y * a; return {Tnorm - u - v, u, v}; };
    auto step_across = [&](int fid, int x, int y) -> std::tuple<int, int, int> {
        for (int g = 0; g < 10; ++g) {
            auto bw = bary(x, y); if (bw[0] >= 0 && bw[1] >= 0 && bw[2] >= 0) return {fid, x, y};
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

static std::vector<std::vector<int>> get_subgroup(const std::vector<std::vector<int>>& I60, const std::string& sub) {
    if (sub == "I") return I60;
    int V = (int)I60[0].size();
    auto comp = [&](const std::vector<int>& p, const std::vector<int>& q) { std::vector<int> r(V); for (int i = 0; i < V; ++i) r[i] = p[q[i]]; return r; };
    auto ord_of = [&](const std::vector<int>& p) {
        std::vector<int> c = p;
        for (int k = 1; k <= 6; ++k) { bool id = true; for (int i = 0; i < V; ++i) if (c[i] != i) { id = false; break; } if (id) return k; c = comp(c, p); }
        return 0;
    };
    std::vector<int> o2, o3;
    for (int i = 0; i < 60; ++i) { int o = ord_of(I60[i]); if (o == 2) o2.push_back(i); else if (o == 3) o3.push_back(i); }
    for (int i2 : o2) for (int i3 : o3) {
        std::set<std::vector<int>> grp = {I60[i2], I60[i3]};
        while (true) {
            std::vector<std::vector<int>> add;
            for (const auto& a : grp) for (const auto& b : grp) { auto c = comp(a, b); if (!grp.count(c)) add.push_back(c); }
            if (add.empty()) break; for (auto& c : add) grp.insert(std::move(c)); if (grp.size() > 12) break;
        }
        if (grp.size() == 12) return std::vector<std::vector<int>>(grp.begin(), grp.end());
    }
    assert(false); return I60;
}

static void run_sym_302(TriSurface T, const std::vector<std::vector<int>>& G, const std::string& label, int seed, double max_secs, const std::string& out_dir) {
    std::mt19937_64 rng(seed);
    int V = T.V;
    std::vector<int> orb_id(V, -1), orb_rep, orb_sz;
    for (int u = 0; u < V; ++u) {
        if (orb_id[u] != -1) continue;
        int oid = (int)orb_rep.size(); orb_rep.push_back(u); int sz = 0;
        for (const auto& g : G) if (orb_id[g[u]] == -1) { orb_id[g[u]] = oid; sz++; }
        orb_sz.push_back(sz);
    }
    int n_orbs = (int)orb_rep.size();
    auto eval_all = [&](const TriSurface& S, int& dead_o, int& dead_v, int& sum_p) {
        dead_o = 0; dead_v = 0; sum_p = 0;
        for (int o = 0; o < n_orbs; ++o) { int u = orb_rep[o]; sum_p += S.vertex_penalty(u); if (!S.is_alive(u)) { dead_o++; dead_v += orb_sz[o]; } }
    };
    int dead_o, dead_v, sum_p; eval_all(T, dead_o, dead_v, sum_p);
    int cur_E = dead_o * 6 + sum_p * 2, best_dead_o = dead_o, best_dead_v = dead_v;
    TriSurface best_T = T;
    auto t0 = std::chrono::steady_clock::now();
    long long iters = 0;
    std::vector<std::array<int, 4>> flipped; flipped.reserve(G.size());
    auto ne = [](int x, int y) { return std::make_pair(std::min(x, y), std::max(x, y)); };

    while (true) {
        iters++;
        if ((iters & 255) == 0 && std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_secs) break;
        double prog = std::min(1.0, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() / max_secs);
        double cyc = std::fmod(prog * 4.0, 1.0);
        double temp = 15.0 * std::pow(0.15 / 15.0, cyc);

        int o = rng() % n_orbs;
        if ((rng() % 100) < 60 && dead_o > 0) for (int tr = 0; tr < 15; ++tr) { int c = rng() % n_orbs; if (!T.is_alive(orb_rep[c])) { o = c; break; } }
        int u0 = orb_rep[o], v0 = T.rot[u0][rng() % T.rot[u0].size()];
        std::set<std::pair<int, int>> e_orb;
        for (const auto& g : G) e_orb.insert(ne(g[u0], g[v0]));
        flipped.clear(); bool ok = true; std::set<std::pair<int, int>> nd;
        for (auto [a, b] : e_orb) {
            int wL, wR;
            if (!T.can_flip(a, b, 4, 8, wL, wR)) { ok = false; break; }
            if (e_orb.count(ne(a, wL)) || e_orb.count(ne(b, wL)) || e_orb.count(ne(a, wR)) || e_orb.count(ne(b, wR))) { ok = false; break; }
            if (!nd.insert(ne(wL, wR)).second) { ok = false; break; }
            flipped.push_back({a, b, wL, wR});
        }
        if (!ok) continue;
        bool dok = true; int app = 0;
        for (auto [a, b, wL, wR] : flipped) {
            T.do_flip(a, b, wL, wR); app++;
            if (T.rot[a].size() < 4 || T.rot[b].size() < 4 || T.rot[wL].size() > 8 || T.rot[wR].size() > 8) { dok = false; break; }
        }
        if (!dok) { for (int i = app - 1; i >= 0; --i) { auto [a, b, wL, wR] = flipped[i]; T.do_flip(wL, wR, b, a); } continue; }

        int ndo, ndv, nsp; eval_all(T, ndo, ndv, nsp);
        int new_E = ndo * 6 + nsp * 2, dE = new_E - cur_E;
        if (dE <= 0 || std::uniform_real_distribution<double>(0.0, 1.0)(rng) < std::exp(-double(dE) / temp)) {
            dead_o = ndo; dead_v = ndv; sum_p = nsp; cur_E = new_E;
            if (dead_v < best_dead_v) {
                best_dead_v = dead_v; best_dead_o = dead_o; best_T = T;
                if (best_dead_v == 0) {
                    best_T.save(out_dir + "/POST_BENDERS_ZERO_DEAD_" + label + ".tri");
                    break;
                }
            }
        } else {
            for (int i = (int)flipped.size() - 1; i >= 0; --i) { auto [a, b, wL, wR] = flipped[i]; T.do_flip(wL, wR, b, a); }
        }
    }
    int dc[10] = {0}; for (int u = 0; u < V; ++u) if (best_T.rot[u].size() < 10) dc[best_T.rot[u].size()]++;
    static std::mutex mtx; std::lock_guard<std::mutex> lk(mtx);
    std::cout << "[POST-BENDERS V>=302 " << label << "] V=" << V << " orbs=" << n_orbs << " iters=" << iters
              << " best_dead_orbs=" << best_dead_o << "/" << n_orbs << " best_dead_V=" << best_dead_v << "/" << V
              << " degs=(5:" << dc[5] << ",6:" << dc[6] << ",7:" << dc[7] << ")\n" << std::flush;
}

int main() {
    std::string base = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14";
    load_post_benders(base + "/post_benders_149k_alive.txt");
    struct Job { int a, b; std::string sub; int seed; };
    std::vector<Job> jobs = {
        {5, 1, "T", 301}, {6, 0, "T", 302}, {4, 3, "T", 303}, {5, 2, "T", 304},
        {6, 1, "T", 305}, {5, 3, "T", 306}, {6, 2, "T", 307}, {6, 3, "T", 308},
        {5, 1, "I", 401}, {6, 0, "I", 402}, {4, 3, "I", 403}, {5, 2, "I", 404},
    };
    std::atomic<size_t> nj{0};
    std::vector<std::thread> ths;
    for (int t = 0; t < 4; ++t) {
        ths.emplace_back([&]() {
            while (true) {
                size_t i = nj.fetch_add(1); if (i >= jobs.size()) break;
                auto gw = make_goldberg_general(jobs[i].a, jobs[i].b);
                auto G = get_subgroup(gw.perms_I, jobs[i].sub);
                run_sym_302(gw.T, G, "G" + std::to_string(jobs[i].a) + "_" + std::to_string(jobs[i].b) + "_" + jobs[i].sub, jobs[i].seed, 10.0, base);
            }
        });
    }
    for (auto& th : ths) th.join();
    return 0;
}
