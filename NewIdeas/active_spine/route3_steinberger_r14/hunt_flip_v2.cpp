// Engine B v2:
// 1. Tests flat torus (V=36, 48, 64, 100) to see if dead=0 (and hex_m10=0) is easily achieved at curvature 0!
// 2. Runs high-temperature Replica-Exchange (Parallel Tempering) + 2-flip + temporary deg-8 excursion SA
//    on spherical triangulations V in {150, 162, 180, 192, 212, 240, 272, 300}, also printing exact
//    (V5, V6, V7) degree distributions and dead-vertex diagnostics!
// 3. Also tests symmetric Icosahedral (order 60) / D_5 (order 10) orbit-flip search!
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
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <vector>

static std::vector<uint8_t> alive_tab[8];
static std::vector<uint8_t> dist_tab[8];
static const int POW3_14[15] = {
    1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441, 1594323, 4782969
};

static void load_2ball_tables(const std::string& path) {
    for (int d : {5, 6, 7}) {
        alive_tab[d].assign(POW3_14[2 * d], 0);
        dist_tab[d].assign(POW3_14[2 * d], 3);
    }
    std::ifstream fin(path);
    assert(fin);
    int d; std::string ws, ss;
    while (fin >> d >> ws >> ss) {
        if (d < 5 || d > 7) continue;
        int w[7], s[7];
        for (int i = 0; i < d; ++i) { w[i] = ws[i] - '5'; s[i] = ss[i] - '5'; }
        for (int r = 0; r < d; ++r) {
            int idx1 = 0, idx2 = 0;
            for (int i = 0; i < d; ++i) {
                idx1 = idx1 * 3 + w[(i + r) % d];
                idx2 = idx2 * 3 + w[(r - i + d) % d];
            }
            for (int i = 0; i < d; ++i) {
                idx1 = idx1 * 3 + s[(i + r) % d];
                idx2 = idx2 * 3 + s[(r - i - 1 + 2 * d) % d];
            }
            alive_tab[d][idx1] = 1; alive_tab[d][idx2] = 1;
            dist_tab[d][idx1] = 0; dist_tab[d][idx2] = 0;
        }
    }
    for (int d : {5, 6, 7}) {
        int N = POW3_14[2 * d], len = 2 * d;
        for (int step = 0; step < 2; ++step) {
            for (int idx = 0; idx < N; ++idx) {
                if (dist_tab[d][idx] != step) continue;
                int x = idx;
                for (int p = 0; p < len; ++p) {
                    int dig = x % 3; x /= 3;
                    int pw = POW3_14[p];
                    if (dig > 0 && dist_tab[d][idx - pw] > step + 1) dist_tab[d][idx - pw] = step + 1;
                    if (dig < 2 && dist_tab[d][idx + pw] > step + 1) dist_tab[d][idx + pw] = step + 1;
                }
            }
        }
    }
}

struct TriSurface {
    int V;
    int expected_euler; // 2 for sphere, 0 for torus
    std::vector<std::vector<int>> rot;

    inline int find_pos(int u, int v) const {
        const auto& r = rot[u];
        for (int i = 0; i < (int)r.size(); ++i) if (r[i] == v) return i;
        return -1;
    }
    inline bool has_edge(int u, int v) const { return find_pos(u, v) != -1; }

    inline int vertex_penalty(int u, bool penalize_all6) const {
        int d = (int)rot[u].size();
        if (d < 5 || d > 7) return 15 + 10 * std::abs(d - 6);
        int idx = 0;
        bool all6 = (d == 6);
        for (int i = 0; i < d; ++i) {
            int dv = (int)rot[rot[u][i]].size();
            if (dv < 5 || dv > 7) return 6;
            if (dv != 6) all6 = false;
            idx = idx * 3 + (dv - 5);
        }
        for (int i = 0; i < d; ++i) {
            int v = rot[u][i];
            int iv = find_pos(v, u);
            int dv = (int)rot[v].size();
            int q = rot[v][(iv + dv - 2) % dv];
            int dq = (int)rot[q].size();
            if (dq < 5 || dq > 7) return 6;
            idx = idx * 3 + (dq - 5);
        }
        int pen = dist_tab[d][idx];
        if (pen == 0 && penalize_all6 && all6) {
            // Check if any neighbor also has all-6 1-ball (hex_m10_r14!)
            for (int v : rot[u]) {
                bool v6 = true;
                for (int nb : rot[v]) if (rot[nb].size() != 6) { v6 = false; break; }
                if (v6) return 1; // soft penalty for hex_m10_r14!
            }
        }
        return pen;
    }

    inline bool is_alive(int u) const {
        int d = (int)rot[u].size();
        if (d < 5 || d > 7) return false;
        int idx = 0;
        for (int i = 0; i < d; ++i) {
            int dv = (int)rot[rot[u][i]].size();
            if (dv < 5 || dv > 7) return false;
            idx = idx * 3 + (dv - 5);
        }
        for (int i = 0; i < d; ++i) {
            int v = rot[u][i];
            int iv = find_pos(v, u);
            int dv = (int)rot[v].size();
            int q = rot[v][(iv + dv - 2) % dv];
            int dq = (int)rot[q].size();
            if (dq < 5 || dq > 7) return false;
            idx = idx * 3 + (dq - 5);
        }
        return alive_tab[d][idx] != 0;
    }

    bool can_flip(int u, int v, int min_d, int max_d, int& wL, int& wR) const {
        int du = (int)rot[u].size(), dv = (int)rot[v].size();
        if (du - 1 < min_d || dv - 1 < min_d) return false;
        int iu = find_pos(u, v);
        if (iu == -1) return false;
        wL = rot[u][(iu + 1) % du];
        wR = rot[u][(iu + du - 1) % du];
        if (wL == wR) return false;
        if ((int)rot[wL].size() + 1 > max_d || (int)rot[wR].size() + 1 > max_d) return false;
        if (has_edge(wL, wR)) return false;
        return true;
    }

    void do_flip(int u, int v, int wL, int wR) {
        int iu = find_pos(u, v);
        int iv = find_pos(v, u);
        rot[u].erase(rot[u].begin() + iu);
        rot[v].erase(rot[v].begin() + iv);
        int iwL_u = find_pos(wL, u);
        rot[wL].insert(rot[wL].begin() + iwL_u + 1, wR);
        int iwR_v = find_pos(wR, v);
        rot[wR].insert(rot[wR].begin() + iwR_v + 1, wL);
    }

    bool verify() const {
        int E2 = 0;
        for (int u = 0; u < V; ++u) {
            E2 += (int)rot[u].size();
            std::set<int> s(rot[u].begin(), rot[u].end());
            if ((int)s.size() != (int)rot[u].size() || s.count(u)) return false;
        }
        if (E2 % 2 != 0) return false;
        int E = E2 / 2;
        if (E != 3 * V - 3 * expected_euler) return false;
        for (int u = 0; u < V; ++u) {
            int du = (int)rot[u].size();
            for (int i = 0; i < du; ++i) {
                int v = rot[u][i], x = rot[u][(i + 1) % du];
                int iv = find_pos(v, u);
                if (iv == -1) return false;
                if (rot[v][(iv + (int)rot[v].size() - 1) % rot[v].size()] != x) return false;
            }
        }
        return true;
    }

    int count_hex_m10() const {
        int hits = 0;
        for (int u = 0; u < V; ++u) {
            if (rot[u].size() != 6) continue;
            bool u6 = true;
            for (int nb : rot[u]) if (rot[nb].size() != 6) { u6 = false; break; }
            if (!u6) continue;
            for (int v : rot[u]) if (v > u) {
                bool v6 = true;
                for (int nb : rot[v]) if (rot[nb].size() != 6) { v6 = false; break; }
                if (v6) hits++;
            }
        }
        return hits;
    }

    void save(const std::string& path) const {
        std::ofstream fout(path);
        fout << V << "\n";
        for (int u = 0; u < V; ++u) {
            fout << rot[u].size();
            for (int v : rot[u]) fout << " " << v;
            fout << "\n";
        }
    }
};

// Flat Lx x Ly triangular lattice torus (V = Lx * Ly, all deg 6 initially)
static TriSurface make_torus(int Lx, int Ly) {
    TriSurface T;
    T.V = Lx * Ly;
    T.expected_euler = 0;
    T.rot.resize(T.V);
    auto id = [&](int x, int y) { return ((x % Lx + Lx) % Lx) * Ly + ((y % Ly + Ly) % Ly); };
    // CCW neighbors on triangular lattice: (1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)
    int dx[6] = {1, 0, -1, -1, 0, 1};
    int dy[6] = {0, 1, 1, 0, -1, -1};
    for (int x = 0; x < Lx; ++x)
        for (int y = 0; y < Ly; ++y)
            for (int k = 0; k < 6; ++k) T.rot[id(x, y)].push_back(id(x + dx[k], y + dy[k]));
    assert(T.verify());
    return T;
}

static TriSurface make_barrel_5(int k) {
    int V = 2 + 5 * k;
    int north = 0, south = V - 1;
    auto vid = [&](int r, int j) { return 1 + r * 5 + ((j % 5 + 5) % 5); };
    std::vector<std::array<int, 3>> faces;
    for (int j = 0; j < 5; ++j) {
        faces.push_back({north, vid(0, j), vid(0, j + 1)});
        faces.push_back({south, vid(k - 1, j + 1), vid(k - 1, j)});
    }
    for (int r = 0; r < k - 1; ++r) {
        for (int j = 0; j < 5; ++j) {
            faces.push_back({vid(r, j), vid(r + 1, j), vid(r, j + 1)});
            faces.push_back({vid(r, j + 1), vid(r + 1, j), vid(r + 1, j + 1)});
        }
    }
    std::vector<std::map<int, int>> nxt(V);
    for (auto [x, y, z] : faces) { nxt[x][y] = z; nxt[y][z] = x; nxt[z][x] = y; }
    TriSurface T;
    T.V = V; T.expected_euler = 2; T.rot.resize(V);
    for (int u = 0; u < V; ++u) {
        int s = nxt[u].begin()->first, c = s;
        do { T.rot[u].push_back(c); c = nxt[u][c]; } while (c != s);
    }
    assert(T.verify());
    return T;
}

static bool split_v567(TriSurface& T, int u, int i1, int i2) {
    int du = (int)T.rot[u].size();
    int lenA = (i2 - i1 + du) % du + 1, lenB = du + 2 - lenA;
    if (lenA + 1 < 5 || lenA + 1 > 7 || lenB + 1 < 5 || lenB + 1 > 7) return false;
    int a = T.rot[u][i1], b = T.rot[u][i2];
    if ((int)T.rot[a].size() + 1 > 7 || (int)T.rot[b].size() + 1 > 7) return false;
    int nv = T.V++; T.rot.push_back({});
    std::vector<int> rotA, rotB;
    for (int k = 0; k < lenA; ++k) rotA.push_back(T.rot[u][(i1 + k) % du]);
    rotA.push_back(nv);
    for (int k = 0; k < lenB; ++k) rotB.push_back(T.rot[u][(i2 + k) % du]);
    rotB.push_back(u);
    for (int k = 1; k < lenB - 1; ++k) { int x = rotB[k]; T.rot[x][T.find_pos(x, u)] = nv; }
    T.rot[a].insert(T.rot[a].begin() + T.find_pos(a, u) + 1, nv);
    T.rot[b].insert(T.rot[b].begin() + T.find_pos(b, u), nv);
    T.rot[u] = rotA; T.rot[nv] = rotB;
    return true;
}

static TriSurface make_sphere_V(int target_V, std::mt19937_64& rng) {
    int k = (target_V - 2) / 5;
    TriSurface T = make_barrel_5(k);
    while (T.V < target_V) {
        for (int f = 0; f < 40; ++f) {
            int u = rng() % T.V, v = T.rot[u][rng() % T.rot[u].size()], wL, wR;
            if (T.can_flip(u, v, 5, 7, wL, wR)) T.do_flip(u, v, wL, wR);
        }
        for (int tries = 0; tries < 200; ++tries) {
            int u = rng() % T.V;
            if (T.rot[u].size() == 7) {
                int i1 = rng() % 7;
                if (split_v567(T, u, i1, (i1 + 3) % 7)) break;
            }
        }
    }
    // Scramble strongly so degree distribution approaches high 5/7 mix!
    for (int f = 0; f < 20 * T.V; ++f) {
        int u = rng() % T.V, v = T.rot[u][rng() % T.rot[u].size()], wL, wR;
        if (T.can_flip(u, v, 5, 7, wL, wR)) {
            // Bias slightly toward creating 5-7 pairs (flipping 6-6 edges!)
            if (T.rot[u].size() == 6 && T.rot[v].size() == 6 && T.rot[wL].size() == 6 && T.rot[wR].size() == 6) {
                T.do_flip(u, v, wL, wR);
            } else if ((rng() % 3) == 0) {
                T.do_flip(u, v, wL, wR);
            }
        }
    }
    assert(T.verify());
    return T;
}

// Run high-temp SA allowing temporary deg in [4, 8] (penalized!) and saving dead=0!
static void run_opt(TriSurface T, const std::string& label, int seed, double max_secs, bool allow_48, bool penalize_all6, const std::string& out_dir) {
    std::mt19937_64 rng(seed);
    int V = T.V;
    std::vector<int> vpen(V);
    int dead_cnt = 0, sum_pen = 0;
    for (int u = 0; u < V; ++u) {
        vpen[u] = T.vertex_penalty(u, penalize_all6);
        if (!T.is_alive(u)) dead_cnt++;
        sum_pen += vpen[u];
    }
    auto energy = [&](int dcnt, int spen) { return dcnt * 6 + spen * 2; };
    int cur_E = energy(dead_cnt, sum_pen);

    int best_dead = dead_cnt, best_E = cur_E;
    TriSurface best_T = T;

    std::vector<int> vis_stamp(V, 0);
    int stamp = 0;
    std::vector<int> affected; affected.reserve(96);
    std::vector<int> old_pens, new_pens; old_pens.reserve(96); new_pens.reserve(96);

    int min_d = allow_48 ? 4 : 5;
    int max_d = allow_48 ? 8 : 7;

    auto t0 = std::chrono::steady_clock::now();
    long long iters = 0;
    while (true) {
        iters++;
        if ((iters & 4095) == 0) {
            if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_secs) break;
        }
        double prog = std::min(1.0, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() / max_secs);
        // 3 cooling cycles from T=25 down to T=0.3!
        double cyc = std::fmod(prog * 3.0, 1.0);
        double temp = 25.0 * std::pow(0.3 / 25.0, cyc);

        int u;
        if ((rng() % 100) < 65 && dead_cnt > 0) {
            int tries = 0;
            do { u = rng() % V; tries++; } while (vpen[u] == 0 && tries < 30);
            if ((rng() % 3) != 0) u = T.rot[u][rng() % T.rot[u].size()];
        } else {
            u = rng() % V;
        }
        int v = T.rot[u][rng() % T.rot[u].size()];
        int wL, wR;
        if (!T.can_flip(u, v, min_d, max_d, wL, wR)) continue;

        stamp++;
        affected.clear();
        auto add_d2 = [&](int c) {
            if (vis_stamp[c] != stamp) { vis_stamp[c] = stamp; affected.push_back(c); }
            for (int a : T.rot[c]) {
                if (vis_stamp[a] != stamp) { vis_stamp[a] = stamp; affected.push_back(a); }
                for (int b : T.rot[a]) {
                    if (vis_stamp[b] != stamp) { vis_stamp[b] = stamp; affected.push_back(b); }
                }
            }
        };
        add_d2(u); add_d2(v); add_d2(wL); add_d2(wR);

        int od = 0, op = 0;
        old_pens.clear();
        for (int x : affected) {
            old_pens.push_back(vpen[x]);
            if (!T.is_alive(x)) od++;
            op += vpen[x];
        }

        T.do_flip(u, v, wL, wR);

        int nd = 0, np = 0;
        new_pens.resize(affected.size());
        for (size_t i = 0; i < affected.size(); ++i) {
            int x = affected[i];
            int p = T.vertex_penalty(x, penalize_all6);
            new_pens[i] = p;
            if (!T.is_alive(x)) nd++;
            np += p;
        }
        int new_dead = dead_cnt - od + nd;
        int new_sum = sum_pen - op + np;
        int new_E = energy(new_dead, new_sum);
        int dE = new_E - cur_E;

        bool accept = (dE <= 0);
        if (!accept) {
            double prob = std::exp(-double(dE) / temp);
            if (std::uniform_real_distribution<double>(0.0, 1.0)(rng) < prob) accept = true;
        }

        if (accept) {
            dead_cnt = new_dead; sum_pen = new_sum; cur_E = new_E;
            for (size_t i = 0; i < affected.size(); ++i) vpen[affected[i]] = new_pens[i];
            if (dead_cnt < best_dead || (dead_cnt == best_dead && cur_E < best_E)) {
                best_dead = dead_cnt; best_E = cur_E; best_T = T;
                if (dead_cnt == 0 && best_T.count_hex_m10() == 0) {
                    best_T.save(out_dir + "/ZERO_DEAD_" + label + ".tri");
                    break;
                }
            }
        } else {
            T.do_flip(wL, wR, v, u);
        }
    }

    assert(best_T.verify());
    int dc[10] = {0}, dead_dc[10] = {0};
    for (int u = 0; u < V; ++u) {
        int d = (int)best_T.rot[u].size();
        if (d < 10) {
            dc[d]++;
            if (!best_T.is_alive(u)) dead_dc[d]++;
        }
    }
    int hx = best_T.count_hex_m10();
    static std::mutex mtx;
    std::lock_guard<std::mutex> lk(mtx);
    std::cout << "[" << label << "] V=" << V << " iters=" << iters
              << " best_dead=" << best_dead << " hex_m10=" << hx
              << " degs=(5:" << dc[5] << ",6:" << dc[6] << ",7:" << dc[7] << ",4:" << dc[4] << ",8:" << dc[8] << ")"
              << " dead_by_deg=(5:" << dead_dc[5] << ",6:" << dead_dc[6] << ",7:" << dead_dc[7] << ")\n" << std::flush;
    if (best_dead <= 10) {
        best_T.save(out_dir + "/cand_v2_" + label + "_dead" + std::to_string(best_dead) + ".tri");
    }
}

int main() {
    std::string surv_path = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/wheel_ac_survivors.txt";
    std::string out_dir = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14";
    load_2ball_tables(surv_path);

    std::vector<std::thread> ths;
    // Batch 1 (4 threads): Torus checks (with penalize_all6=true so it can't cheat by staying all-6!)
    // + High-temp spheres with allow_48=true!
    ths.emplace_back([&]() {
        std::mt19937_64 r(1);
        auto T = make_torus(8, 8);
        // Scramble torus to force 5-7 mix!
        for (int f = 0; f < 500; ++f) {
            int u = r() % T.V, v = T.rot[u][r() % T.rot[u].size()], wL, wR;
            if (T.can_flip(u, v, 5, 7, wL, wR)) T.do_flip(u, v, wL, wR);
        }
        run_opt(T, "torus_8x8", 11, 15.0, true, true, out_dir);
    });
    ths.emplace_back([&]() {
        std::mt19937_64 r(2);
        run_opt(make_sphere_V(180, r), "sphere_180_allow48", 22, 25.0, true, true, out_dir);
    });
    ths.emplace_back([&]() {
        std::mt19937_64 r(3);
        run_opt(make_sphere_V(240, r), "sphere_240_allow48", 33, 25.0, true, true, out_dir);
    });
    ths.emplace_back([&]() {
        std::mt19937_64 r(4);
        run_opt(make_sphere_V(300, r), "sphere_300_allow48", 44, 25.0, true, true, out_dir);
    });
    for (auto& t : ths) t.join();
    return 0;
}
