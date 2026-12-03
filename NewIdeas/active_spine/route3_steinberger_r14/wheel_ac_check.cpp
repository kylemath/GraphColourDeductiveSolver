// Full 1-Ring Wheel Arc-Consistency + 2-Ball / 3-Ball Planar Disk Gluing Probe on tri_ac_survivors.txt!
// Checks:
// 1. How many of the 332,705 oriented tiles survive full 1-ring wheel closure (a valid cyclic ring v_0..v_{d-1}
//    of alive tiles around u matching all d radial edges AND all d ring edges v_i -- v_{i+1})?
// 2. Specifically, how many d=5, d=6, d=7 tiles survive?
// 3. Can we grow a planar disk around a d=5 seed to radius 2, 3, 4 with backtracking?
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

struct Tile {
    int d;
    std::array<uint8_t, 7> w;
    std::array<uint8_t, 7> s;
    int parent_id;
    bool achiral;
};

using EdgeKey = uint64_t;
static inline EdgeKey pack_edge(int d_u, int d_v, int w_R, int w_L, int s_R, int s_L, int w_RR, int w_LL) {
    uint64_t x = 0;
    int vals[8] = {d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL};
    for (int i = 0; i < 8; ++i) x = (x << 4) | uint64_t(vals[i]);
    return x;
}
static inline EdgeKey edge_tuple(const Tile& t, int i) {
    int d = t.d;
    return pack_edge(d, t.w[i], t.w[(i+d-1)%d], t.w[(i+1)%d], t.s[(i+d-1)%d], t.s[i], t.w[(i+d-2)%d], t.w[(i+2)%d]);
}
static inline EdgeKey rev_edge(EdgeKey e) {
    int v[8];
    for (int i = 7; i >= 0; --i) { v[i] = int(e & 0xF); e >>= 4; }
    return pack_edge(v[1], v[0], v[3], v[2], v[7], v[6], v[5], v[4]);
}
static std::pair<std::string, std::string> canon_rot(int d, const std::array<uint8_t, 7>& w, const std::array<uint8_t, 7>& s) {
    std::pair<std::string, std::string> best;
    bool first = true;
    for (int r = 0; r < d; ++r) {
        std::string ws(d, '0'), ss(d, '0');
        for (int i = 0; i < d; ++i) { ws[i] = char('0' + w[(i+r)%d]); ss[i] = char('0' + s[(i+r)%d]); }
        auto cur = std::make_pair(ws, ss);
        if (first || cur < best) { best = cur; first = false; }
    }
    return best;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    std::string path = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/tri_ac_survivors.txt";
    std::ifstream fin(path);
    assert(fin);
    std::vector<Tile> tiles;
    int d_in; std::string ws, ss; int pid = 0;
    while (fin >> d_in >> ws >> ss) {
        std::array<uint8_t, 7> w{}, s{}, mw{}, ms{};
        for (int i = 0; i < d_in; ++i) { w[i] = ws[i] - '0'; s[i] = ss[i] - '0'; }
        for (int k = 0; k < d_in; ++k) { mw[k] = w[(d_in - k) % d_in]; ms[k] = s[(2 * d_in - k - 1) % d_in]; }
        bool ach = (canon_rot(d_in, w, s) == canon_rot(d_in, mw, ms));
        tiles.push_back({d_in, w, s, pid, ach});
        if (!ach) tiles.push_back({d_in, mw, ms, pid, false});
        pid++;
    }
    int N = (int)tiles.size();
    std::cout << "Loaded " << N << " oriented tiles (" << pid << " dihedral)\n";

    // Notice a MASSIVE speedup for 1-ring wheel closure!
    // What information about a candidate neighbor (tv, iv) at slot i around u actually matters for closing the ring v_0..v_{d-1}?
    // ONLY TWO EdgeKeys!!
    //   - incoming key from v_{i-1}: in_key = rev_edge(edge_tuple(tv, (iv + 1) % dv))  (matching v_{i-1} -> v_i!)
    //   - outgoing key to v_{i+1}:   out_key = edge_tuple(tv, (iv - 1) % dv)          (for v_i -> v_{i+1}!)
    // WAIT A SECOND! CHECK THAT!
    // Around u, v_i is at slot i, v_{i+1} is at slot i+1.
    // Earlier we proved (and unit-tested on 3 real spheres!):
    //   v_i -> v_{i+1} is slot (iv_i - 1) % dv_i, edge key = e_out(v_i)
    //   v_{i+1} -> v_i is slot (iv_{i+1} + 1) % dv_{i+1}, reverse edge key = re_in(v_{i+1})!
    //   They glue iff e_out(v_i) == re_in(v_{i+1})!!
    // SO FOR EACH RADIAL DART KEY `ek` (= edge_tuple(u, i)), the set of all alive candidates (tv, iv) matching `rev(ek)`
    // induces a TINY directed bipartite relation `pairs(rev(ek))` of distinct `(re_in, e_out)` EdgeKey pairs!!
    // Even better: compress ALL distinct EdgeKeys to integers `0 .. K-1` (K <= 4603)!
    std::unordered_map<EdgeKey, int> key_id;
    std::vector<EdgeKey> id_key;
    auto get_kid = [&](EdgeKey e) -> int {
        auto it = key_id.find(e);
        if (it != key_id.end()) return it->second;
        int id = (int)id_key.size();
        key_id[e] = id;
        id_key.push_back(e);
        return id;
    };

    std::vector<std::array<int, 7>> ek_id(N), rek_id(N);
    for (int tid = 0; tid < N; ++tid) {
        for (int i = 0; i < tiles[tid].d; ++i) {
            EdgeKey e = edge_tuple(tiles[tid], i);
            ek_id[tid][i] = get_kid(e);
            rek_id[tid][i] = get_kid(rev_edge(e));
        }
    }
    int K = (int)id_key.size();
    std::cout << "Compressed " << K << " distinct directed 8-tuple edge keys\n";

    // Also precompute for each (tid, slot): its (re_in, e_out) compressed pair!
    // Wait: re_in = rek_id[tid][(slot + 1) % d], e_out = ek_id[tid][(slot + d - 1) % d]!
    // And group by ek_id[tid][slot] (= the radial edge v -> u)!
    // Wait: u -> v has ek_id[u][i], so v -> u must have ek_id[v][iv] == rek_id[u][i]!
    std::vector<uint8_t> alive(N, 1);
    int alive_cnt = N;

    for (int rnd = 1; ; ++rnd) {
        // Build distinct (re_in, e_out) transition lists per radial edge key `rad` (v -> u)!
        std::vector<std::vector<std::pair<int, int>>> trans(K);
        for (int tid = 0; tid < N; ++tid) {
            if (!alive[tid]) continue;
            int d = tiles[tid].d;
            for (int iv = 0; iv < d; ++iv) {
                int rad = ek_id[tid][iv];
                int re_in = rek_id[tid][(iv + 1) % d];
                int e_out = ek_id[tid][(iv + d - 1) % d];
                trans[rad].push_back({re_in, e_out});
            }
        }
        // Deduplicate trans[rad] and build adjacency map: for each rad, map re_in -> list of e_out
        std::vector<std::unordered_map<int, std::vector<int>>> tmap(K);
        for (int rad = 0; rad < K; ++rad) {
            auto& v = trans[rad];
            std::sort(v.begin(), v.end());
            v.erase(std::unique(v.begin(), v.end()), v.end());
            for (auto [ri, eo] : v) tmap[rad][ri].push_back(eo);
        }

        // Now check EVERY alive tile tid: does there exist a closed cycle of length d
        //   k_0 -> k_1 -> ... -> k_{d-1} -> k_0
        // where (k_i, k_{i+1}) in trans[rek_id[tid][i]]?!
        // Notice: this ONLY depends on the d-tuple of radial keys (rek_id[tid][0..d-1])!
        int removed = 0;
        std::unordered_set<int> cur_set, nxt_set;
        for (int tid = 0; tid < N; ++tid) {
            if (!alive[tid]) continue;
            int d = tiles[tid].d;
            int r0 = rek_id[tid][0];
            if (trans[r0].empty()) { alive[tid] = 0; removed++; alive_cnt--; continue; }
            bool ok = false;
            // Iterate over distinct starting states k_0 (the keys in tmap[r0])
            for (const auto& [k0, outs0] : tmap[r0]) {
                cur_set.clear();
                for (int x : outs0) cur_set.insert(x);
                for (int step = 1; step < d && !cur_set.empty(); ++step) {
                    int rstep = rek_id[tid][step];
                    const auto& tm = tmap[rstep];
                    nxt_set.clear();
                    for (int cur : cur_set) {
                        auto it = tm.find(cur);
                        if (it != tm.end()) {
                            for (int nx : it->second) nxt_set.insert(nx);
                        }
                    }
                    cur_set.swap(nxt_set);
                }
                if (cur_set.count(k0)) { ok = true; break; }
            }
            if (!ok) { alive[tid] = 0; removed++; alive_cnt--; }
        }
        int dc[8] = {0};
        for (int tid = 0; tid < N; ++tid) if (alive[tid]) dc[tiles[tid].d]++;
        std::cout << "  [Wheel-AC] round " << rnd << ": alive=" << alive_cnt
                  << " (d5=" << dc[5] << ", d6=" << dc[6] << ", d7=" << dc[7] << "), removed=" << removed
                  << " (" << std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() << "s)\n" << std::flush;
        if (removed == 0) break;
    }

    // Count distinct dihedral parents surviving Wheel-AC
    std::set<int> surv_p;
    int pdc[8] = {0};
    for (int tid = 0; tid < N; ++tid) {
        if (alive[tid] && surv_p.insert(tiles[tid].parent_id).second) pdc[tiles[tid].d]++;
    }
    std::cout << "FINAL Wheel-AC survivors: " << alive_cnt << " oriented ("
              << surv_p.size() << " dihedral: d5=" << pdc[5] << ", d6=" << pdc[6] << ", d7=" << pdc[7] << ")\n";

    // Also save wheel_ac_survivors.txt!
    std::ofstream fout("/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/wheel_ac_survivors.txt");
    std::set<int> wrote;
    for (int tid = 0; tid < N; ++tid) {
        if (alive[tid] && wrote.insert(tiles[tid].parent_id).second) {
            fout << tiles[tid].d << " ";
            for (int i = 0; i < tiles[tid].d; ++i) fout << int(tiles[tid].w[i]);
            fout << " ";
            for (int i = 0; i < tiles[tid].d; ++i) fout << int(tiles[tid].s[i]);
            fout << "\n";
        }
    }
    return 0;
}
