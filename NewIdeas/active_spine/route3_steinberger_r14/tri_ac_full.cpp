// Fast unit-test + Edge/Triangle/Wheel Arc-Consistency on 189-support AND full 196,858 surviving 2-balls.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

struct Tile {
    int d;
    std::array<uint8_t, 7> w;
    std::array<uint8_t, 7> s;
    int parent_id; // index in input file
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
    return pack_edge(
        d,
        t.w[i],
        t.w[(i + d - 1) % d],
        t.w[(i + 1) % d],
        t.s[(i + d - 1) % d],
        t.s[i],
        t.w[(i + d - 2) % d],
        t.w[(i + 2) % d]
    );
}

static inline EdgeKey rev_edge(EdgeKey e) {
    int v[8];
    for (int i = 7; i >= 0; --i) { v[i] = int(e & 0xF); e >>= 4; }
    // (d_v, d_u, w_L, w_R, w_LL, w_RR, s_L, s_R)
    return pack_edge(v[1], v[0], v[3], v[2], v[7], v[6], v[5], v[4]);
}

static std::pair<std::string, std::string> canon_rot(int d, const std::array<uint8_t, 7>& w, const std::array<uint8_t, 7>& s) {
    std::pair<std::string, std::string> best;
    bool first = true;
    for (int r = 0; r < d; ++r) {
        std::string ws(d, '0'), ss(d, '0');
        for (int i = 0; i < d; ++i) {
            ws[i] = char('0' + w[(i + r) % d]);
            ss[i] = char('0' + s[(i + r) % d]);
        }
        auto cur = std::make_pair(ws, ss);
        if (first || cur < best) { best = cur; first = false; }
    }
    return best;
}

// Unit test on a real planar triangulation (e.g. icosahedron, and an edge-flipped / subdivided {5,6,7} sphere)
// Extracts all vertex 2-balls from a CCW rotation system and verifies EVERY triangle satisfies our exact check!
static void unit_test_triangulation(const std::vector<std::vector<int>>& rot, const std::string& name) {
    int V = (int)rot.size();
    std::vector<int> deg(V);
    for (int u = 0; u < V; ++u) deg[u] = (int)rot[u].size();

    // Build position lookup: pos[u][v] = index of v in rot[u]
    std::vector<std::unordered_map<int, int>> pos(V);
    for (int u = 0; u < V; ++u)
        for (int i = 0; i < deg[u]; ++i) pos[u][rot[u][i]] = i;

    // Verify triangulation consistency: for each directed edge u -> v = rot[u][i],
    // let x = rot[u][i+1]. Then around v, x must precede u: rot[v][pos[v][u] - 1] == x!
    for (int u = 0; u < V; ++u) {
        for (int i = 0; i < deg[u]; ++i) {
            int v = rot[u][i];
            int x = rot[u][(i + 1) % deg[u]];
            int iv = pos[v].at(u);
            assert(rot[v][(iv + deg[v] - 1) % deg[v]] == x);
            int ix = pos[x].at(u);
            assert(rot[x][(ix + 1) % deg[x]] == v);
        }
    }

    // Extract 2-ball Tile for each vertex u
    std::vector<Tile> tiles(V);
    for (int u = 0; u < V; ++u) {
        int d = deg[u];
        tiles[u].d = d;
        for (int i = 0; i < d; ++i) {
            int v = rot[u][i];
            int x = rot[u][(i + 1) % d];
            tiles[u].w[i] = uint8_t(deg[v]);
            // s[i] is opposite u across edge (v, x): around v, x is at (pos[v][u]-1), so opposite u across (v, x) is rot[v][pos[v][u]-2]!
            int iv = pos[v].at(u);
            int q = rot[v][(iv + deg[v] - 2) % deg[v]];
            // Double check from x's side: around x, v is at (pos[x][u]+1), so opposite u across (x, v) is rot[x][pos[x][u]+2]!
            int ix = pos[x].at(u);
            int q2 = rot[x][(ix + 2) % deg[x]];
            assert(q == q2);
            tiles[u].s[i] = uint8_t(deg[q]);
        }
    }

    // Check EVERY edge and EVERY triangle satisfies our exact edge_tuple / rev_edge / triangle closure rules!
    int edge_checks = 0, tri_checks = 0;
    for (int u = 0; u < V; ++u) {
        int du = deg[u];
        for (int iu = 0; iu < du; ++iu) {
            int v = rot[u][iu];
            int x = rot[u][(iu + 1) % du];
            int iv = pos[v].at(u);
            int ix = pos[x].at(u);
            int dv = deg[v], dx = deg[x];
            EdgeKey e_uv = edge_tuple(tiles[u], iu);
            EdgeKey e_vu = edge_tuple(tiles[v], iv);
            assert(e_uv == rev_edge(e_vu));
            edge_checks++;

            EdgeKey e_ux = edge_tuple(tiles[u], (iu + 1) % du);
            EdgeKey e_xu = edge_tuple(tiles[x], ix);
            assert(e_ux == rev_edge(e_xu));

            EdgeKey e_vx = edge_tuple(tiles[v], (iv + dv - 1) % dv);
            EdgeKey e_xv = edge_tuple(tiles[x], (ix + 1) % dx);
            assert(e_vx == rev_edge(e_xv));
            tri_checks++;
        }
    }
    std::cout << "[UNIT TEST PASS] " << name << ": V=" << V << ", edge_checks=" << edge_checks << ", tri_checks=" << tri_checks << "\n";
}

// Build a real {5,6,7} triangulation by starting from icosahedron and doing vertex-splits / Goldberg subdivision + flips
static std::vector<std::vector<int>> make_icosahedron() {
    // 12 vertices, all deg 5, consistent CCW rotation system
    return {
        {1, 2, 3, 4, 5},         // 0 (north pole)
        {0, 5, 10, 6, 2},        // 1
        {0, 1, 6, 7, 3},         // 2
        {0, 2, 7, 8, 4},         // 3
        {0, 3, 8, 9, 5},         // 4
        {0, 4, 9, 10, 1},        // 5
        {1, 10, 11, 7, 2},       // 6
        {2, 6, 11, 8, 3},        // 7
        {3, 7, 11, 9, 4},        // 8
        {4, 8, 11, 10, 5},       // 9
        {5, 9, 11, 6, 1},        // 10
        {6, 10, 9, 8, 7}         // 11 (south pole)
    };
}

// Subdivide every edge of a triangulation (4x faces -> Goldberg (2,0)), all new vertices have deg 6!
static std::vector<std::vector<int>> subdivide_triangulation(const std::vector<std::vector<int>>& rot) {
    int V = (int)rot.size();
    std::map<std::pair<int,int>, int> mid;
    int next_v = V;
    for (int u = 0; u < V; ++u) {
        for (int v : rot[u]) {
            auto key = std::make_pair(std::min(u, v), std::max(u, v));
            if (!mid.count(key)) mid[key] = next_v++;
        }
    }
    int V2 = next_v;
    std::vector<std::vector<int>> rot2(V2);
    // Original vertices keep same degree, neighbors become edge midpoints
    for (int u = 0; u < V; ++u) {
        for (int v : rot[u]) rot2[u].push_back(mid[{std::min(u, v), std::max(u, v)}]);
    }
    // Midpoint m(u, v): has 6 neighbors in CCW order.
    // Find left & right vertices of u->v:
    std::vector<std::unordered_map<int, int>> pos(V);
    for (int u = 0; u < V; ++u)
        for (int i = 0; i < (int)rot[u].size(); ++i) pos[u][rot[u][i]] = i;
    for (auto& [e, m] : mid) {
        int u = e.first, v = e.second;
        int du = (int)rot[u].size();
        int i = pos[u][v];
        int wL = rot[u][(i + 1) % du];
        int wR = rot[u][(i + du - 1) % du];
        int m_uwR = mid[{std::min(u, wR), std::max(u, wR)}];
        int m_vwR = mid[{std::min(v, wR), std::max(v, wR)}];
        int m_vwL = mid[{std::min(v, wL), std::max(v, wL)}];
        int m_uwL = mid[{std::min(u, wL), std::max(u, wL)}];
        // Standing at m(u,v): u is west, wR is south, v is east, wL is north -> CCW: u, m_uwR, m_vwR, v, m_vwL, m_uwL
        rot2[m] = {u, m_uwR, m_vwR, v, m_vwL, m_uwL};
    }
    return rot2;
}

// Flip an edge (u, v) in a triangulation (valid if opposite vertices wL != wR and not adjacent)
static void flip_edge(std::vector<std::vector<int>>& rot, int u, int v) {
    auto find_idx = [&](int a, int b) {
        for (int i = 0; i < (int)rot[a].size(); ++i) if (rot[a][i] == b) return i;
        assert(false); return -1;
    };
    int iu = find_idx(u, v);
    int du = (int)rot[u].size();
    int wL = rot[u][(iu + 1) % du];
    int wR = rot[u][(iu + du - 1) % du];
    int iv = find_idx(v, u);
    // Remove v from u, remove u from v
    rot[u].erase(rot[u].begin() + iu);
    rot[v].erase(rot[v].begin() + iv);
    // Insert wR into wL right between u and v (around wL: u is followed by v -> insert wR right after u!)
    int iwL_u = find_idx(wL, u);
    rot[wL].insert(rot[wL].begin() + iwL_u + 1, wR);
    // Insert wL into wR right between v and u (around wR: v is followed by u -> insert wL right after v!)
    int iwR_v = find_idx(wR, v);
    rot[wR].insert(rot[wR].begin() + iwR_v + 1, wL);
}

int main(int argc, char** argv) {
    // 1. Run unit tests on real triangulations (including {5,6,7} with flips!)
    auto ico = make_icosahedron();
    unit_test_triangulation(ico, "Icosahedron (all 5)");
    auto g42 = subdivide_triangulation(ico);
    unit_test_triangulation(g42, "Goldberg (2,0) V=42 {5,6}");
    // Flip a 6-6 edge to create {5,6,7} vertices!
    int fu = -1, fv = -1;
    for (int u = 0; u < (int)g42.size() && fu == -1; ++u) {
        if (g42[u].size() == 6) {
            for (int v : g42[u]) {
                if (g42[v].size() == 6) { fu = u; fv = v; break; }
            }
        }
    }
    flip_edge(g42, fu, fv);
    unit_test_triangulation(g42, "Flipped Goldberg V=42 {5,6,7}");

    // 2. Load ALL 196,858 surviving {5,6,7} 2-balls and run Edge-AC + Triangle-AC!
    std::string surv_path = "/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/dissipation/race_to_corners/team_south/west_crossover/surviving_567_2balls.txt";
    auto t0 = std::chrono::steady_clock::now();
    std::ifstream fin(surv_path);
    assert(fin);

    std::vector<Tile> tiles;
    tiles.reserve(400000);
    int d_in;
    std::string ws, ss;
    int parent_id = 0;
    while (fin >> d_in >> ws >> ss) {
        std::array<uint8_t, 7> w{}, s{}, mw{}, ms{};
        for (int i = 0; i < d_in; ++i) {
            w[i] = uint8_t(ws[i] - '0');
            s[i] = uint8_t(ss[i] - '0');
        }
        for (int k = 0; k < d_in; ++k) {
            mw[k] = w[(d_in - k) % d_in];
            ms[k] = s[(2 * d_in - k - 1) % d_in];
        }
        auto c1 = canon_rot(d_in, w, s);
        auto c2 = canon_rot(d_in, mw, ms);
        bool achiral = (c1 == c2);
        tiles.push_back({d_in, w, s, parent_id, achiral});
        if (!achiral) {
            tiles.push_back({d_in, mw, ms, parent_id, false});
        }
        parent_id++;
    }
    int N = (int)tiles.size();
    std::cout << "\nLoaded " << parent_id << " dihedral surviving 2-balls -> " << N << " oriented tiles in "
              << std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() << "s\n";

    // Build edge index: EdgeKey -> list of (tid, slot)
    std::unordered_map<EdgeKey, std::vector<uint32_t>> by_edge;
    by_edge.reserve(1 << 20);
    // Pack (tid, slot) into uint32_t: (tid << 3) | slot
    std::vector<std::array<EdgeKey, 7>> tile_ekey(N);
    std::vector<std::array<EdgeKey, 7>> tile_rekey(N);
    for (int tid = 0; tid < N; ++tid) {
        for (int i = 0; i < tiles[tid].d; ++i) {
            EdgeKey ek = edge_tuple(tiles[tid], i);
            tile_ekey[tid][i] = ek;
            tile_rekey[tid][i] = rev_edge(ek);
            by_edge[ek].push_back((uint32_t(tid) << 3) | uint32_t(i));
        }
    }
    std::cout << "Distinct directed 8-tuple edge keys: " << by_edge.size() << "\n";

    // Edge Arc-Consistency
    std::vector<uint8_t> alive(N, 1);
    int alive_cnt = N;
    for (int rnd = 1; ; ++rnd) {
        int removed = 0;
        for (int tid = 0; tid < N; ++tid) {
            if (!alive[tid]) continue;
            bool ok = true;
            for (int i = 0; i < tiles[tid].d; ++i) {
                auto it = by_edge.find(tile_rekey[tid][i]);
                if (it == by_edge.end()) { ok = false; break; }
                bool any = false;
                for (uint32_t code : it->second) {
                    if (alive[code >> 3]) { any = true; break; }
                }
                if (!any) { ok = false; break; }
            }
            if (!ok) { alive[tid] = 0; removed++; alive_cnt--; }
        }
        std::cout << "  [Full 196k] Edge-AC round " << rnd << ": alive=" << alive_cnt << ", removed=" << removed << "\n";
        if (removed == 0) break;
    }

    // Triangle Arc-Consistency!
    // Pre-build corner compatibility faster:
    // Actually for each corner (tid, iu), we need SOME (tv, iv) in by_edge[rekey(tid, iu)] (alive)
    // and SOME (tx, ix) in by_edge[rekey(tid, (iu+1)%du)] (alive)
    // such that ekey(tv, (iv-1)%dv) == rekey(tx, (ix+1)%dx)!
    // Notice we can check this in O(|cands_v| + |cands_x|) using a tiny hash set of ekey(tv, (iv-1)%dv)!!
    // WAIT A SECOND! That's SO MUCH FASTER than nested loops!!
    // Let's double check:
    //   tv -> tx is slot (iv - 1) % dv, edge key E_vx = tile_ekey[tv][(iv - 1) % dv].
    //   tx -> tv is slot (ix + 1) % dx, reverse edge key R_xv = tile_rekey[tx][(ix + 1) % dx].
    //   They match IFF E_vx == R_xv!!
    //   So we just intersect { tile_ekey[tv][(iv-1)%dv] : (tv,iv) in cands_v } with { tile_rekey[tx][(ix+1)%dx] : (tx,ix) in cands_x }!!
    //   That is O(|cands_v| + |cands_x|) per corner!!
    std::vector<EdgeKey> buf_v, buf_x;
    for (int rnd = 1; ; ++rnd) {
        int removed = 0;
        for (int tid = 0; tid < N; ++tid) {
            if (!alive[tid]) continue;
            int du = tiles[tid].d;
            bool ok = true;
            for (int iu = 0; iu < du; ++iu) {
                int iu2 = (iu + 1) % du;
                const auto& cv = by_edge[tile_rekey[tid][iu]];
                const auto& cx = by_edge[tile_rekey[tid][iu2]];
                buf_v.clear();
                for (uint32_t code : cv) {
                    int tv = code >> 3, iv = code & 7;
                    if (!alive[tv]) continue;
                    int dv = tiles[tv].d;
                    buf_v.push_back(tile_ekey[tv][(iv + dv - 1) % dv]);
                }
                if (buf_v.empty()) { ok = false; break; }
                buf_x.clear();
                for (uint32_t code : cx) {
                    int tx = code >> 3, ix = code & 7;
                    if (!alive[tx]) continue;
                    int dx = tiles[tx].d;
                    buf_x.push_back(tile_rekey[tx][(ix + 1) % dx]);
                }
                if (buf_x.empty()) { ok = false; break; }
                // Check intersection of buf_v and buf_x
                std::sort(buf_v.begin(), buf_v.end());
                bool match = false;
                for (EdgeKey k : buf_x) {
                    if (std::binary_search(buf_v.begin(), buf_v.end(), k)) { match = true; break; }
                }
                if (!match) { ok = false; break; }
            }
            if (!ok) { alive[tid] = 0; removed++; alive_cnt--; }
        }
        int dc[8] = {0};
        for (int tid = 0; tid < N; ++tid) if (alive[tid]) dc[tiles[tid].d]++;
        std::cout << "  [Full 196k] Triangle-AC round " << rnd << ": alive=" << alive_cnt << " (d5=" << dc[5]
                  << ", d6=" << dc[6] << ", d7=" << dc[7] << "), removed=" << removed << "\n" << std::flush;
        if (removed == 0) break;
    }

    // Count distinct dihedral parents surviving Triangle-AC
    std::set<int> surv_parents;
    int pdc[8] = {0};
    for (int tid = 0; tid < N; ++tid) {
        if (alive[tid]) {
            if (surv_parents.insert(tiles[tid].parent_id).second) pdc[tiles[tid].d]++;
        }
    }
    std::cout << "\nFINAL Full-196k Triangle-AC survivors: " << alive_cnt << " oriented tiles ("
              << surv_parents.size() << " dihedral: d5=" << pdc[5] << ", d6=" << pdc[6] << ", d7=" << pdc[7] << ") in "
              << std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() << "s\n";

    // Save surviving dihedral tiles for downstream search!
    if (argc >= 2) {
        std::ofstream fout(argv[1]);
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
        std::cout << "Wrote " << wrote.size() << " triangle-AC surviving dihedral tiles to " << argv[1] << "\n";
    }
    return 0;
}
