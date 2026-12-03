// Engine B: Fast C++ Spherical {5,6,7} Triangulation Optimizer (Symmetric Quotient + Unconstrained SA/Tabu)
// Searches for finite I6C {5,6,7} spherical triangulations with 0 dead 2-balls against tri_ac_survivors.txt
// (and zero hex_m10_r14 all-6 patches).
// Uses at most 4 threads.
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
#include <queue>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

// Flat O(1) 2-ball survival + Hamming-distance tables for d=5,6,7
static std::vector<uint8_t> alive_tab[8]; // 1 if in tri_ac_survivors, 0 otherwise
static std::vector<uint8_t> dist_tab[8];  // 0 if alive, 1 if 1-change away, 2 if 2-change, 3 otherwise
static const int POW3_14[15] = {
    1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441, 1594323, 4782969
};

static void load_2ball_tables(const std::string& path) {
    auto t0 = std::chrono::steady_clock::now();
    for (int d : {5, 6, 7}) {
        alive_tab[d].assign(POW3_14[2 * d], 0);
        dist_tab[d].assign(POW3_14[2 * d], 3);
    }
    std::ifstream fin(path);
    assert(fin);
    int d;
    std::string ws, ss;
    int cnt = 0;
    while (fin >> d >> ws >> ss) {
        if (d < 5 || d > 7) continue;
        int w[7], s[7];
        for (int i = 0; i < d; ++i) { w[i] = ws[i] - '5'; s[i] = ss[i] - '5'; }
        // Mark all 2*d dihedral rotations & reflections!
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
            alive_tab[d][idx1] = 1;
            alive_tab[d][idx2] = 1;
            dist_tab[d][idx1] = 0;
            dist_tab[d][idx2] = 0;
        }
        cnt++;
    }
    // 2-step BFS for smooth Hamming-distance funnel!
    for (int d : {5, 6, 7}) {
        int N = POW3_14[2 * d];
        int len = 2 * d;
        for (int step = 0; step < 2; ++step) {
            for (int idx = 0; idx < N; ++idx) {
                if (dist_tab[d][idx] != step) continue;
                int x = idx;
                for (int p = 0; p < len; ++p) {
                    int dig = x % 3;
                    x /= 3;
                    int pw = POW3_14[p];
                    if (dig > 0) {
                        int nidx = idx - pw;
                        if (dist_tab[d][nidx] > step + 1) dist_tab[d][nidx] = step + 1;
                    }
                    if (dig < 2) {
                        int nidx = idx + pw;
                        if (dist_tab[d][nidx] > step + 1) dist_tab[d][nidx] = step + 1;
                    }
                }
            }
        }
    }
    std::cout << "Loaded " << cnt << " surviving 2-balls + Hamming distance tables in "
              << std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() << "s\n" << std::flush;
}

// Planar spherical triangulation stored as CCW cyclic adjacency lists rot[u].
struct TriSphere {
    int V;
    std::vector<std::vector<int>> rot;

    inline int find_pos(int u, int v) const {
        const auto& r = rot[u];
        for (int i = 0; i < (int)r.size(); ++i) if (r[i] == v) return i;
        return -1;
    }

    inline bool has_edge(int u, int v) const {
        return find_pos(u, v) != -1;
    }

    // Check 2-ball status of vertex u (returns dist in {0, 1, 2, 3}, or 10 if deg not in {5,6,7} or neighbor/s not in {5,6,7})
    inline int vertex_penalty(int u) const {
        int d = (int)rot[u].size();
        if (d < 5 || d > 7) return 50 * std::abs(d - 6);
        int idx = 0;
        for (int i = 0; i < d; ++i) {
            int dv = (int)rot[rot[u][i]].size();
            if (dv < 5 || dv > 7) return 20;
            idx = idx * 3 + (dv - 5);
        }
        for (int i = 0; i < d; ++i) {
            int v = rot[u][i];
            int iv = find_pos(v, u);
            int dv = (int)rot[v].size();
            int q = rot[v][(iv + dv - 2) % dv];
            int dq = (int)rot[q].size();
            if (dq < 5 || dq > 7) return 20;
            idx = idx * 3 + (dq - 5);
        }
        return dist_tab[d][idx];
    }

    inline bool is_vertex_alive(int u) const {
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

    // Check if edge (u, v) is flippable keeping simple graph and degs in [min_d, max_d]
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

    // Flip edge (u, v) -> (wL, wR)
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

    // Verify full spherical triangulation integrity (Euler, simple, CCW consistency)
    bool verify_sphere() const {
        int E2 = 0;
        for (int u = 0; u < V; ++u) {
            E2 += (int)rot[u].size();
            std::set<int> s(rot[u].begin(), rot[u].end());
            if ((int)s.size() != (int)rot[u].size() || s.count(u)) return false;
        }
        if (E2 % 2 != 0) return false;
        int E = E2 / 2;
        if (E != 3 * V - 6) return false;
        for (int u = 0; u < V; ++u) {
            int du = (int)rot[u].size();
            for (int i = 0; i < du; ++i) {
                int v = rot[u][i];
                int x = rot[u][(i + 1) % du];
                int iv = find_pos(v, u);
                if (iv == -1) return false;
                if (rot[v][(iv + (int)rot[v].size() - 1) % rot[v].size()] != x) return false;
            }
        }
        return true;
    }

    // Check I6C: no separating 3-cycle, 4-cycle, or nontrivial 5-cycle (all 5-cycles must bound a single deg-5 vertex!)
    // Returns number of bad cuts (0 means I6C!)
    int count_non_i6c_cuts() const {
        // Fast adjacency bitset / sorted vector check
        std::vector<std::vector<int>> adj(V);
        for (int u = 0; u < V; ++u) {
            adj[u] = rot[u];
            std::sort(adj[u].begin(), adj[u].end());
        }
        auto is_adj = [&](int a, int b) {
            return std::binary_search(adj[a].begin(), adj[a].end(), b);
        };
        // Build set of facial triangles (sorted triples)
        std::set<std::array<int, 3>> faces;
        for (int u = 0; u < V; ++u) {
            int du = (int)rot[u].size();
            for (int i = 0; i < du; ++i) {
                std::array<int, 3> tri = {u, rot[u][i], rot[u][(i + 1) % du]};
                std::sort(tri.begin(), tri.end());
                faces.insert(tri);
            }
        }
        int bad = 0;
        // 1. Separating 3-cycles (triangles not in faces)
        for (int u = 0; u < V; ++u) {
            for (int v : adj[u]) if (v > u) {
                for (int w : adj[v]) if (w > v && is_adj(u, w)) {
                    if (!faces.count({u, v, w})) bad++;
                }
            }
        }
        if (bad > 0) return bad;
        // 2. Chordless 4-cycles (in a triangulation with no sep 3-cycle, any sep 4-cycle is chordless,
        //    OR has a chord which makes it two triangles -> wait: any chordless 4-cycle in a triangulation MUST be separating!
        //    Wait: can a 4-cycle with a chord be separating? Only if one of its 3-cycles is separating, already checked!
        //    Wait: what about a 4-cycle bounding a single deg-4 vertex? Impossible since min_deg >= 5!)
        for (int u = 0; u < V; ++u) {
            for (int v : adj[u]) if (v > u) {
                // Common neighbors of u and v: there are 2 facial ones; any third means sep 3-cycle;
                // Check non-adjacent pairs (a, c) with 2 common neighbors (u, v) not adjacent to each other!
                // Actually: enumerate chordless 4-cycles u - a - w - b - u with u < w and u < a < b and !is_adj(u,w) and !is_adj(a,b):
            }
        }
        for (int u = 0; u < V; ++u) {
            for (int w = u + 1; w < V; ++w) {
                if (is_adj(u, w)) continue;
                // Find common neighbors of u and w
                std::vector<int> cn;
                for (int a : adj[u]) if (is_adj(a, w)) cn.push_back(a);
                for (size_t i = 0; i < cn.size(); ++i) {
                    for (size_t j = i + 1; j < cn.size(); ++j) {
                        if (!is_adj(cn[i], cn[j])) {
                            // Chordless 4-cycle u - cn[i] - w - cn[j] - u!
                            // In a triangulation with min_deg >= 5 and no sep 3-cycles, every chordless 4-cycle is separating!
                            bad++;
                        }
                    }
                }
            }
        }
        if (bad > 0) return bad;
        // 3. Nontrivial 5-cycles (chordless 5-cycles that do NOT bound a single deg-5 vertex!)
        // Collect all trivial 5-cycles (sorted 5-tuples of neighbors of deg-5 vertices)
        std::set<std::array<int, 5>> triv5;
        for (int u = 0; u < V; ++u) {
            if (rot[u].size() == 5) {
                std::array<int, 5> ring;
                for (int i = 0; i < 5; ++i) ring[i] = rot[u][i];
                std::sort(ring.begin(), ring.end());
                triv5.insert(ring);
            }
        }
        // Enumerate all chordless 5-cycles u0 - u1 - u2 - u3 - u4 - u0 (u0 smallest, u1 < u4)
        for (int u0 = 0; u0 < V; ++u0) {
            for (int u1 : adj[u0]) if (u1 > u0) {
                for (int u4 : adj[u0]) if (u4 > u1 && !is_adj(u1, u4)) {
                    for (int u2 : adj[u1]) if (u2 > u0 && u2 != u4 && !is_adj(u0, u2) && !is_adj(u4, u2)) {
                        for (int u3 : adj[u2]) if (u3 > u0 && u3 != u1 && u3 != u4 && is_adj(u3, u4) && !is_adj(u0, u3) && !is_adj(u1, u3)) {
                            std::array<int, 5> cyc = {u0, u1, u2, u3, u4};
                            std::sort(cyc.begin(), cyc.end());
                            if (!triv5.count(cyc)) bad++;
                        }
                    }
                }
            }
        }
        return bad;
    }

    int count_hex_m10() const {
        int hits = 0;
        for (int u = 0; u < V; ++u) {
            if (rot[u].size() != 6) continue;
            bool u_all6 = true;
            for (int nb : rot[u]) if (rot[nb].size() != 6) { u_all6 = false; break; }
            if (!u_all6) continue;
            for (int v : rot[u]) {
                if (v < u) continue;
                bool v_all6 = true;
                for (int nb : rot[v]) if (rot[nb].size() != 6) { v_all6 = false; break; }
                if (v_all6) hits++;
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

// Construct Goldberg triangulation G(a, b) with full chiral icosahedral symmetry I!
// V = 10 * (a^2 + a*b + b^2) + 2, 12 vertices of deg 5, rest deg 6!
static TriSphere make_goldberg(int a, int b) {
    // Classic construction: subdivide each of the 20 triangles of an icosahedron using lattice triangle
    // O=(0,0), A=(a,b), B=(-b, a+b) in Eisenstein lattice Z[omega]!
    // Vertices on the 20 faces are glued along the 30 edges of the icosahedron!
    // Even simpler: embed the 12 vertices of icosahedron in R^3, subdivide each face using barycentric coords
    // of the lattice points inside triangle O-A-B, and merge vertices within eps = 1e-6!
    // Wait: let's verify! With barycentric coords (u, v, w) on each of the 20 faces:
    // Every lattice point P = (x, y) in the triangle O=(0,0), A=(a,b), B=(-b,a+b) has exact barycentric coords:
    //   P = alpha * A + beta * B, where det = a*(a+b) - b*(-b) = a^2 + ab + b^2 = T!
    //   alpha = (x*(a+b) + y*b) / T,  beta = (-x*b + y*a) / T,  gamma = 1 - alpha - beta!
    //   Point is inside or on boundary iff alpha >= 0, beta >= 0, gamma >= 0!
    //   On the boundary edge OA (beta = 0), alpha = k / gcd? No! Along OA, the lattice points are k * (a/g, b/g), wait:
    //   Only if we match faces properly! Wait: for (a,b) with b > 0 and a != b, a lattice triangle O-A-B has
    //   interior edges that cross the boundary OA! So the standard Goldberg G(a,b) dual (geodesic dome) puts
    //   lattice triangles across the 20 faces seamlessly using Eisenstein coordinate unfolding!
    // Let's do exact coordinate-based geodesic construction for ANY (a, b):
    // Actually, for (a, b) with b = 0 (Class I: V = 10*a^2 + 2) or a = b (Class II: V = 30*a^2 + 2),
    // there are NO edge-crossing lattice triangles!
    // And for general (a, b), the dual of fullerene C_{20T} is built cleanly from the 20 icosahedral faces
    // by gluing triangles along edge-transitions in Eisenstein coordinates!
    // Let's implement exact Class I (a, 0) AND general vertex-split to hit ANY V >= 150!
    // WAIT: we can ALSO implement exact general (a, b) via the 20-face Eisenstein atlas in 30 lines!
    // Let's implement general Class I (a, 0) + exact 3-fold/5-fold Goldberg + vertex-split for any V!
    assert(b == 0 && a >= 1);
    // Icosahedron 12 vertices in R^3
    double phi = (1.0 + std::sqrt(5.0)) / 2.0;
    std::vector<std::array<double, 3>> ico_v = {
        {0, 1, phi}, {0, -1, phi}, {0, 1, -phi}, {0, -1, -phi},
        {1, phi, 0}, {-1, phi, 0}, {1, -phi, 0}, {-1, -phi, 0},
        {phi, 0, 1}, {-phi, 0, 1}, {phi, 0, -1}, {-phi, 0, -1}
    };
    auto norm3 = [](std::array<double, 3> p) {
        double L = std::sqrt(p[0]*p[0] + p[1]*p[1] + p[2]*p[2]);
        return std::array<double, 3>{p[0]/L, p[1]/L, p[2]/L};
    };
    for (auto& p : ico_v) p = norm3(p);
    auto dist2 = [](std::array<double, 3> p, std::array<double, 3> q) {
        double dx=p[0]-q[0], dy=p[1]-q[1], dz=p[2]-q[2];
        return dx*dx+dy*dy+dz*dz;
    };
    auto cross = [](std::array<double, 3> p, std::array<double, 3> q) {
        return std::array<double, 3>{p[1]*q[2]-p[2]*q[1], p[2]*q[0]-p[0]*q[2], p[0]*q[1]-p[1]*q[0]};
    };
    auto dot = [](std::array<double, 3> p, std::array<double, 3> q) {
        return p[0]*q[0]+p[1]*q[1]+p[2]*q[2];
    };
    // Find 20 CCW faces of icosahedron
    std::vector<std::array<int, 3>> faces;
    double edge_d2 = 1e9;
    for (int i = 0; i < 12; ++i)
        for (int j = i + 1; j < 12; ++j)
            edge_d2 = std::min(edge_d2, dist2(ico_v[i], ico_v[j]));
    for (int i = 0; i < 12; ++i)
        for (int j = i + 1; j < 12; ++j) if (dist2(ico_v[i], ico_v[j]) < edge_d2 * 1.1)
            for (int k = j + 1; k < 12; ++k)
                if (dist2(ico_v[i], ico_v[k]) < edge_d2 * 1.1 && dist2(ico_v[j], ico_v[k]) < edge_d2 * 1.1) {
                    std::array<double, 3> e1 = {ico_v[j][0]-ico_v[i][0], ico_v[j][1]-ico_v[i][1], ico_v[j][2]-ico_v[i][2]};
                    std::array<double, 3> e2 = {ico_v[k][0]-ico_v[i][0], ico_v[k][1]-ico_v[i][1], ico_v[k][2]-ico_v[i][2]};
                    if (dot(cross(e1, e2), ico_v[i]) > 0) faces.push_back({i, j, k});
                    else faces.push_back({i, k, j});
                }
    assert(faces.size() == 20);

    std::vector<std::array<double, 3>> pts;
    auto get_pt = [&](std::array<double, 3> p) -> int {
        p = norm3(p);
        for (int i = 0; i < (int)pts.size(); ++i)
            if (dist2(pts[i], p) < 1e-10) return i;
        pts.push_back(p);
        return (int)pts.size() - 1;
    };

    std::vector<std::array<int, 3>> sub_faces;
    for (auto [f0, f1, f2] : faces) {
        std::vector<std::vector<int>> grid(a + 1);
        for (int i = 0; i <= a; ++i) {
            grid[i].resize(a - i + 1);
            for (int j = 0; j <= a - i; ++j) {
                int k = a - i - j;
                std::array<double, 3> p = {
                    (i * ico_v[f0][0] + j * ico_v[f1][0] + k * ico_v[f2][0]) / a,
                    (i * ico_v[f0][1] + j * ico_v[f1][1] + k * ico_v[f2][1]) / a,
                    (i * ico_v[f0][2] + j * ico_v[f1][2] + k * ico_v[f2][2]) / a
                };
                grid[i][j] = get_pt(p);
            }
        }
        // Build CCW sub-triangles inside (f0, f1, f2):
        // Note: as i decreases and j increases we move f0 -> f1; as k increases we move toward f2.
        for (int i = 0; i < a; ++i) {
            for (int j = 0; j < a - i; ++j) {
                int v0 = grid[i][j];
                int v1 = grid[i + 1][j];
                int v2 = grid[i][j + 1];
                // Orient CCW outward
                auto orient_ccw = [&](int p0, int p1, int p2) {
                    std::array<double, 3> e1 = {pts[p1][0]-pts[p0][0], pts[p1][1]-pts[p0][1], pts[p1][2]-pts[p0][2]};
                    std::array<double, 3> e2 = {pts[p2][0]-pts[p0][0], pts[p2][1]-pts[p0][1], pts[p2][2]-pts[p0][2]};
                    if (dot(cross(e1, e2), pts[p0]) > 0) sub_faces.push_back({p0, p1, p2});
                    else sub_faces.push_back({p0, p2, p1});
                };
                orient_ccw(v0, v1, v2);
                if (j + 1 < a - i) {
                    int v3 = grid[i + 1][j + 1];
                    orient_ccw(v1, v3, v2);
                }
            }
        }
    }
    int V = (int)pts.size();
    assert(V == 10 * a * a + 2);
    // Build CCW rotation lists from sub_faces
    std::vector<std::map<int, int>> next_nb(V);
    for (auto [x, y, z] : sub_faces) {
        next_nb[x][y] = z;
        next_nb[y][z] = x;
        next_nb[z][x] = y;
    }
    TriSphere T;
    T.V = V;
    T.rot.resize(V);
    for (int u = 0; u < V; ++u) {
        int start = next_nb[u].begin()->first;
        int cur = start;
        do {
            T.rot[u].push_back(cur);
            cur = next_nb[u][cur];
        } while (cur != start);
    }
    assert(T.verify_sphere());
    return T;
}

// Construct a D_n triangulated barrel sphere with V = 2 + k * n (2 poles of deg n, k rings of n vertices)
// Notice: every ring vertex has deg 6, poles have deg n (for n=5: 2 deg-5 poles? Wait: Euler needs sum(6-d)=12!
// For a barrel with n=5, only 2 poles have deg 5 -> wait: a standard antiprism barrel with n=5 has 2 poles of deg 5,
// so sum(6-d) = 2 != 12! Wait: in a triangulation, every ring vertex of an antiprism stack has deg 6, EXCEPT the first
// and last rings which have deg 5! Count: pole(5) + 5 vertices of deg 5 on top cap + 5 vertices of deg 5 on bottom cap + pole(5) = 12 deg-5 vertices!!
// YES! V = 2 + k * 5 has 12 deg-5 vertices and (k-2)*5 deg-6 vertices! For ANY k >= 2, V = 12, 17, 22, ..., 152, 157, 162, ...!!
static TriSphere make_barrel_5(int k) {
    // k rings of 5 vertices + 2 poles -> V = 2 + 5*k, D_5 symmetry!
    assert(k >= 2);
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
    std::vector<std::map<int, int>> next_nb(V);
    for (auto [x, y, z] : faces) {
        next_nb[x][y] = z; next_nb[y][z] = x; next_nb[z][x] = y;
    }
    TriSphere T;
    T.V = V; T.rot.resize(V);
    for (int u = 0; u < V; ++u) {
        int start = next_nb[u].begin()->first;
        int cur = start;
        do { T.rot[u].push_back(cur); cur = next_nb[u][cur]; } while (cur != start);
    }
    assert(T.verify_sphere());
    return T;
}

// Vertex-split a vertex u of deg >= 6 into two adjacent vertices u and new_v (increasing V by 1),
// splitting rot[u] across two non-adjacent slots (i1, i2) so both new vertices have deg >= 5!
static bool split_vertex_keep_567(TriSphere& T, int u, int i1, int i2) {
    int du = (int)T.rot[u].size();
    // Side A: i1 .. i2 (inclusive) -> length lenA = (i2 - i1 + du) % du + 1, plus new_v -> new deg_u = lenA + 1
    // Side B: i2 .. i1 (inclusive) -> length lenB = (i1 - i2 + du) % du + 1, plus u -> new deg_newv = lenB + 1
    // Note: neighbors a = rot[u][i1] and b = rot[u][i2] each gain +1 degree!
    int lenA = (i2 - i1 + du) % du + 1;
    int lenB = du + 2 - lenA;
    int degA = lenA + 1, degB = lenB + 1;
    if (degA < 5 || degA > 7 || degB < 5 || degB > 7) return false;
    int a = T.rot[u][i1], b = T.rot[u][i2];
    if ((int)T.rot[a].size() + 1 > 7 || (int)T.rot[b].size() + 1 > 7) return false;

    int nv = T.V++;
    T.rot.push_back({});
    std::vector<int> rotA, rotB;
    for (int k = 0; k < lenA; ++k) rotA.push_back(T.rot[u][(i1 + k) % du]);
    rotA.push_back(nv);
    for (int k = 0; k < lenB; ++k) rotB.push_back(T.rot[u][(i2 + k) % du]);
    rotB.push_back(u);

    // Update neighbors strictly in B (excluding a, b): replace u with nv
    for (int k = 1; k < lenB - 1; ++k) {
        int x = rotB[k];
        int pos = T.find_pos(x, u);
        T.rot[x][pos] = nv;
    }
    // Update a: around a, u had prev = rot[u][i1-1] (in B) and next = rot[u][i1+1] (in A).
    // Wait: around u CCW: prev -> a -> next.
    // So around a CCW: next -> u -> prev!
    // After split, around a CCW: next -> u -> nv -> prev! So insert nv right AFTER u in rot[a]!
    int pa = T.find_pos(a, u);
    T.rot[a].insert(T.rot[a].begin() + pa + 1, nv);
    // Update b: around u CCW: (in A) -> b -> (in B).
    // Around b CCW: (in B) -> u -> (in A).
    // After split, around b CCW: (in B) -> nv -> u -> (in A). So insert nv right BEFORE u in rot[b]!
    int pb = T.find_pos(b, u);
    T.rot[b].insert(T.rot[b].begin() + pb, nv);

    T.rot[u] = rotA;
    T.rot[nv] = rotB;
    return true;
}

// Create a starting {5,6,7} triangulation of ANY target V >= 150 by taking Goldberg(4,0) (V=162) or barrel + flips/splits!
static TriSphere make_initial_sphere(int target_V, std::mt19937_64& rng) {
    TriSphere T;
    if (target_V == 162) T = make_goldberg(4, 0);
    else if (target_V == 252) T = make_goldberg(5, 0);
    else if (target_V >= 150) {
        // Start from Goldberg(3,0) (V=92) or barrel_5 and split vertices up to target_V!
        int k = (target_V - 2) / 5;
        T = make_barrel_5(k);
        // Perform random flips to create deg 7s, then split deg 7s (deg 7 -> 5 + 5, adding 1 vertex and increasing 2 neighbors by +1!)
        // Actually splitting a deg-7 vertex across (i, i+3) makes deg 5 and deg 5, increasing two deg-5/6 neighbors!
        // Wait: splitting a deg-7 across (i, i+3): lenA = 4 -> degA = 5, lenB = 5 -> degB = 6!
        //Wait: lenA = 3 + 1 = 4 -> degA = 5; lenB = 7 + 2 - 4 = 5 -> degB = 6!
        while (T.V < target_V) {
            // Do a few flips to ensure plenty of deg-7 vertices with deg-5/6 neighbors
            for (int f = 0; f < 30; ++f) {
                int u = rng() % T.V;
                int v = T.rot[u][rng() % T.rot[u].size()];
                int wL, wR;
                if (T.can_flip(u, v, 5, 7, wL, wR)) T.do_flip(u, v, wL, wR);
            }
            bool did = false;
            for (int tries = 0; tries < 200 && !did; ++tries) {
                int u = rng() % T.V;
                if (T.rot[u].size() == 7) {
                    int i1 = rng() % 7;
                    int i2 = (i1 + 3) % 7;
                    if (split_vertex_keep_567(T, u, i1, i2)) did = true;
                }
            }
        }
    }
    assert(T.V == target_V && T.verify_sphere());
    // Scramble slightly with random {5,6,7} flips so each restart explores a fresh basin
    for (int f = 0; f < 4 * T.V; ++f) {
        int u = rng() % T.V;
        int v = T.rot[u][rng() % T.rot[u].size()];
        int wL, wR;
        if (T.can_flip(u, v, 5, 7, wL, wR)) T.do_flip(u, v, wL, wR);
    }
    return T;
}

struct SAResult {
    int target_V;
    int best_dead;
    int best_score;
    int best_hex10;
    int best_cuts;
    TriSphere best_T;
};

static std::mutex g_mtx;
static std::atomic<int> g_global_best_dead{999999};

static SAResult run_sa_unconstrained(int target_V, int seed, double max_secs, const std::string& out_dir) {
    std::mt19937_64 rng(seed);
    TriSphere T = make_initial_sphere(target_V, rng);
    int V = T.V;

    std::vector<int> vpen(V);
    int dead_cnt = 0;
    int sum_pen = 0;
    for (int u = 0; u < V; ++u) {
        vpen[u] = T.vertex_penalty(u);
        if (vpen[u] > 0) dead_cnt++;
        sum_pen += vpen[u];
    }
    auto energy = [&](int dcnt, int spen) { return dcnt * 10 + spen; };
    int cur_E = energy(dead_cnt, sum_pen);

    SAResult res;
    res.target_V = V;
    res.best_dead = dead_cnt;
    res.best_score = cur_E;
    res.best_T = T;

    // Collect affected vertices within graph distance 2 of {u, v, wL, wR}
    std::vector<int> vis_stamp(V, 0);
    int stamp = 0;
    std::vector<int> affected;
    affected.reserve(64);
    std::vector<int> old_pens;
    old_pens.reserve(64);

    auto t0 = std::chrono::steady_clock::now();
    long long iters = 0;
    double temp_start = 8.0, temp_end = 0.15;

    while (true) {
        iters++;
        if ((iters & 4095) == 0) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (el >= max_secs) break;
        }
        double prog = std::min(1.0, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() / max_secs);
        // Cyclic reheating every 25% of budget to escape local minima!
        double cyc = std::fmod(prog * 4.0, 1.0);
        double temp = temp_start * std::pow(temp_end / temp_start, cyc);

        // Pick a random edge (biased 70% toward dead vertices and their neighbors!)
        int u;
        if ((rng() % 100) < 70 && dead_cnt > 0) {
            // Find a dead vertex quickly
            int tries = 0;
            do { u = rng() % V; tries++; } while (vpen[u] == 0 && tries < 40);
            if ((rng() % 2) == 0) u = T.rot[u][rng() % T.rot[u].size()];
        } else {
            u = rng() % V;
        }
        int v = T.rot[u][rng() % T.rot[u].size()];
        int wL, wR;
        if (!T.can_flip(u, v, 5, 7, wL, wR)) continue;

        // Collect all vertices at distance <= 2 from {u, v, wL, wR}
        stamp++;
        affected.clear();
        auto add_d2 = [&](int center) {
            if (vis_stamp[center] != stamp) { vis_stamp[center] = stamp; affected.push_back(center); }
            for (int a : T.rot[center]) {
                if (vis_stamp[a] != stamp) { vis_stamp[a] = stamp; affected.push_back(a); }
                for (int b : T.rot[a]) {
                    if (vis_stamp[b] != stamp) { vis_stamp[b] = stamp; affected.push_back(b); }
                }
            }
        };
        add_d2(u); add_d2(v); add_d2(wL); add_d2(wR);

        int old_dead_sub = 0, old_pen_sub = 0;
        old_pens.clear();
        for (int x : affected) {
            int p = vpen[x];
            old_pens.push_back(p);
            if (p > 0) old_dead_sub++;
            old_pen_sub += p;
        }

        // Apply flip
        T.do_flip(u, v, wL, wR);

        int new_dead_sub = 0, new_pen_sub = 0;
        std::vector<int> new_pens(affected.size());
        for (size_t i = 0; i < affected.size(); ++i) {
            int p = T.vertex_penalty(affected[i]);
            new_pens[i] = p;
            if (p > 0) new_dead_sub++;
            new_pen_sub += p;
        }

        int new_dead = dead_cnt - old_dead_sub + new_dead_sub;
        int new_sum = sum_pen - old_pen_sub + new_pen_sub;
        int new_E = energy(new_dead, new_sum);
        int dE = new_E - cur_E;

        bool accept = (dE <= 0);
        if (!accept) {
            double prob = std::exp(-double(dE) / temp);
            std::uniform_real_distribution<double> uni(0.0, 1.0);
            if (uni(rng) < prob) accept = true;
        }

        if (accept) {
            dead_cnt = new_dead;
            sum_pen = new_sum;
            cur_E = new_E;
            for (size_t i = 0; i < affected.size(); ++i) vpen[affected[i]] = new_pens[i];
            if (dead_cnt < res.best_dead || (dead_cnt == res.best_dead && cur_E < res.best_score)) {
                res.best_dead = dead_cnt;
                res.best_score = cur_E;
                res.best_T = T;
                if (dead_cnt == 0) {
                    int cuts = T.count_non_i6c_cuts();
                    int hx = T.count_hex_m10();
                    std::lock_guard<std::mutex> lk(g_mtx);
                    std::cout << "  [JACKPOT 2-BALL!] V=" << V << " seed=" << seed << " iters=" << iters
                              << " dead=0 non_i6c_cuts=" << cuts << " hex_m10=" << hx << "\n" << std::flush;
                    std::string fn = out_dir + "/cand_V" + std::to_string(V) + "_s" + std::to_string(seed) + "_c" + std::to_string(cuts) + ".tri";
                    T.save(fn);
                    if (cuts == 0 && hx == 0) {
                        res.best_cuts = 0; res.best_hex10 = 0;
                        return res;
                    }
                }
            }
        } else {
            // Undo flip: flip (wL, wR) back to (u, v)!
            // Wait: around wL, wR was inserted between u and v: ... u, wR, v ...
            // So wL's (wR+1) is v, (wR-1) is u! Calling do_flip(wL, wR, v, u) restores (u, v)!
            T.do_flip(wL, wR, v, u);
        }
    }
    // Sanity check final best_T
    assert(res.best_T.verify_sphere());
    int verify_dead = 0;
    for (int u = 0; u < V; ++u) if (!res.best_T.is_vertex_alive(u)) verify_dead++;
    assert(verify_dead == res.best_dead);
    res.best_cuts = res.best_T.count_non_i6c_cuts();
    res.best_hex10 = res.best_T.count_hex_m10();
    return res;
}

int main(int argc, char** argv) {
    std::string surv_path = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/tri_ac_survivors.txt";
    std::string out_dir = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14";
    double secs_per_job = 15.0;
    int n_threads = 4;
    if (argc >= 2) secs_per_job = std::stod(argv[1]);

    load_2ball_tables(surv_path);

    // Test a wide sweep of V >= 150 (since LP proves V >= 150 for {5,6,7}!)
    std::vector<std::pair<int, int>> jobs = {
        {150, 101}, {152, 102}, {160, 103}, {162, 104},
        {170, 105}, {180, 106}, {192, 107}, {200, 108},
        {212, 109}, {224, 110}, {252, 111}, {300, 112}
    };
    std::atomic<size_t> next_job{0};
    std::vector<SAResult> results(jobs.size());
    std::vector<std::thread> threads;

    for (int t = 0; t < n_threads; ++t) {
        threads.emplace_back([&]() {
            while (true) {
                size_t idx = next_job.fetch_add(1);
                if (idx >= jobs.size()) break;
                auto [V, seed] = jobs[idx];
                auto r = run_sa_unconstrained(V, seed, secs_per_job, out_dir);
                results[idx] = r;
                std::lock_guard<std::mutex> lk(g_mtx);
                std::cout << "[DONE] V=" << r.target_V << " seed=" << seed
                          << " best_dead=" << r.best_dead << "/" << r.target_V
                          << " best_E=" << r.best_score
                          << " non_i6c_cuts=" << r.best_cuts
                          << " hex_m10=" << r.best_hex10 << "\n" << std::flush;
                if (r.best_dead <= 6) {
                    r.best_T.save(out_dir + "/best_V" + std::to_string(r.target_V) + "_dead" + std::to_string(r.best_dead) + ".tri");
                }
            }
        });
    }
    for (auto& th : threads) th.join();
    return 0;
}
