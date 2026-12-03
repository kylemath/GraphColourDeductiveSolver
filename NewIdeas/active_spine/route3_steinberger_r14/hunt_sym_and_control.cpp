// Experiment:
// Part 1: Controlled comparison of Torus V=180 (12x15) vs Sphere V=180 (exact same V, exact same SA!)
// Part 2: Exact Symmetric Quotient Flip-SA for:
//   - Icosahedral group I (order 60) on G(a,b) for V = 162, 192, 212, 252, 272, 282, 312, 372, 432, 492, 612
//   - Tetrahedral subgroup T (order 12) on V = 162, 192, 212, 252, 312
//   - D_5 / C_5 symmetry (order 10 / 5) on barrels V = 152, 162, 172, 182, 192, 202, 212, 252, 302!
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
    int expected_euler;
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
            int v = rot[u][i], iv = find_pos(v, u), dv = (int)rot[v].size();
            int q = rot[v][(iv + dv - 2) % dv];
            int dq = (int)rot[q].size();
            if (dq < 5 || dq > 7) return 6;
            idx = idx * 3 + (dq - 5);
        }
        int pen = dist_tab[d][idx];
        if (pen == 0 && penalize_all6 && all6) {
            for (int v : rot[u]) {
                bool v6 = true;
                for (int nb : rot[v]) if (rot[nb].size() != 6) { v6 = false; break; }
                if (v6) return 1;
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
            int v = rot[u][i], iv = find_pos(v, u), dv = (int)rot[v].size();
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
        int iu = find_pos(u, v), iv = find_pos(v, u);
        rot[u].erase(rot[u].begin() + iu);
        rot[v].erase(rot[v].begin() + iv);
        rot[wL].insert(rot[wL].begin() + find_pos(wL, u) + 1, wR);
        rot[wR].insert(rot[wR].begin() + find_pos(wR, v) + 1, wL);
    }

    bool verify() const {
        int E2 = 0;
        for (int u = 0; u < V; ++u) {
            E2 += (int)rot[u].size();
            std::set<int> s(rot[u].begin(), rot[u].end());
            if ((int)s.size() != (int)rot[u].size() || s.count(u)) return false;
        }
        if (E2 % 2 != 0 || E2 / 2 != 3 * V - 3 * expected_euler) return false;
        for (int u = 0; u < V; ++u) {
            int du = (int)rot[u].size();
            for (int i = 0; i < du; ++i) {
                int v = rot[u][i], x = rot[u][(i + 1) % du];
                int iv = find_pos(v, u);
                if (iv == -1 || rot[v][(iv + (int)rot[v].size() - 1) % rot[v].size()] != x) return false;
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

// Build general Goldberg triangulation G(a, b) with FULL 60-element chiral icosahedral symmetry group I!
// Uses exact Eisenstein lattice Z[omega] unfolding on the 20 triangles of the icosahedron!
// Wait: even simpler! Build the dual of fullerene directly by generating the 12 pentagonal cones on the
// Eisenstein plane OR use the exact 20-face Eisenstein coordinate atlas!
// Let's use the exact 20-face Eisenstein atlas (works for ALL a >= 1, b >= 0!):
//   Icosahedron faces F = 0..19, each mapped to the equilateral triangle O=(0,0), A=(a,b), B=(-b, a+b)
//   in the triangular lattice Z + Z*omega!
//   Actually, in the triangular lattice, every unit triangle has vertices (x,y), (x+1,y), (x,y+1) (up)
//   and (x+1,y), (x+1,y+1), (x,y+1) (down).
//   Instead of clipping triangles on the boundary of OAB, map EVERY unit lattice triangle whose centroid
//   lies inside OAB (or on the 20-face icosahedral net via exact barycentric coordinates of its 3 vertices
//   projected onto S^2!).
//   WAIT: for any (a, b), if we map a point (x, y) on face F using barycentric coords (alpha, beta, gamma)
//   into R^3 and project onto S^2, DOES a triangle straddling edge OA get duplicated?
//   NO if we use the EXACT 3D geodesic / Eisenstein net:
//   Consider the 3D icosahedron with 12 vertices and 20 faces. Around each of the 12 vertices is a 5-cone,
//   and across any edge of the icosahedron, the two adjacent faces unfold flat into the Eisenstein plane!
//   Specifically, take face F = (v0, v1, v2) and place v0=(0,0), v1=(a,b), v2=(-b, a+b).
//   Every lattice point (x, y) inside the triangle has barycentric coords (al, be, ga) in [0,1].
//   What about a lattice edge crossing the boundary OA? Its other endpoint is in the adjacent face F',
//   which unfolds RIGHT ACROSS OA as the mirror-rotated lattice triangle!
//   SO: for every lattice point P=(x,y) inside or on boundary of OAB (with canonical tie-break on boundary),
//   just look at its 6 lattice neighbors P + dir[k]: if a neighbor Q lies outside OAB, transform Q across
//   the crossed icosahedron edge into the adjacent face F' (a single exact integer Eisenstein rotation by 60°/120°!)!
//   OH!! THAT IS 25 LINES OF EXACT INTEGER ARITHMETIC AND PRODUCES PERFECT G(a,b) + ITS EXACT 60-ELEMENT GROUP I!!
struct GoldbergWithGroup {
    TriSurface T;
    std::vector<std::vector<int>> perms_I; // 60 orientation-preserving automorphisms!
};

static GoldbergWithGroup make_goldberg_general(int a, int b) {
    assert(a >= 1 && b >= 0 && a + b >= 1);
    // Build icosahedron combinatorics: 12 vertices, 20 CCW faces!
    std::vector<std::vector<int>> ico_rot = {
        {1, 2, 3, 4, 5},         // 0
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
        {6, 10, 9, 8, 7}         // 11
    };
    // Extract all 20 CCW faces (u, v, w) canonically (u < v, u < w)
    std::vector<std::array<int, 3>> faces;
    std::map<std::pair<int, int>, std::pair<int, int>> dart_face; // (u, v) -> (face_id, edge_idx 0/1/2)
    for (int u = 0; u < 12; ++u) {
        for (int i = 0; i < 5; ++i) {
            int v = ico_rot[u][i], w = ico_rot[u][(i + 1) % 5];
            if (u < v && u < w) {
                int fid = (int)faces.size();
                faces.push_back({u, v, w});
                dart_face[{u, v}] = {fid, 0};
                dart_face[{v, w}] = {fid, 1};
                dart_face[{w, u}] = {fid, 2};
            }
        }
    }
    assert(faces.size() == 20);

    // Compute all 60 orientation-preserving automorphisms of the icosahedron (acting on 12 vertices and 20 faces)
    // Any automorphism is uniquely determined by where dart (0 -> 1) goes (60 directed edges!)
    std::vector<std::array<int, 12>> ico_aut_v;
    for (int u0 = 0; u0 < 12; ++u0) {
        for (int i0 = 0; i0 < 5; ++i0) {
            int v0 = ico_rot[u0][i0];
            std::array<int, 12> mp; mp.fill(-1);
            mp[0] = u0; mp[1] = v0;
            std::vector<std::pair<int, int>> q = {{0, 1}};
            for (size_t qi = 0; qi < q.size(); ++qi) {
                auto [x, y] = q[qi];
                int mx = mp[x], my = mp[y];
                // Find index of y in ico_rot[x], and my in ico_rot[mx]
                int ix = 0, imx = 0;
                while (ico_rot[x][ix] != y) ix++;
                while (ico_rot[mx][imx] != my) imx++;
                for (int k = 1; k < 5; ++k) {
                    int nx = ico_rot[x][(ix + k) % 5];
                    int nmx = ico_rot[mx][(imx + k) % 5];
                    if (mp[nx] == -1) { mp[nx] = nmx; q.push_back({nx, x}); }
                    else assert(mp[nx] == nmx);
                }
            }
            ico_aut_v.push_back(mp);
        }
    }
    assert(ico_aut_v.size() == 60);

    // Now build G(a, b) using exact 3D embedding of icosahedron + Eisenstein coordinates in each face!
    // Actually, for a point (x, y) in face F, its barycentric coords (u, v, w) in triangle O=(0,0), A=(a,b), B=(-b,a+b):
    //   T = a*a + a*b + b*b
    //   U_num = x*(a+b) + y*b          (weight of A = f[1])
    //   V_num = -x*b + y*a             (weight of B = f[2])
    //   W_num = T - U_num - V_num      (weight of O = f[0])
    // Notice: if a point (x, y) has U_num >= 0, V_num >= 0, W_num >= 0, it lies in/on face F!
    // If it steps OUTSIDE one edge (say V_num < 0, crossing edge O-A = f[0]->f[1]), we glue across edge (f[0], f[1]):
    // Across edge (f[0], f[1]), the adjacent face F' has directed edge (f[1], f[0]) at some edge index e' in {0,1,2}!
    // In F's frame, O=f[0], A=f[1], B=f[2]. In the unfolded neighbor across O-A, O'=f[1] is at A=(a,b), A'=f[0] is at O=(0,0),
    // so rotating by 180° around midpoint of OA maps (x, y) -> (a - x, b - y), where the new origin is f[1] and new A is f[0]!
    // And in F', edge e' has endpoints (F'[e'], F'[(e'+1)%3]). Rotating the triangle F' by 120°*e' aligns (f[1], f[0]) with F'[0]->F'[1]!
    // Let's verify exact 120° CCW rotation of the triangle O=(0,0), A=(a,b), B=(-b, a+b) around its center!
    // Sending O->A, A->B, B->O:
    //   In Eisenstein arithmetic (omega^2 + omega + 1 = 0):
    //   A = a + b*w, B = -b + (a+b)*w = w * A (since w*(a + b*w) = a*w + b*(-1-w) = -b + (a-b)*w? WAIT CHECK!)
    //   HOLD ON! CHECK w^2 = -1 - w vs w^2 = w - 1!
    //   In the 60°-angle triangular lattice (basis e1 = 1, e2 = exp(i*pi/3) = zeta, where zeta^2 = zeta - 1!):
    //   Neighbors of 0 in CCW order: e1=(1,0), e2=(0,1), e2-e1=(-1,1), -e1=(-1,0), -e2=(0,-1), e1-e2=(1,-1)!
    //   Multiply (x + y*zeta) by zeta (60° CCW rotation!):
    //     zeta * (x + y*zeta) = x*zeta + y*(zeta - 1) = -y + (x + y)*zeta -> (-y, x + y)!!
    //   Check (1, 0) -> (0, 1) -> (-1, 1) -> (-1, 0) -> (0, -1) -> (1, -1) -> (1, 0)! PERFECT!!
    //   So A = (a, b), and 60° CCW rotation of A is B = (-b, a + b)!!
    //   CHECK triangle O=(0,0), A=(a,b), B=(-b,a+b):
    //   Vector A -> B is B - A = (-a - b, a).
    //   Vector B -> O is -B = (b, -a - b).
    //   Vector O -> A is A = (a, b).
    //   Now check cyclic permutation of triangle vertices:
    //   Map (O, A, B) -> (A, B, O):
    //     P' = A + rot120(P), where rot120 = rot60^2: (x, y) -> (-x - y, x)!!
    //     Check: O=(0,0) -> A=(a,b)!
    //     Check: A=(a,b) -> (a,b) + (-a-b, a) = (-b, a+b) = B!
    //     Check: B=(-b,a+b) -> (a,b) + (-a, -b) = (0,0) = O!
    //   EXACT!! ZERO FLOATING POINT ERROR!!
    int Tnorm = a * a + a * b + b * b;
    auto rot120 = [&](int x, int y) -> std::pair<int, int> {
        return {a - x - y, b + x};
    };
    auto rot240 = [&](int x, int y) -> std::pair<int, int> {
        auto p = rot120(x, y);
        return rot120(p.first, p.second);
    };
    auto bary = [&](int x, int y) -> std::array<int, 3> {
        // P = u*A + v*B + w*O (multiplied by Tnorm)
        // Wait: det([a, -b; b, a+b]) = a*(a+b) + b^2 = Tnorm!
        // Inverse of [a, -b; b, a+b] is (1/Tnorm) * [a+b, b; -b, a]!
        int u = x * (a + b) + y * b;
        int v = -x * b + y * a;
        int w = Tnorm - u - v;
        return {w, u, v}; // weights of (O=f[0], A=f[1], B=f[2])!
    };

    // Map any (fid, x, y) inside or slightly outside face fid to a canonical (fid', x', y') inside/on a face!
    auto step_across_edge = [&](int fid, int x, int y) -> std::tuple<int, int, int> {
        for (int guard = 0; guard < 10; ++guard) {
            auto bw = bary(x, y); // bw[0]=weight(f[0]), bw[1]=weight(f[1]), bw[2]=weight(f[2])
            if (bw[0] >= 0 && bw[1] >= 0 && bw[2] >= 0) return {fid, x, y};
            // Find which edge was crossed (most negative weight: opposite vertex k means edge (k+1)->(k+2)!)
            int neg_k = 0;
            if (bw[1] < bw[neg_k]) neg_k = 1;
            if (bw[2] < bw[neg_k]) neg_k = 2;
            int e_idx = (neg_k + 1) % 3; // edge from f[e_idx] to f[(e_idx+1)%3]
            // Rotate coords so this edge becomes edge 0 (O -> A):
            // Wait: if e_idx == 1 (A -> B), applying rot240 maps A->O, B->A, O->B! Check: rot120 maps O->A,A->B,B->O, so rot240 maps A->O,B->A,O->B!
            int rx = x, ry = y;
            if (e_idx == 1) std::tie(rx, ry) = rot240(x, y);
            else if (e_idx == 2) std::tie(rx, ry) = rot120(x, y);
            // Now the crossed edge is O -> A! Flip 180° around midpoint of OA: (rx, ry) -> (a - rx, b - ry)!
            // Now in the adjacent face F', O' = f[(e_idx+1)%3] and A' = f[e_idx]!
            int fx = a - rx, fy = b - ry;
            int u_v = faces[fid][e_idx], v_v = faces[fid][(e_idx + 1) % 3];
            if (!dart_face.count({v_v, u_v})) { std::cerr << "MISSING dart " << v_v << "->" << u_v << "\n"; assert(false); }
            auto [nfid, ne_idx] = dart_face.at({v_v, u_v});
            // In nfid, edge (v_v -> u_v) is at ne_idx, so rotate (fx, fy) by ne_idx * 120° so O'->nfid[ne_idx], A'->nfid[(ne_idx+1)%3]!
            int nx = fx, ny = fy;
            if (ne_idx == 1) std::tie(nx, ny) = rot120(fx, fy);
            else if (ne_idx == 2) std::tie(nx, ny) = rot240(fx, fy);
            fid = nfid; x = nx; y = ny;
        }
        assert(false);
        return {-1, 0, 0};
    };

    // Canonical vertex key: map every lattice point on a face to a canonical representative!
    // A point is canonicalized by its sorted non-zero barycentric weights on the 12 icosahedron vertices!
    // That uniquely identifies vertices on corners (1 nonzero), edges (2 nonzero), and interiors (3 nonzero) — 100% EXACT!!
    using VKey = std::vector<std::pair<int, int>>; // sorted (ico_v, weight) with weight > 0
    auto get_vkey = [&](int fid, int x, int y) -> VKey {
        auto bw = bary(x, y);
        assert(bw[0] >= 0 && bw[1] >= 0 && bw[2] >= 0);
        VKey k;
        for (int i = 0; i < 3; ++i) if (bw[i] > 0) k.push_back({faces[fid][i], bw[i]});
        std::sort(k.begin(), k.end());
        return k;
    };

    std::map<VKey, int> vkey_to_id;
    std::vector<VKey> id_to_vkey;
    std::vector<std::tuple<int, int, int>> id_to_rep; // one (fid, x, y) per vertex

    // Scan bounding box of O=(0,0), A=(a,b), B=(-b, a+b) for all 20 faces
    int xmin = -b, xmax = a, ymin = 0, ymax = a + b;
    for (int fid = 0; fid < 20; ++fid) {
        for (int x = xmin; x <= xmax; ++x) {
            for (int y = ymin; y <= ymax; ++y) {
                auto bw = bary(x, y);
                if (bw[0] >= 0 && bw[1] >= 0 && bw[2] >= 0) {
                    VKey vk = get_vkey(fid, x, y);
                    if (!vkey_to_id.count(vk)) {
                        int id = (int)id_to_vkey.size();
                        vkey_to_id[vk] = id;
                        id_to_vkey.push_back(vk);
                        id_to_rep.push_back({fid, x, y});
                    }
                }
            }
        }
    }
    int V = (int)id_to_vkey.size();
    assert(V == 10 * Tnorm + 2);

    // Build exact CCW neighbor lists!
    // For any vertex with >= 2 nonzero barycentric weights (i.e. NOT an icosahedron corner): it has degree 6,
    // and its 6 CCW neighbors are simply the 6 lattice directions stepped from (fid, x, y)!
    // For an icosahedron corner (1 nonzero weight, deg 5): take its 5 incident faces in CCW order around that
    // icosahedron vertex, and in each face take the lattice step (1, 0) from O=(0,0)!
    // Wait: let's verify! For a vertex at an icosahedron corner u, in face F = (u, v, w) (O=u, A=v, B=w),
    // the edge (0,0) -> (1,0) lies at angle 0 from O->A? Wait: A = (a, b) is at angle atan(b/a) from (1,0),
    // so if b > 0, (1, 0) might be OUTSIDE OAB!
    // What IS inside OAB near O=(0,0)? Since O->A is (a, b) with a >= 1, b >= 0 and O->B is (-b, a+b),
    // the direction (0, 1) (angle 60°) has barycentric weights u = b >= 0, v = a > 0, w = T - a - b >= 0!
    // YES!! (0, 1) is ALWAYS inside or on the boundary of OAB (specifically inside when b > 0, on OB when b = 0)!!
    // Even simpler: just collect ALL directed unit triangles in ALL 20 faces? No: a unit triangle straddling an edge
    // is handled cleanly by: for EVERY vertex `id` of deg 6, its 6 CCW neighbors are the 6 steps `dx, dy`!
    // And for the 12 corner vertices (deg 5), we get their 5 CCW neighbors directly from the 5 adjacent deg-6 vertices
    // (or stepping `(0, 1)` in each of the 5 faces around corner `u` in CCW order)!
    const int DX[6] = {1, 0, -1, -1, 0, 1};
    const int DY[6] = {0, 1, 1, 0, -1, -1};
    TriSurface TS;
    TS.V = V;
    TS.expected_euler = 2;
    TS.rot.resize(V);

    // Build CCW faces from every non-corner vertex's 6 neighbors!
    std::vector<std::map<int, int>> next_nb(V);
    for (int id = 0; id < V; ++id) {
        if (id_to_vkey[id].size() == 1) continue; // corner (deg 5) - its neighbors will fill its incident triangles!
        auto [fid, x, y] = id_to_rep[id];
        int nbs[6];
        for (int k = 0; k < 6; ++k) {
            auto [nf, nx, ny] = step_across_edge(fid, x + DX[k], y + DY[k]);
            auto vk_nb = get_vkey(nf, nx, ny);
            if (!vkey_to_id.count(vk_nb)) { std::cerr << "MISSING nb vkey a=" << a << " b=" << b << " nf=" << nf << " nx=" << nx << " ny=" << ny << "\n"; assert(false); }
            nbs[k] = vkey_to_id.at(vk_nb);
        }
        for (int k = 0; k < 6; ++k) {
            int v1 = nbs[k], v2 = nbs[(k + 1) % 6];
            next_nb[id][v1] = v2;
            next_nb[v1][v2] = id;
            next_nb[v2][id] = v1;
        }
    }
    for (int u = 0; u < V; ++u) {
        assert(!next_nb[u].empty());
        int start = next_nb[u].begin()->first;
        int cur = start;
        do {
            TS.rot[u].push_back(cur);
            cur = next_nb[u][cur];
        } while (cur != start);
    }
    assert(TS.verify());

    // Build the 60 exact orientation-preserving vertex permutations!
    // Every icosahedral automorphism permutes the 12 ico vertices, hence maps each VKey to another VKey!
    std::vector<std::vector<int>> perms_I;
    for (const auto& mp : ico_aut_v) {
        std::vector<int> perm(V);
        for (int id = 0; id < V; ++id) {
            VKey vk2;
            for (auto [iv, w] : id_to_vkey[id]) vk2.push_back({mp[iv], w});
            std::sort(vk2.begin(), vk2.end());
            if (!vkey_to_id.count(vk2)) { std::cerr << "MISSING aut vkey a=" << a << " b=" << b << "\n"; assert(false); }
            perm[id] = vkey_to_id.at(vk2);
        }
        perms_I.push_back(std::move(perm));
    }
    return {TS, perms_I};
}

static TriSurface make_torus(int Lx, int Ly) {
    TriSurface T; T.V = Lx * Ly; T.expected_euler = 0; T.rot.resize(T.V);
    auto id = [&](int x, int y) { return ((x % Lx + Lx) % Lx) * Ly + ((y % Ly + Ly) % Ly); };
    int dx[6] = {1, 0, -1, -1, 0, 1}, dy[6] = {0, 1, 1, 0, -1, -1};
    for (int x = 0; x < Lx; ++x)
        for (int y = 0; y < Ly; ++y)
            for (int k = 0; k < 6; ++k) T.rot[id(x, y)].push_back(id(x + dx[k], y + dy[k]));
    assert(T.verify());
    return T;
}

// Run EXACT Symmetric Quotient SA under a given finite automorphism group G (list of permutations of 0..V-1)!
// Each move picks an edge (u, v), computes its entire G-orbit of undirected edges, checks if ALL edges in the orbit
// are mutually non-interfering (no two edges share a vertex or a face's opposite vertex, wait: actually we only need
// no two edges in the orbit to share a triangle — and sequential flipping with exact rollback works even if they share a vertex!
// Even cleaner: check that the flipped edge sets and their two incident triangles are pairwise edge-disjoint,
// and apply all flips in the orbit, verifying every vertex stays in [min_d, max_d] and no multi-edge is created!).
static void run_symmetric_sa(TriSurface T, const std::vector<std::vector<int>>& G, const std::string& label, int seed, double max_secs, const std::string& out_dir) {
    std::mt19937_64 rng(seed);
    int V = T.V;
    int ord = (int)G.size();

    // Precompute vertex orbits under G! We only need to evaluate 1 representative vertex per orbit!!
    std::vector<int> orb_id(V, -1);
    std::vector<int> orb_rep;
    std::vector<int> orb_size;
    for (int u = 0; u < V; ++u) {
        if (orb_id[u] != -1) continue;
        int oid = (int)orb_rep.size();
        orb_rep.push_back(u);
        int sz = 0;
        for (const auto& g : G) {
            if (orb_id[g[u]] == -1) { orb_id[g[u]] = oid; sz++; }
        }
        orb_size.push_back(sz);
    }
    int n_orbs = (int)orb_rep.size();

    auto eval_all = [&](const TriSurface& S, int& dead_orbs, int& dead_verts, int& sum_pen) {
        dead_orbs = 0; dead_verts = 0; sum_pen = 0;
        for (int o = 0; o < n_orbs; ++o) {
            int u = orb_rep[o];
            int p = S.vertex_penalty(u, true);
            bool al = S.is_alive(u);
            if (!al) { dead_orbs++; dead_verts += orb_size[o]; }
            sum_pen += p; // per-orbit penalty (scale invariant wrt |G|!)
        }
    };

    int dead_o, dead_v, sum_p;
    eval_all(T, dead_o, dead_v, sum_p);
    int cur_E = dead_o * 6 + sum_p * 2;
    int best_dead_o = dead_o, best_dead_v = dead_v, best_E = cur_E;
    TriSurface best_T = T;

    auto t0 = std::chrono::steady_clock::now();
    long long iters = 0, accepted = 0;
    std::vector<std::array<int, 4>> flipped; // (u, v, wL, wR)
    flipped.reserve(ord);

    while (true) {
        iters++;
        if ((iters & 511) == 0) {
            if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_secs) break;
        }
        double prog = std::min(1.0, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() / max_secs);
        double cyc = std::fmod(prog * 4.0, 1.0);
        double temp = 12.0 * std::pow(0.15 / 12.0, cyc);

        // Pick an edge from an orbit (biased toward dead orbits)
        int o = rng() % n_orbs;
        if ((rng() % 100) < 60 && dead_o > 0) {
            for (int tr = 0; tr < 15; ++tr) {
                int cand = rng() % n_orbs;
                if (!T.is_alive(orb_rep[cand])) { o = cand; break; }
            }
        }
        int u0 = orb_rep[o];
        int v0 = T.rot[u0][rng() % T.rot[u0].size()];

        // Build unique undirected edge orbit of (u0, v0)
        std::set<std::pair<int, int>> e_orb;
        for (const auto& g : G) {
            int a = g[u0], b = g[v0];
            e_orb.insert({std::min(a, b), std::max(a, b)});
        }

        // Check that all edges in e_orb are mutually non-triangle-sharing AND flippable simultaneously!
        // Note: if two edges share a triangle, flipping the first changes wL/wR of the second -> breaks G-invariance!
        // To guarantee G-invariance, verify NO two edges in e_orb share a face (triangle)!
        // Check: for each edge (a,b) in e_orb, neither (a, wL), (b, wL), (a, wR), (b, wR) is in e_orb,
        // AND the new diagonals (wL, wR) are all distinct and none already exists in T!
        flipped.clear();
        bool ok = true;
        std::set<std::pair<int, int>> new_diags;
        for (auto [a, b] : e_orb) {
            int wL, wR;
            if (!T.can_flip(a, b, 4, 8, wL, wR)) { ok = false; break; }
            auto norm_e = [](int x, int y) { return std::make_pair(std::min(x, y), std::max(x, y)); };
            if (e_orb.count(norm_e(a, wL)) || e_orb.count(norm_e(b, wL)) ||
                e_orb.count(norm_e(a, wR)) || e_orb.count(norm_e(b, wR))) { ok = false; break; }
            auto nd = norm_e(wL, wR);
            if (!new_diags.insert(nd).second) { ok = false; break; } // two flips would create same edge!
            flipped.push_back({a, b, wL, wR});
        }
        if (!ok) continue;

        // Apply all flips in orbit and check degrees remain in [4, 8]!
        bool deg_ok = true;
        int applied = 0;
        for (auto [a, b, wL, wR] : flipped) {
            T.do_flip(a, b, wL, wR);
            applied++;
            if (T.rot[a].size() < 4 || T.rot[b].size() < 4 || T.rot[wL].size() > 8 || T.rot[wR].size() > 8) {
                deg_ok = false;
                break;
            }
        }
        if (!deg_ok) {
            for (int i = applied - 1; i >= 0; --i) {
                auto [a, b, wL, wR] = flipped[i];
                T.do_flip(wL, wR, b, a);
            }
            continue;
        }

        int ndo, ndv, nsp;
        eval_all(T, ndo, ndv, nsp);
        int new_E = ndo * 6 + nsp * 2;
        int dE = new_E - cur_E;
        bool accept = (dE <= 0);
        if (!accept && std::uniform_real_distribution<double>(0.0, 1.0)(rng) < std::exp(-double(dE) / temp)) accept = true;

        if (accept) {
            accepted++;
            dead_o = ndo; dead_v = ndv; sum_p = nsp; cur_E = new_E;
            if (dead_v < best_dead_v || (dead_v == best_dead_v && cur_E < best_E)) {
                best_dead_o = dead_o; best_dead_v = dead_v; best_E = cur_E; best_T = T;
                if (dead_v == 0 && best_T.count_hex_m10() == 0) {
                    best_T.save(out_dir + "/ZERO_DEAD_SYM_" + label + ".tri");
                    break;
                }
            }
        } else {
            for (int i = (int)flipped.size() - 1; i >= 0; --i) {
                auto [a, b, wL, wR] = flipped[i];
                T.do_flip(wL, wR, b, a);
            }
        }
    }

    assert(best_T.verify());
    int dc[10] = {0};
    for (int u = 0; u < V; ++u) if (best_T.rot[u].size() < 10) dc[best_T.rot[u].size()]++;
    static std::mutex mtx;
    std::lock_guard<std::mutex> lk(mtx);
    std::cout << "[SYM " << label << "] V=" << V << " |G|=" << ord << " orbs=" << n_orbs
              << " iters=" << iters << " acc=" << accepted
              << " best_dead_orbs=" << best_dead_o << "/" << n_orbs
              << " best_dead_V=" << best_dead_v << "/" << V
              << " hex10=" << best_T.count_hex_m10()
              << " degs=(5:" << dc[5] << ",6:" << dc[6] << ",7:" << dc[7] << ",4:" << dc[4] << ",8:" << dc[8] << ")\n" << std::flush;
    if (best_dead_v == 0) {
        best_T.save(out_dir + "/ZERO_DEAD_SYM_" + label + ".tri");
    }
}

// Fast unconstrained SA for torus control (V=180 = 12x15)
static void run_torus_control(int Lx, int Ly, int seed, double max_secs) {
    std::mt19937_64 rng(seed);
    TriSurface T = make_torus(Lx, Ly);
    for (int f = 0; f < 10 * T.V; ++f) {
        int u = rng() % T.V, v = T.rot[u][rng() % T.rot[u].size()], wL, wR;
        if (T.can_flip(u, v, 5, 7, wL, wR)) T.do_flip(u, v, wL, wR);
    }
    int V = T.V;
    std::vector<int> vpen(V);
    int dead_cnt = 0, sum_pen = 0;
    for (int u = 0; u < V; ++u) {
        vpen[u] = T.vertex_penalty(u, true);
        if (!T.is_alive(u)) dead_cnt++;
        sum_pen += vpen[u];
    }
    int cur_E = dead_cnt * 6 + sum_pen * 2, best_dead = dead_cnt;
    std::vector<int> vis_stamp(V, 0); int stamp = 0;
    std::vector<int> affected, new_pens; affected.reserve(96); new_pens.reserve(96);
    auto t0 = std::chrono::steady_clock::now();
    long long iters = 0;
    while (true) {
        iters++;
        if ((iters & 4095) == 0 && std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_secs) break;
        double prog = std::min(1.0, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() / max_secs);
        double cyc = std::fmod(prog * 3.0, 1.0);
        double temp = 25.0 * std::pow(0.3 / 25.0, cyc);
        int u = rng() % V;
        if ((rng() % 100) < 65 && dead_cnt > 0) {
            for (int tr = 0; tr < 30 && vpen[u] == 0; ++tr) u = rng() % V;
            if ((rng() % 3) != 0) u = T.rot[u][rng() % T.rot[u].size()];
        }
        int v = T.rot[u][rng() % T.rot[u].size()], wL, wR;
        if (!T.can_flip(u, v, 4, 8, wL, wR)) continue;
        stamp++; affected.clear();
        auto add_d2 = [&](int c) {
            if (vis_stamp[c] != stamp) { vis_stamp[c] = stamp; affected.push_back(c); }
            for (int a : T.rot[c]) {
                if (vis_stamp[a] != stamp) { vis_stamp[a] = stamp; affected.push_back(a); }
                for (int b : T.rot[a]) if (vis_stamp[b] != stamp) { vis_stamp[b] = stamp; affected.push_back(b); }
            }
        };
        add_d2(u); add_d2(v); add_d2(wL); add_d2(wR);
        int od = 0, op = 0;
        for (int x : affected) { if (!T.is_alive(x)) od++; op += vpen[x]; }
        T.do_flip(u, v, wL, wR);
        int nd = 0, np = 0; new_pens.resize(affected.size());
        for (size_t i = 0; i < affected.size(); ++i) {
            int p = T.vertex_penalty(affected[i], true); new_pens[i] = p;
            if (!T.is_alive(affected[i])) nd++; np += p;
        }
        int new_dead = dead_cnt - od + nd, new_sum = sum_pen - op + np;
        int new_E = new_dead * 6 + new_sum * 2, dE = new_E - cur_E;
        if (dE <= 0 || std::uniform_real_distribution<double>(0.0, 1.0)(rng) < std::exp(-double(dE) / temp)) {
            dead_cnt = new_dead; sum_pen = new_sum; cur_E = new_E;
            for (size_t i = 0; i < affected.size(); ++i) vpen[affected[i]] = new_pens[i];
            if (dead_cnt < best_dead) { best_dead = dead_cnt; if (best_dead == 0 && T.count_hex_m10() == 0) break; }
        } else {
            T.do_flip(wL, wR, v, u);
        }
    }
    int dc[10] = {0};
    for (int u = 0; u < V; ++u) if (T.rot[u].size() < 10) dc[T.rot[u].size()]++;
    static std::mutex mtx; std::lock_guard<std::mutex> lk(mtx);
    std::cout << "[TORUS CONTROL " << Lx << "x" << Ly << "] V=" << V << " iters=" << iters
              << " best_dead=" << best_dead << " hex10=" << T.count_hex_m10()
              << " degs=(5:" << dc[5] << ",6:" << dc[6] << ",7:" << dc[7] << ")\n" << std::flush;
}

int main() {
    std::string surv_path = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14/wheel_ac_survivors.txt";
    std::string out_dir = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14";
    load_2ball_tables(surv_path);

    // Quick test of Goldberg generator for (a,b)
    struct SymJob { int a, b; std::string sub; int seed; double secs; };
    std::vector<SymJob> jobs = {
        {4, 0, "I", 1, 8.0},   // V=162, 5 orbs
        {3, 2, "I", 2, 8.0},   // V=192, 5 orbs
        {4, 1, "I", 3, 8.0},   // V=212, 5 orbs
        {5, 0, "I", 4, 8.0},   // V=252, 7 orbs
        {3, 3, "I", 5, 8.0},   // V=272, 7 orbs
        {4, 2, "I", 6, 8.0},   // V=282, 7 orbs
        {5, 1, "I", 7, 8.0},   // V=312, 7 orbs
        {4, 3, "I", 8, 8.0},   // V=372, 8 orbs
        {5, 3, "I", 9, 8.0},   // V=492, 10 orbs
        {6, 3, "I", 10, 8.0},  // V=632, 12 orbs
        // Also C_5 (order 5) and T (order 12) subgroups!
        {4, 0, "T", 11, 10.0}, // V=162, |T|=12
        {3, 2, "T", 12, 10.0}, // V=192, |T|=12
        {5, 0, "T", 13, 10.0}, // V=252, |T|=12
        {3, 2, "C5", 14, 10.0},// V=192, |C5|=5
        {4, 1, "C5", 15, 10.0},// V=212, |C5|=5
        {5, 0, "C5", 16, 10.0},// V=252, |C5|=5
    };

    // Extract subgroup from perms_I:
    // - "I": all 60 perms
    // - "C5": stabilizer of vertex 0 (order 5)
    // - "T": tetrahedral subgroup of order 12 (the unique conjugacy class of order-12 subgroups in A_5!)
    //   Construct T by taking an order-3 element + an order-2 element generating size 12!
    auto get_subgroup = [&](const std::vector<std::vector<int>>& I60, const std::string& sub) {
        if (sub == "I") return I60;
        int V = (int)I60[0].size();
        auto compose = [&](const std::vector<int>& p, const std::vector<int>& q) {
            std::vector<int> r(V); for (int i = 0; i < V; ++i) r[i] = p[q[i]]; return r;
        };
        if (sub == "C5") {
            std::vector<std::vector<int>> G;
            for (const auto& p : I60) if (p[0] == 0) G.push_back(p);
            assert(G.size() == 5);
            return G;
        }
        // Build T (order 12): find a pair of elements (order 2, order 3) whose closure has size 12!
        auto order_of = [&](const std::vector<int>& p) {
            std::vector<int> c = p;
            for (int k = 1; k <= 6; ++k) {
                bool id = true; for (int i = 0; i < V; ++i) if (c[i] != i) { id = false; break; }
                if (id) return k;
                c = compose(c, p);
            }
            return 0;
        };
        std::vector<int> ord2, ord3;
        for (int i = 0; i < 60; ++i) {
            int o = order_of(I60[i]);
            if (o == 2) ord2.push_back(i);
            else if (o == 3) ord3.push_back(i);
        }
        for (int i2 : ord2) {
            for (int i3 : ord3) {
                std::set<std::vector<int>> grp = {I60[i2], I60[i3]};
                while (true) {
                    std::vector<std::vector<int>> add;
                    for (const auto& a : grp) for (const auto& b : grp) {
                        auto c = compose(a, b);
                        if (!grp.count(c)) add.push_back(c);
                    }
                    if (add.empty()) break;
                    for (auto& c : add) grp.insert(std::move(c));
                    if (grp.size() > 12) break;
                }
                if (grp.size() == 12) return std::vector<std::vector<int>>(grp.begin(), grp.end());
            }
        }
        assert(false);
        return I60;
    };

    // Thread 0 runs Torus V=180 control, Threads 1..3 run Symmetric Quotient jobs!
    std::atomic<size_t> next_j{0};
    std::vector<std::thread> ths;
    ths.emplace_back([&]() { run_torus_control(12, 15, 777, 25.0); });
    for (int t = 0; t < 3; ++t) {
        ths.emplace_back([&]() {
            while (true) {
                size_t idx = next_j.fetch_add(1);
                if (idx >= jobs.size()) break;
                const auto& jb = jobs[idx];
                auto gw = make_goldberg_general(jb.a, jb.b);
                auto G = get_subgroup(gw.perms_I, jb.sub);
                std::string lbl = "G" + std::to_string(jb.a) + "_" + std::to_string(jb.b) + "_" + jb.sub;
                run_symmetric_sa(gw.T, G, lbl, jb.seed, jb.secs, out_dir);
            }
        });
    }
    for (auto& th : ths) th.join();
    return 0;
}
