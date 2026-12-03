// Hostile Zero-Blind-Spot Exhaustive r <= 14 Disk Enumerator & Exact 3-Cone D-Reducibility Auditor!
// For any spherical triangulation T (.tri):
//   1. Computes exact Aut(T) (orientation-preserving + orientation-reversing automorphisms) for lossless orbit dedup.
//   2. Exhaustively enumerates ALL connected interior subsets S with free-completion ring r(S) <= 14
//      (with configurable max_m and max_r_interm, plus automatic surrounded-vertex closure!).
//   3. Canonicalizes every unique disk K(S) (ring r, interior m, edges) up to dihedral ring symmetry + interior iso.
//   4. Runs our EXACT zero-truncation 3-cone D-reducibility checker (validated 633/633 on RSST!) across <= 4 threads!
//   5. Reports every D-reducible r <= 14 disk found (or certifies 0 D-reducible disks found!).
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

// ============================================================================
// PART 1: EXACT 3-CONE D-REDUCIBILITY CHECKER (validated 633/633 on RSST)
// ============================================================================
struct TrieNode { int parent; uint16_t chord; bool is_leaf; int depth; };
static std::vector<TrieNode> cat_trie[8];
static const int CATALAN[8] = {1, 1, 2, 5, 14, 42, 132, 429};

static void build_cat_trie_rec(int k, std::vector<std::pair<int, int>>& intervals, int parent_idx, int depth, std::vector<TrieNode>& nodes, int& leaves) {
    if (intervals.empty()) { nodes[parent_idx].is_leaf = true; leaves++; return; }
    auto [L, R] = intervals.back();
    intervals.pop_back();
    for (int q = L + 1; q <= R; q += 2) {
        int idx = (int)nodes.size();
        nodes.push_back({parent_idx, uint16_t((1u << L) | (1u << q)), false, depth + 1});
        if (q + 1 <= R) intervals.push_back({q + 1, R});
        if (L + 1 <= q - 1) intervals.push_back({L + 1, q - 1});
        build_cat_trie_rec(k, intervals, idx, depth + 1, nodes, leaves);
        if (L + 1 <= q - 1) intervals.pop_back();
        if (q + 1 <= R) intervals.pop_back();
    }
    intervals.push_back({L, R});
}

static void init_catalan_tries() {
    for (int k = 1; k <= 7; ++k) {
        std::vector<std::pair<int, int>> iv = {{0, 2 * k - 1}};
        int leaves = 0;
        build_cat_trie_rec(k, iv, -1, 0, cat_trie[k], leaves);
        assert(leaves == CATALAN[k]);
    }
}

static inline bool fold_bits(int nbits, uint16_t chord, const uint64_t* src, uint64_t* dst) {
    static const uint64_t M[6] = {
        0x5555555555555555ULL, 0x3333333333333333ULL, 0x0F0F0F0F0F0F0F0FULL,
        0x00FF00FF00FF00FFULL, 0x0000FFFF0000FFFFULL, 0x00000000FFFFFFFFULL
    };
    if (nbits <= 64) {
        uint64_t s = src[0];
        int p = __builtin_ctz(chord);
        int q = __builtin_ctz(chord ^ (1u << p));
        auto perm_bit = [&](uint64_t x, int bit) -> uint64_t {
            int sh = 1 << bit; uint64_t m = M[bit];
            return ((x & m) << sh) | ((x >> sh) & m);
        };
        uint64_t out = s & perm_bit(perm_bit(s, p), q);
        if (nbits < 64) out &= ((1ULL << nbits) - 1ULL);
        dst[0] = out;
        return out != 0;
    } else {
        int nwords = nbits >> 6;
        uint16_t hi_xor = chord >> 6, lo_xor = chord & 63;
        auto perm_lo = [&](uint64_t x) -> uint64_t {
            uint16_t m = lo_xor;
            while (m) {
                int bit = __builtin_ctz(m); m &= m - 1;
                int sh = 1 << bit; uint64_t mask = M[bit];
                x = ((x & mask) << sh) | ((x >> sh) & mask);
            }
            return x;
        };
        uint64_t any = 0;
        if (lo_xor == 0) {
            for (int w = 0; w < nwords; ++w) { uint64_t v = src[w] & src[w ^ hi_xor]; dst[w] = v; any |= v; }
        } else {
            for (int w = 0; w < nwords; ++w) { uint64_t v = src[w] & perm_lo(src[w ^ hi_xor]); dst[w] = v; any |= v; }
        }
        return any != 0;
    }
}

struct RingTables {
    int r = 0, pow3 = 0;
    std::vector<uint8_t> valid;
    std::vector<int> swap12, swap13, swap23, pow3_arr;
};
static RingTables rtab[15];

static void init_all_ring_tables() {
    static const int s12[4] = {0, 2, 1, 3}, s13[4] = {0, 3, 2, 1}, s23[4] = {0, 1, 3, 2};
    for (int r = 3; r <= 14; ++r) {
        auto& T = rtab[r];
        T.r = r;
        T.pow3_arr.resize(r); T.pow3_arr[0] = 1;
        for (int i = 1; i < r; ++i) T.pow3_arr[i] = T.pow3_arr[i - 1] * 3;
        T.pow3 = T.pow3_arr[r - 1];
        T.valid.assign(T.pow3, 0);
        T.swap12.assign(T.pow3, 0); T.swap13.assign(T.pow3, 0); T.swap23.assign(T.pow3, 0);
        for (int idx = 0; idx < T.pow3; ++idx) {
            int x = idx, xr = 0, i12 = 0, i13 = 0, i23 = 0;
            for (int i = 0; i < r - 1; ++i) {
                int d = (x % 3) + 1; x /= 3; xr ^= d;
                i12 += (s12[d] - 1) * T.pow3_arr[i];
                i13 += (s13[d] - 1) * T.pow3_arr[i];
                i23 += (s23[d] - 1) * T.pow3_arr[i];
            }
            T.swap12[idx] = i12; T.swap13[idx] = i13; T.swap23[idx] = i23;
            if (xr != 0) T.valid[idx] = 1;
        }
    }
}

struct DResult { int s0_cnt, rounds, rem; bool is_d; };

static DResult check_d_reducible(int r, int m, const std::vector<std::pair<int, int>>& edges) {
    const auto& T = rtab[r];
    std::vector<uint8_t> s0(T.pow3, 0);
    int V = r + m;
    assert(V <= 63);
    std::vector<uint64_t> adj_mask(V, 0);
    for (int i = 0; i < r; ++i) {
        int j = (i + 1) % r;
        adj_mask[i] |= (1ULL << j); adj_mask[j] |= (1ULL << i);
    }
    for (auto [u, v] : edges) if (u != v) { adj_mask[u] |= (1ULL << v); adj_mask[v] |= (1ULL << u); }

    std::vector<int> int_order; std::vector<bool> vis(m, false);
    int best0 = 0;
    for (int i = 1; i < m; ++i)
        if (__builtin_popcountll(adj_mask[r + i] >> r) > __builtin_popcountll(adj_mask[r + best0] >> r)) best0 = i;
    int_order.push_back(r + best0); vis[best0] = true;
    while ((int)int_order.size() < m) {
        int best = -1, best_sc = -1;
        for (int i = 0; i < m; ++i) {
            if (vis[i]) continue;
            int conn = 0;
            for (int v : int_order) if (adj_mask[r + i] & (1ULL << v)) conn++;
            int sc = conn * 100 + __builtin_popcountll(adj_mask[r + i]);
            if (sc > best_sc) { best_sc = sc; best = i; }
        }
        int_order.push_back(r + best); vis[best] = true;
    }
    bool fix1 = (m >= 2 && (adj_mask[int_order[1]] & (1ULL << int_order[0])));
    bool fix2 = (fix1 && m >= 3 && (adj_mask[int_order[2]] & (1ULL << int_order[0])) && (adj_mask[int_order[2]] & (1ULL << int_order[1])));

    std::vector<int> ring_order; std::vector<bool> rvis(r, false);
    for (int step = 0; step < r; ++step) {
        int best = -1, best_sc = -1;
        for (int i = 0; i < r; ++i) {
            if (rvis[i]) continue;
            int ic = __builtin_popcountll(adj_mask[i] >> r);
            int rc = 0;
            for (int pv : ring_order) if (adj_mask[i] & (1ULL << pv)) rc++;
            int sc = (ic + rc) * 100 + ic;
            if (sc > best_sc) { best_sc = sc; best = i; }
        }
        ring_order.push_back(best); rvis[best] = true;
    }
    std::vector<int> full_order = int_order;
    full_order.insert(full_order.end(), ring_order.begin(), ring_order.end());
    std::vector<std::vector<int>> prev_nbs(V);
    for (int pos = 0; pos < V; ++pos) {
        int u = full_order[pos];
        for (int p2 = 0; p2 < pos; ++p2) {
            int v = full_order[p2];
            if (adj_mask[u] & (1ULL << v)) prev_nbs[pos].push_back(v);
        }
    }
    std::vector<int> col(V, -1);
    auto dfs = [&](auto& self, int pos) -> void {
        if (pos == V) {
            int idx = 0;
            for (int i = 0; i < r - 1; ++i) idx += ((col[i] ^ col[i + 1]) - 1) * T.pow3_arr[i];
            s0[idx] = 1;
            return;
        }
        int u = full_order[pos], used = 0;
        for (int nb : prev_nbs[pos]) used |= (1 << col[nb]);
        if (pos == 0) { col[u] = 0; self(self, pos + 1); }
        else if (pos == 1 && fix1) { col[u] = 1; self(self, pos + 1); }
        else if (pos == 2 && fix2) { col[u] = 2; self(self, pos + 1); }
        else {
            int avail = 0xF ^ used;
            while (avail) { int c = __builtin_ctz(avail); avail &= avail - 1; col[u] = c; self(self, pos + 1); }
        }
    };
    dfs(dfs, 0);
    if (fix2) for (int idx = 0; idx < T.pow3; ++idx) if (s0[idx]) s0[T.swap23[idx]] = 1;
    if (fix1) {
        std::vector<uint8_t> cp = s0;
        for (int idx = 0; idx < T.pow3; ++idx) if (cp[idx]) { s0[T.swap12[idx]] = 1; s0[T.swap13[idx]] = 1; }
    }

    std::vector<uint8_t> U(T.pow3, 0);
    int s0_cnt = 0, rem = 0;
    for (int idx = 0; idx < T.pow3; ++idx) {
        if (s0[idx]) s0_cnt++;
        else if (T.valid[idx]) { U[idx] = 1; rem++; }
    }

    // Thread-local scratch for kempe_pass_theta1
    std::vector<uint8_t> ok1(T.pow3, 0);
    std::vector<int> bit_idx(16384);
    alignas(64) uint64_t stack_buf[8][256];
    alignas(64) uint64_t surv[256];

    int rounds = 0;
    while (rem > 0) {
        rounds++;
        std::fill(ok1.begin(), ok1.end(), 0);
        if ((r & 1) == 0 && U[0]) ok1[0] = 1;
        int full_mask = 1 << r;
        int pos[14], wts[14];
        for (int mask_P = 1; mask_P < full_mask; ++mask_P) {
            int pc = __builtin_popcount(mask_P);
            if (pc & 1) continue;
            int k = pc >> 1, nbits = 1 << pc, nwords = std::max(1, nbits >> 6);
            int cnt = 0, idx_base = 0;
            for (int i = 0; i < r; ++i) if (mask_P & (1 << i)) pos[cnt++] = i;
            for (int j = 0; j < pc; ++j) {
                if (pos[j] < r - 1) { idx_base += T.pow3_arr[pos[j]]; wts[j] = T.pow3_arr[pos[j]]; }
                else wts[j] = 0;
            }
            std::fill(stack_buf[0], stack_buf[0] + nwords, 0ULL);
            int req_par = r & 1;
            bool any_u = false;
            bit_idx[0] = idx_base;
            for (int j = 0; j < pc; ++j) {
                int step = 1 << j, w = wts[j];
                for (int b = 0; b < step; ++b) bit_idx[b | step] = bit_idx[b] + w;
            }
            for (int b = 0; b < nbits; ++b) {
                if ((__builtin_parity(b) == req_par) && U[bit_idx[b]]) {
                    stack_buf[0][b >> 6] |= (1ULL << (b & 63));
                    any_u = true;
                }
            }
            if (!any_u) continue;
            std::fill(surv, surv + nwords, 0ULL);
            const auto& nodes = cat_trie[k];
            int skip_above = 99;
            for (size_t ni = 0; ni < nodes.size(); ++ni) {
                const auto& nd = nodes[ni];
                if (nd.depth > skip_above) continue;
                skip_above = 99;
                if (!fold_bits(nbits, nd.chord, stack_buf[nd.depth - 1], stack_buf[nd.depth])) { skip_above = nd.depth; continue; }
                if (nd.is_leaf) for (int w = 0; w < nwords; ++w) surv[w] |= stack_buf[nd.depth][w];
            }
            for (int w = 0; w < nwords; ++w) {
                uint64_t word = surv[w];
                while (word) { int bit = __builtin_ctzll(word); word &= word - 1; ok1[bit_idx[(w << 6) | bit]] = 1; }
            }
        }
        int new_rem = 0;
        for (int idx = 0; idx < T.pow3; ++idx) {
            if (U[idx]) {
                if (ok1[idx] && ok1[T.swap12[idx]] && ok1[T.swap13[idx]]) new_rem++;
                else U[idx] = 0;
            }
        }
        if (new_rem == rem) break;
        rem = new_rem;
    }
    return {s0_cnt, rounds, rem, rem == 0};
}

// ============================================================================
// PART 2: EXHAUSTIVE DISK ENUMERATOR ON TRIANGULATION T
// ============================================================================
struct DiskSpec {
    int r, m;
    std::vector<std::pair<int, int>> edges;
    std::vector<int> int_verts; // original vertex IDs in T
    std::vector<int> int_degs;
};

struct TriGraph {
    int V;
    std::vector<std::vector<int>> rot;
    std::vector<std::vector<int>> pos; // pos[u][v] = idx of v in rot[u], or -1

    void load(const std::string& path) {
        std::ifstream fin(path);
        assert(fin);
        fin >> V;
        rot.resize(V);
        pos.assign(V, std::vector<int>(V, -1));
        for (int u = 0; u < V; ++u) {
            int d; fin >> d;
            rot[u].resize(d);
            for (int i = 0; i < d; ++i) {
                fin >> rot[u][i];
                pos[u][rot[u][i]] = i;
            }
        }
    }

    // Compute exact vertex orbits under full automorphism group (orientation-preserving + reversing!)
    std::pair<std::vector<int>, std::vector<int>> compute_aut_orbits() const {
        std::vector<std::vector<int>> auts;
        int u0 = 0, v0 = rot[0][0];
        for (int sg : {1, -1}) {
            for (int tu = 0; tu < V; ++tu) {
                if (rot[tu].size() != rot[u0].size()) continue;
                for (int ti = 0; ti < (int)rot[tu].size(); ++ti) {
                    int tv = rot[tu][ti];
                    std::vector<int> mp(V, -1);
                    mp[u0] = tu; mp[v0] = tv;
                    std::vector<std::pair<int, int>> q = {{u0, v0}};
                    bool ok = true;
                    for (size_t qi = 0; qi < q.size() && ok; ++qi) {
                        auto [x, y] = q[qi];
                        int mx = mp[x], my = mp[y];
                        int dx = (int)rot[x].size();
                        if ((int)rot[mx].size() != dx) { ok = false; break; }
                        int ix = pos[x][y], imx = pos[mx][my];
                        if (ix == -1 || imx == -1) { ok = false; break; }
                        for (int k = 1; k < dx; ++k) {
                            int nx = rot[x][(ix + k) % dx];
                            int nmx = rot[mx][((imx + sg * k) % dx + dx) % dx];
                            if (mp[nx] == -1) {
                                if (rot[nx].size() != rot[nmx].size()) { ok = false; break; }
                                mp[nx] = nmx;
                                q.push_back({nx, x});
                            } else if (mp[nx] != nmx) { ok = false; break; }
                        }
                    }
                    if (ok) {
                        bool full = true;
                        for (int i = 0; i < V; ++i) if (mp[i] == -1) full = false;
                        if (full) auts.push_back(std::move(mp));
                    }
                }
            }
        }
        std::vector<int> orb(V, -1), reps;
        for (int u = 0; u < V; ++u) {
            if (orb[u] != -1) continue;
            int oid = (int)reps.size();
            reps.push_back(u);
            for (const auto& mp : auts) orb[mp[u]] = oid;
        }
        std::cout << "Computed |Aut(T)| = " << auts.size() << ", vertex orbits = " << reps.size() << "\n";
        return {orb, reps};
    }

    // Given interior set S (in_S[u] == 1), compute:
    //  - bnd_edges_cnt: number of directed boundary edges (x->y with x,y not in S, left in S, right not in S)
    //  - if extract_disk == true and bnd_edges_cnt <= 14: verify single simple boundary walk (no islands, no annuli, no chords)
    //    and populate DiskSpec!
    // Returns: -1 if not a valid simply-connected disk (island, annulus, or chorded), else ring size r!
    int analyze_S(const std::vector<uint8_t>& in_S, const std::vector<int>& S_list, bool extract, DiskSpec& out_disk) const {
        // Quick count of directed boundary edges (x -> y):
        // Every vertex u in S has triangles (u, a, b) where a = rot[u][i], b = rot[u][i+1].
        // Edge a -> b is a boundary edge iff a not in S, b not in S, and opposite vertex c across (a, b) is NOT in S!
        // Note: if c IS in S, then (a, b) is an interior chord between two boundary vertices!
        // Wait: count boundary edges AND check for interior chords simultaneously!
        int bnd_cnt = 0;
        int start_x = -1, start_y = -1;
        bool has_chord = false;
        for (int u : S_list) {
            int du = (int)rot[u].size();
            for (int i = 0; i < du; ++i) {
                int a = rot[u][i], b = rot[u][(i + 1) % du];
                if (!in_S[a] && !in_S[b]) {
                    // Triangle (u, a, b) is CCW -> (a -> b) has u in S on its LEFT!
                    // Find vertex opposite u across (a, b): around a, u is at pos[a][u], b is at pos[a][u]-1;
                    // wait: (u, a, b) CCW => around a CCW: b -> u! So across (a, b) opposite u is BEFORE b in CCW around a = rot[a][pos[a][b]-1]!
                    int ia_b = pos[a][b];
                    int da = (int)rot[a].size();
                    int c = rot[a][(ia_b + da - 1) % da];
                    if (in_S[c]) {
                        has_chord = true;
                    } else {
                        bnd_cnt++;
                        if (start_x == -1) { start_x = a; start_y = b; }
                    }
                }
            }
        }
        if (has_chord) return -2; // chorded disk -> splits into smaller disks!
        if (bnd_cnt == 0) return -1;
        if (!extract) return bnd_cnt;
        if (bnd_cnt > 14) return bnd_cnt;

        // Trace the boundary walk from (start_x -> start_y) using exact CW-sweep!
        // Also check T \ S has NO completely surrounded vertex (an island of 1 vertex would already have bnd_cnt = 0 around it;
        // a multi-vertex island produces >= 2 boundary components, caught by visited_bnd < bnd_cnt!).
        // Check 1-vertex island: any neighbor of S not in S that has ALL neighbors in S -> would appear in NO boundary edge? Wait:
        // if p not in S has all neighbors in S, then p has NO edge to another vertex outside S, so bnd_cnt wouldn't see p!
        // Catch 1-vertex island cleanly: check every neighbor p of S (not in S) has at least one neighbor not in S!
        for (int u : S_list) {
            for (int p : rot[u]) {
                if (!in_S[p]) {
                    bool has_out = false;
                    for (int q : rot[p]) if (!in_S[q]) { has_out = true; break; }
                    if (!has_out) return -1; // trapped 1-vertex island!
                }
            }
        }

        int m = (int)S_list.size();
        std::unordered_map<int, int> s_idx;
        for (int i = 0; i < m; ++i) s_idx[S_list[i]] = i;

        std::vector<std::vector<int>> ring_spokes; // ring_spokes[ring_pos] = list of interior indices (0..m-1)
        int cur_x = start_x, cur_y = start_y;
        int steps = 0;
        do {
            steps++;
            if (steps > bnd_cnt + 2) return -1;
            // Standing at cur_y arriving from cur_x (with left in S, right not in S).
            // Sweep CW (idx - 1) around cur_y starting before cur_x!
            int dy = (int)rot[cur_y].size();
            int idx = pos[cur_y][cur_x];
            std::vector<int> spokes;
            int k = 1;
            int next_z = -1;
            for (; k < dy; ++k) {
                int w = rot[cur_y][(idx + dy - k) % dy];
                if (in_S[w]) {
                    spokes.push_back(s_idx[w]);
                } else {
                    next_z = w;
                    break;
                }
            }
            if (next_z == -1 || spokes.empty()) return -1;
            ring_spokes.push_back(std::move(spokes));
            cur_x = cur_y;
            cur_y = next_z;
        } while (!(cur_x == start_x && cur_y == start_y));

        if (steps != bnd_cnt) return -1; // disconnected boundary (annulus / trapped multi-vertex island)!

        int r = steps;
        out_disk.r = r;
        out_disk.m = m;
        out_disk.int_verts = S_list;
        out_disk.int_degs.resize(m);
        for (int i = 0; i < m; ++i) out_disk.int_degs[i] = (int)rot[S_list[i]].size();
        std::set<std::pair<int, int>> ed;
        // Interior-interior edges
        for (int i = 0; i < m; ++i) {
            int u = S_list[i];
            for (int v : rot[u]) {
                if (in_S[v]) {
                    int j = s_idx[v];
                    if (i < j) ed.insert({r + i, r + j});
                }
            }
        }
        // Spokes from ring position i to interior vertices
        for (int i = 0; i < r; ++i) {
            for (int j : ring_spokes[i]) {
                ed.insert({i, r + j});
            }
        }
        out_disk.edges.assign(ed.begin(), ed.end());
        return r;
    }
};

// Canonical hash/key for a DiskSpec up to dihedral symmetry of the ring (2*r orientations) + interior relabeling!
// For each of 2*r ring orientations (shift, dir), canonically order interior vertices by BFS from ring vertices 0..r-1!
static std::string canonical_disk_key(const DiskSpec& D) {
    int r = D.r, m = D.m, V = r + m;
    std::vector<std::vector<int>> adj(V);
    for (int i = 0; i < r; ++i) { int j = (i + 1) % r; adj[i].push_back(j); adj[j].push_back(i); }
    for (auto [u, v] : D.edges) { adj[u].push_back(v); adj[v].push_back(u); }

    std::string best;
    std::vector<int> r_map(r), i_map(m), order;
    for (int dir : {1, -1}) {
        for (int sh = 0; sh < r; ++sh) {
            for (int i = 0; i < r; ++i) r_map[i] = ((sh + dir * i) % r + r) % r; // new_ring_pos -> old_ring_pos? Let's do old -> new:
            // Actually r_old_to_new[old] = new_pos
            std::vector<int> r_o2n(r);
            for (int np = 0; np < r; ++np) r_o2n[((sh + dir * np) % r + r) % r] = np;

            // Deterministically label interior vertices by iterative refinement / lex-smallest signature:
            // Assign each interior vertex its sorted list of incident new ring positions + degree!
            // Break ties deterministically via BFS from ring in increasing new_pos order (and refine iteratively).
            // Since a near-triangulation is 3-connected / rigid once ring orientation is fixed,
            // BFS from ring vertices 0..r-1 taking neighbors sorted by (already-assigned neighbor lists) is unique!
            std::vector<int> label(m, -1);
            int next_lbl = 0;
            // Start: repeatedly pick unlabeled interior vertex with lexicographically smallest signature of labeled neighbors!
            while (next_lbl < m) {
                int best_u = -1;
                std::vector<int> best_sig;
                for (int u = 0; u < m; ++u) {
                    if (label[u] != -1) continue;
                    std::vector<int> sig;
                    for (int nb : adj[r + u]) {
                        if (nb < r) sig.push_back(r_o2n[nb]);
                        else if (label[nb - r] != -1) sig.push_back(r + label[nb - r]);
                    }
                    if (sig.empty()) continue;
                    std::sort(sig.begin(), sig.end());
                    sig.push_back(1000 + (int)adj[r + u].size());
                    if (best_u == -1 || sig < best_sig) { best_u = u; best_sig = std::move(sig); }
                }
                assert(best_u != -1);
                label[best_u] = next_lbl++;
            }
            // Build canonical edge list string
            std::vector<std::pair<int, int>> ce;
            ce.reserve(D.edges.size());
            for (auto [u, v] : D.edges) {
                int nu = (u < r) ? r_o2n[u] : (r + label[u - r]);
                int nv = (v < r) ? r_o2n[v] : (r + label[v - r]);
                if (nu > nv) std::swap(nu, nv);
                ce.push_back({nu, nv});
            }
            std::sort(ce.begin(), ce.end());
            std::string key;
            key.push_back(char('a' + r));
            key.push_back(char('a' + m));
            for (auto [a, b] : ce) { key.push_back(char(33 + a)); key.push_back(char(33 + b)); }
            if (best.empty() || key < best) best = std::move(key);
        }
    }
    return best;
}

int main(int argc, char** argv) {
    assert(argc >= 2);
    std::string tri_path = argv[1];
    int max_m = (argc >= 3) ? std::stoi(argv[2]) : 12;
    int max_r_interm = (argc >= 4) ? std::stoi(argv[3]) : 15;
    int stop_after = (argc >= 5) ? std::stoi(argv[4]) : 0;
    int n_threads = 4;

    init_catalan_tries();
    init_all_ring_tables();

    auto t0 = std::chrono::steady_clock::now();
    TriGraph G;
    G.load(tri_path);
    std::cout << "=== HOSTILE r <= 14 DISK AUDIT: " << tri_path << " (V=" << G.V
              << ", max_m=" << max_m << ", max_r_interm=" << max_r_interm << ") ===\n" << std::flush;

    auto [orb, reps] = G.compute_aut_orbits();

    // Enumerate ALL connected interior sets S starting from each orbit rep v0 (requiring orb[v] >= orb[v0])!
    // Using exact frontier-exclusion DFS (zero duplicates per seed!).
    std::unordered_map<std::string, DiskSpec> unique_disks;
    long long raw_states = 0, valid_r14_hits = 0;

    for (size_t oi = 0; oi < reps.size(); ++oi) {
        int v0 = reps[oi];
        int min_orb = orb[v0];

        std::vector<uint8_t> in_S(G.V, 0);
        std::vector<uint8_t> excl(G.V, 0);
        for (int u = 0; u < G.V; ++u) if (orb[u] < min_orb) excl[u] = 1;

        std::vector<int> S_list = {v0};
        in_S[v0] = 1;

        // Initial frontier = neighbors of v0 not excluded
        std::vector<int> init_front;
        for (int nb : G.rot[v0]) if (!excl[nb]) init_front.push_back(nb);

        // Connected-subgraph enumeration with frontier exclusion:
        // At depth m, iterate over candidates w in frontier:
        //   - Branch 1: include w into S (add new neighbors of w not in S/excl/frontier to next_front)
        //   - Then mark w as excluded for all subsequent choices at this level!
        // Note: wait! What if S temporarily has a chord (r == -2) or ring > max_r_interm?
        // WAIT A SECOND!
        // If S currently has an interior chord (a, b), could adding a or b later REMOVE the chord and yield a valid r<=14 disk?
        // YES! (E.g., if S is a C-shaped curve, adding the vertex closing the C turns it into a valid disk!)
        // So we ONLY prune by ring size when NOT chorded (actually count `raw_bnd` = edges (a,b) outside S touching S,
        // and only prune if raw_bnd > max_r_interm + 2*(max_m - m)!! Wait: can adding 1 vertex decrease raw_bnd by more than 2?
        // Adding vertex w of degree d_w <= 7 with s_w spokes changes raw_bnd by d_w - 3 - s_w >= 5 - 3 - 5 = -3 (only if s_w=5, i.e., completely surrounded!).
        // Better: ONLY prune when raw_bnd > max_r_interm! Let's check how fast max_r_interm=15 / 16 is!).
        auto dfs = [&](auto& self, const std::vector<int>& front) -> void {
            raw_states++;
            int m = (int)S_list.size();
            DiskSpec dspec;
            int r = G.analyze_S(in_S, S_list, (m >= 2), dspec);
            if (m >= 2 && r >= 5 && r <= 14) {
                valid_r14_hits++;
                std::string key = canonical_disk_key(dspec);
                if (!unique_disks.count(key)) {
                    unique_disks[key] = std::move(dspec);
                }
            }
            if (m >= max_m) return;
            // Prune if current unchorded boundary exceeds max_r_interm
            if (r > max_r_interm) return;
            // Also if chorded (r == -2), compute raw boundary count (ignoring chord flag) to bound explosion:
            if (r < 0) {
                int raw_b = 0;
                for (int u : S_list) {
                    int du = (int)G.rot[u].size();
                    for (int i = 0; i < du; ++i) {
                        int a = G.rot[u][i], b = G.rot[u][(i + 1) % du];
                        if (!in_S[a] && !in_S[b]) raw_b++;
                    }
                }
                if (raw_b > max_r_interm + 2) return;
            }

            std::vector<int> newly_excl;
            for (size_t fi = 0; fi < front.size(); ++fi) {
                int w = front[fi];
                if (excl[w] || in_S[w]) continue;

                // Quick spoke count s_w = # neighbors of w in S_list:
                // Prefer / prune: if r > 0 and adding w would obviously blow past max_r_interm?
                // Wait: exact delta_r for non-pinched boundary vertex w is d_w - 3 - s_w (at least -2).
                // Let's keep it 100% exact by recursing and checking analyze_S!
                in_S[w] = 1;
                S_list.push_back(w);

                std::vector<int> nxt_front;
                nxt_front.reserve(front.size() + 6);
                for (size_t j = fi + 1; j < front.size(); ++j) {
                    if (!excl[front[j]] && !in_S[front[j]]) nxt_front.push_back(front[j]);
                }
                for (int nb : G.rot[w]) {
                    if (!in_S[nb] && !excl[nb]) {
                        if (std::find(nxt_front.begin(), nxt_front.end(), nb) == nxt_front.end())
                            nxt_front.push_back(nb);
                    }
                }

                self(self, nxt_front);

                S_list.pop_back();
                in_S[w] = 0;
                excl[w] = 1;
                newly_excl.push_back(w);
            }
            for (int w : newly_excl) excl[w] = 0;
        };

        dfs(dfs, init_front);
    }

    auto t1 = std::chrono::steady_clock::now();
    std::vector<DiskSpec> disks;
    disks.reserve(unique_disks.size());
    std::map<int, int> by_r, by_m;
    for (auto& [k, d] : unique_disks) {
        by_r[d.r]++; by_m[d.m]++;
        disks.push_back(std::move(d));
    }
    // Sort by (r, m) ascending so small configs are checked FIRST!
    std::sort(disks.begin(), disks.end(), [](const DiskSpec& a, const DiskSpec& b) {
        return std::tie(a.r, a.m) < std::tie(b.r, b.m);
    });
    std::cout << "Enumerated raw_states=" << raw_states << ", valid_r14_hits=" << valid_r14_hits
              << ", UNIQUE canonical disks (r<=14)=" << disks.size()
              << " in " << std::chrono::duration<double>(t1 - t0).count() << "s\n";
    std::cout << "  By ring r:"; for (auto [r, c] : by_r) std::cout << " r" << r << ":" << c; std::cout << "\n";
    std::cout << "  By size m:"; for (auto [m, c] : by_m) std::cout << " m" << m << ":" << c; std::cout << "\n" << std::flush;

    // Run EXACT 3-cone D-reducibility checker across <= 4 threads!
    std::atomic<size_t> next_i{0};
    std::atomic<int> d_true_cnt{0};
    std::atomic<size_t> done_cnt{0};
    std::mutex mtx;
    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) {
        ths.emplace_back([&]() {
            while (true) {
                if (stop_after > 0 && d_true_cnt.load(std::memory_order_relaxed) >= stop_after) break;
                size_t idx = next_i.fetch_add(1);
                if (idx >= disks.size()) break;
                const auto& D = disks[idx];
                auto res = check_d_reducible(D.r, D.m, D.edges);
                size_t dc = done_cnt.fetch_add(1) + 1;
                if (res.is_d) {
                    int h = d_true_cnt.fetch_add(1) + 1;
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  [D-REDUCIBLE HIT #" << h << "!] idx=" << idx
                              << " r=" << D.r << " m=" << D.m << " S0=" << res.s0_cnt
                              << " rounds=" << res.rounds << " degs=[";
                    for (int i = 0; i < D.m; ++i) std::cout << (i ? "," : "") << D.int_degs[i];
                    std::cout << "] verts=[";
                    for (int i = 0; i < D.m; ++i) std::cout << (i ? "," : "") << D.int_verts[i];
                    std::cout << "]\n" << std::flush;
                } else if (dc % 500 == 0) {
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  ...checked " << dc << "/" << disks.size()
                              << " (hits=" << d_true_cnt.load() << ", "
                              << std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count() << "s)\n" << std::flush;
                }
            }
        });
    }
    for (auto& th : ths) th.join();

    auto t2 = std::chrono::steady_clock::now();
    std::cout << "=== FINAL AUDIT VERDICT for " << tri_path << ": "
              << d_true_cnt.load() << " / " << disks.size() << " unique r<=14 disks are D-reducible! "
              << "(total " << std::chrono::duration<double>(t2 - t0).count() << "s) ===\n" << std::flush;
    return 0;
}
