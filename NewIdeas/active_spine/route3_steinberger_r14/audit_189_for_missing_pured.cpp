// Audit ALL 189 Farkas dual-support 2-balls from lp_567_pij_verified.json directly for ANY
// r <= 14 Pure-D configuration strictly inside {0} U w U s (using exact free completion + dred_exact)!
// Also checks if any of the newly discovered r=10..14 Pure-D configs from G3_2_I / G3_2_T / G5_0_T kill them!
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
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

// Reuse our verified exact 3-cone D-reducibility checker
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
        int p = __builtin_ctz(chord), q = __builtin_ctz(chord ^ (1u << p));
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
struct RingTables { int r = 0, pow3 = 0; std::vector<uint8_t> valid; std::vector<int> swap12, swap13, swap23, pow3_arr; };
static RingTables rtab[15];
static void init_all_ring_tables() {
    static const int s12[4] = {0, 2, 1, 3}, s13[4] = {0, 3, 2, 1}, s23[4] = {0, 1, 3, 2};
    for (int r = 3; r <= 14; ++r) {
        auto& T = rtab[r]; T.r = r;
        T.pow3_arr.resize(r); T.pow3_arr[0] = 1;
        for (int i = 1; i < r; ++i) T.pow3_arr[i] = T.pow3_arr[i - 1] * 3;
        T.pow3 = T.pow3_arr[r - 1];
        T.valid.assign(T.pow3, 0); T.swap12.assign(T.pow3, 0); T.swap13.assign(T.pow3, 0); T.swap23.assign(T.pow3, 0);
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
    for (int i = 0; i < r; ++i) { int j = (i + 1) % r; adj_mask[i] |= (1ULL << j); adj_mask[j] |= (1ULL << i); }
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
            int conn = 0; for (int v : int_order) if (adj_mask[r + i] & (1ULL << v)) conn++;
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
            int ic = __builtin_popcountll(adj_mask[i] >> r), rc = 0;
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
        for (int p2 = 0; p2 < pos; ++p2) if (adj_mask[u] & (1ULL << full_order[p2])) prev_nbs[pos].push_back(full_order[p2]);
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
    std::vector<uint8_t> U(T.pow3, 0), ok1(T.pow3, 0);
    int s0_cnt = 0, rem = 0;
    for (int idx = 0; idx < T.pow3; ++idx) {
        if (s0[idx]) s0_cnt++;
        else if (T.valid[idx]) { U[idx] = 1; rem++; }
    }
    std::vector<int> bit_idx(16384);
    alignas(64) uint64_t stack_buf[8][256], surv[256];
    int rounds = 0;
    while (rem > 0) {
        rounds++;
        std::fill(ok1.begin(), ok1.end(), 0);
        if ((r & 1) == 0 && U[0]) ok1[0] = 1;
        int full_mask = 1 << r, pos[14], wts[14];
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
            int req_par = r & 1; bool any_u = false;
            bit_idx[0] = idx_base;
            for (int j = 0; j < pc; ++j) {
                int step = 1 << j, w = wts[j];
                for (int b = 0; b < step; ++b) bit_idx[b | step] = bit_idx[b] + w;
            }
            for (int b = 0; b < nbits; ++b) {
                if ((__builtin_parity(b) == req_par) && U[bit_idx[b]]) {
                    stack_buf[0][b >> 6] |= (1ULL << (b & 63)); any_u = true;
                }
            }
            if (!any_u) continue;
            std::fill(surv, surv + nwords, 0ULL);
            const auto& nodes = cat_trie[k]; int skip_above = 99;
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

// Build the exact free-completion planar triangulation embedding of a single 2-ball (d, w, s)
// as a near-triangulation disk!
// Vertices of {0} U w U s are 0..2d:
//   0 = center (deg d)
//   1..d = w_0..w_{d-1} (deg w[i])
//   1+d..2d = s_0..s_{d-1} (deg s[i])
// Plus the outer layer of vertices (p_{i,j} and outer-ring neighbors of s_i) needed so every vertex in {0} U w U s
// has its COMPLETE cyclic CCW rotation!
// Let's construct a clean spherical completion (adding one exterior apex vertex connected to the outermost ring)
// so we can extract the EXACT free completion of ANY connected subset S <= {0} U w U s!
struct TwoBallAmbient {
    int nh; // 1 + 2*d (indices 0..nh-1 are {0} U w U s)
    int V;  // total vertices in ambient planar disk (+ exterior apex)
    std::vector<std::vector<int>> rot;
    std::vector<std::vector<int>> pos;
};

static TwoBallAmbient build_2ball_ambient(int d, const std::vector<int>& w, const std::vector<int>& s) {
    // Follow world567_pured.cpp's exact Z-ring + UF topology for 2-balls!
    // Vertices:
    //   0: center
    //   1..d: w[0..d-1]
    //   1+d..2d: s[0..d-1]
    //   Next: p_{i, j} vertices on the Z-cycle (between s[i-1] and s[i] around w[i], count = w[i] - 5)
    //   Outer layer Q: outside the Z-cycle! Each edge (Z[t], Z[t+1]) of Z has an outside triangle (Z[t], Z[t+1], Q_t).
    //   When Z[t] is s[i] of degree 5, Q_{t-1} and Q_t are IDENTIFIED (same vertex, since s[i] only has 1 outer neighbor!).
    //   When Z[t] is s[i] of degree g >= 6, between Q_{t-1} and Q_t around s[i] there are (g - 6) fresh outer neighbors!
    //   When Z[t] is p_{i,j} (not in S!), we don't care about its degree, we just close the outer ring Q into a simple cycle
    //   and cap it with a dummy apex vertex `APEX`!
    int nh = 1 + 2 * d;
    std::vector<int> Z;
    std::map<int, int> pos_in_Z;
    int next_v = nh;
    std::vector<std::vector<int>> p_ids(d);
    for (int i = 0; i < d; ++i) {
        for (int j = 0; j < w[i] - 5; ++j) {
            int pv = next_v++;
            p_ids[i].push_back(pv);
            pos_in_Z[pv] = (int)Z.size();
            Z.push_back(pv);
        }
        int sv = 1 + d + i;
        pos_in_Z[sv] = (int)Z.size();
        Z.push_back(sv);
    }
    int M = (int)Z.size();
    std::vector<int> uf(M);
    std::iota(uf.begin(), uf.end(), 0);
    auto uf_find = [&](auto& self, int x) -> int { return uf[x] == x ? x : uf[x] = self(self, uf[x]); };
    auto uf_union = [&](int a, int b) { a = uf_find(uf_find, a); b = uf_find(uf_find, b); if (a != b) uf[b] = a; };
    for (int i = 0; i < d; ++i) {
        if (s[i] == 5) {
            int t = pos_in_Z[1 + d + i];
            uf_union((t + M - 1) % M, t);
        }
    }
    std::map<int, int> q_vid;
    auto get_q = [&](int t) {
        int r = uf_find(uf_find, t);
        if (!q_vid.count(r)) q_vid[r] = next_v++;
        return q_vid[r];
    };

    // Collect CCW triangles for the entire ambient planar disk of {0} U w U s!
    std::vector<std::array<int, 3>> tris;
    // 1. Central triangles (0, w[i], w[i+1]) and (w[i], s[i], w[i+1])? Wait check orientation!
    // Around 0 CCW: w[0], w[1], ..., w[d-1].
    // So (0, w[i], w[i+1]) is CCW!
    // Across (w[i], w[i+1]) opposite 0 is s[i], so (w[i+1], w[i], s[i]) is CCW!
    for (int i = 0; i < d; ++i) {
        int wi = 1 + i, wn = 1 + ((i + 1) % d), si = 1 + d + i;
        tris.push_back({0, wi, wn});
        tris.push_back({wn, wi, si});
        // Fan around wi from s[i-1] through p_ids[i] to s[i]:
        // Around wi CCW: 0 -> w[i-1] -> s[i-1] -> p_0 -> ... -> s[i] -> w[i+1]!
        // Wait check! Triangle (0, w[i-1], w[i]) is CCW -> around w[i] CCW: 0 -> w[i-1]! YES!
        // Triangle (w[i], w[i-1], s[i-1]) is CCW -> around w[i] CCW: w[i-1] -> s[i-1]! YES!
        // So consecutive pairs (a, b) in [s[i-1], p_0, ..., s[i]] give CCW triangles (wi, a, b)!
        std::vector<int> fan;
        fan.push_back(1 + d + ((i + d - 1) % d));
        for (int pv : p_ids[i]) fan.push_back(pv);
        fan.push_back(si);
        for (size_t k = 0; k + 1 < fan.size(); ++k) {
            tris.push_back({wi, fan[k], fan[k + 1]});
        }
    }
    // 2. Outer layer around Z-cycle: for each edge Z[t] -> Z[t+1] (Note: Z goes CCW around 0!
    //    Check: s[i-1] -> p_0 -> ... -> s[i] goes CCW around w[i], which goes CCW around 0!
    //    Wait: check (wi, fan[k], fan[k+1]) CCW means fan[k] -> fan[k+1] has wi on its LEFT!
    //    So Z[t] -> Z[t+1] has the INSIDE of the 2-ball on its LEFT, and the OUTSIDE on its RIGHT!
    //    Therefore the outside triangle on Z[t] -- Z[t+1] is (Z[t+1], Z[t], Q_t) CCW!!
    std::vector<int> outer_ring;
    for (int t = 0; t < M; ++t) {
        int a = Z[t], b = Z[(t + 1) % M];
        int qt = get_q(t);
        tris.push_back({b, a, qt});
    }
    // 3. For each vertex Z[t] that is an s[i] with s[i] >= 6 (or any Z[t] where Q_{t-1} != Q_t):
    //    Around Z[t] CCW: Z[t+1] -> (inside) -> Z[t-1] -> Q_{t-1} -> (fresh outer vertices...) -> Q_t -> Z[t+1]!
    //    Wait check! (Z[t], Z[t-1], Q_{t-1}) is CCW => around Z[t] CCW: Z[t-1] -> Q_{t-1}! YES!
    //    (Z[t+1], Z[t], Q_t) is CCW => around Z[t] CCW: Q_t -> Z[t+1]! YES!
    //    So between Q_{t-1} and Q_t around Z[t] CCW, we put (extra) fresh vertices (g - 6 for s[i] of deg g >= 6; 0 for p_{i,j})!
    std::vector<int> out_cycle;
    for (int t = 0; t < M; ++t) {
        int z = Z[t];
        int q_prev = get_q((t + M - 1) % M);
        int q_cur = get_q(t);
        if (q_prev == q_cur) continue; // s[i] of deg 5 -> already merged!
        int extra = 0;
        if (1 + d <= z && z < 1 + 2 * d) {
            int i = z - (1 + d);
            extra = s[i] - 6; // >= 0 since deg 5 was already handled
        }
        std::vector<int> seg = {q_prev};
        for (int k = 0; k < extra; ++k) seg.push_back(next_v++);
        seg.push_back(q_cur);
        for (size_t k = 0; k + 1 < seg.size(); ++k) {
            tris.push_back({z, seg[k], seg[k + 1]});
            out_cycle.push_back(seg[k]);
        }
    }
    // Cap out_cycle with an exterior APEX vertex so the whole thing is a clean spherical triangulation!
    int apex = next_v++;
    int L = (int)out_cycle.size();
    for (int k = 0; k < L; ++k) {
        // Around z CCW: seg[k] -> seg[k+1] means (z, seg[k], seg[k+1]) CCW -> seg[k]->seg[k+1] has inside on LEFT,
        // so outside triangle is (seg[k+1], seg[k], apex)!
        tris.push_back({out_cycle[(k + 1) % L], out_cycle[k], apex});
    }

    // Build rot lists and assert valid triangulation & exact degrees on 0..2d!
    int V = next_v;
    std::vector<std::map<int, int>> nxt(V);
    for (auto [x, y, z] : tris) { nxt[x][y] = z; nxt[y][z] = x; nxt[z][x] = y; }
    TwoBallAmbient amb;
    amb.nh = nh; amb.V = V;
    amb.rot.resize(V);
    amb.pos.assign(V, std::vector<int>(V, -1));
    for (int u = 0; u < V; ++u) {
        int st = nxt[u].begin()->first, cur = st;
        do {
            amb.pos[u][cur] = (int)amb.rot[u].size();
            amb.rot[u].push_back(cur);
            cur = nxt[u][cur];
        } while (cur != st);
    }
    assert((int)amb.rot[0].size() == d);
    for (int i = 0; i < d; ++i) {
        assert((int)amb.rot[1 + i].size() == w[i]);
        assert((int)amb.rot[1 + d + i].size() == s[i]);
    }
    return amb;
}

// Extract free-completion disk of S <= {0..nh-1} inside TwoBallAmbient!
static int extract_disk_from_amb(const TwoBallAmbient& G, const std::vector<uint8_t>& in_S, const std::vector<int>& S_list, std::vector<std::pair<int, int>>& out_edges) {
    int bnd_cnt = 0, start_x = -1, start_y = -1;
    for (int u : S_list) {
        int du = (int)G.rot[u].size();
        for (int i = 0; i < du; ++i) {
            int a = G.rot[u][i], b = G.rot[u][(i + 1) % du];
            if (!in_S[a] && !in_S[b]) {
                int ia_b = G.pos[a][b], da = (int)G.rot[a].size();
                int c = G.rot[a][(ia_b + da - 1) % da];
                if (in_S[c]) return -2; // interior chord
                bnd_cnt++;
                if (start_x == -1) { start_x = a; start_y = b; }
            }
        }
    }
    if (bnd_cnt < 5 || bnd_cnt > 14) return bnd_cnt;
    for (int u : S_list) {
        for (int p : G.rot[u]) if (!in_S[p]) {
            bool has_out = false;
            for (int q : G.rot[p]) if (!in_S[q]) { has_out = true; break; }
            if (!has_out) return -1;
        }
    }
    int m = (int)S_list.size();
    std::unordered_map<int, int> s_idx;
    for (int i = 0; i < m; ++i) s_idx[S_list[i]] = i;
    std::vector<std::vector<int>> ring_spokes;
    int cur_x = start_x, cur_y = start_y, steps = 0;
    do {
        steps++;
        if (steps > bnd_cnt + 2) return -1;
        int dy = (int)G.rot[cur_y].size(), idx = G.pos[cur_y][cur_x];
        std::vector<int> spokes; int next_z = -1;
        for (int k = 1; k < dy; ++k) {
            int w = G.rot[cur_y][(idx + dy - k) % dy];
            if (in_S[w]) spokes.push_back(s_idx[w]);
            else { next_z = w; break; }
        }
        if (next_z == -1 || spokes.empty()) return -1;
        ring_spokes.push_back(std::move(spokes));
        cur_x = cur_y; cur_y = next_z;
    } while (!(cur_x == start_x && cur_y == start_y));
    if (steps != bnd_cnt) return -1;
    int r = steps;
    std::set<std::pair<int, int>> ed;
    for (int i = 0; i < m; ++i) {
        int u = S_list[i];
        for (int v : G.rot[u]) if (in_S[v] && i < s_idx[v]) ed.insert({r + i, r + s_idx[v]});
    }
    for (int i = 0; i < r; ++i) for (int j : ring_spokes[i]) ed.insert({i, r + j});
    out_edges.assign(ed.begin(), ed.end());
    // Double-check Euler formula!
    if ((int)out_edges.size() + r != 2 * r + 3 * m - 3) return -1;
    return r;
}

int main() {
    init_catalan_tries();
    init_all_ring_tables();
    auto t0 = std::chrono::steady_clock::now();

    // Read the 189 targets from verify_189_targets.txt!
    std::string path = "/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/dissipation/race_to_corners/team_south/west_crossover/verify_189_targets.txt";
    struct TB { int d; std::string ws, ss; };
    std::vector<TB> targets;
    {
        std::ifstream fin(path);
        assert(fin);
        TB t;
        while (fin >> t.d >> t.ws >> t.ss) targets.push_back(t);
    }
    std::cout << "Loaded " << targets.size() << " dual-support 2-balls from verify_189_targets.txt\n" << std::flush;

    std::atomic<size_t> next_i{0};
    std::atomic<int> dead_cnt{0}, alive_cnt{0};
    std::mutex mtx;
    std::vector<std::thread> ths;
    int n_threads = 4;

    for (int th = 0; th < n_threads; ++th) {
        ths.emplace_back([&]() {
            while (true) {
                size_t idx = next_i.fetch_add(1);
                if (idx >= targets.size()) break;
                const auto& tb = targets[idx];
                std::vector<int> w(tb.d), s(tb.d);
                for (int i = 0; i < tb.d; ++i) { w[i] = tb.ws[i] - '0'; s[i] = tb.ss[i] - '0'; }
                auto amb = build_2ball_ambient(tb.d, w, s);

                // Enumerate ALL connected subsets S <= {0..nh-1} (nh <= 15!) with ring r <= 14!
                // Since nh <= 15, there are AT MOST 2^15 = 32,768 subsets TOTAL!
                // Even faster: enumerate connected subsets using bitmask DP/DFS on 0..nh-1, sort by (r, m),
                // and stop at the VERY FIRST D-reducible hit!
                int nh = amb.nh;
                uint32_t adj_nh[16] = {0};
                for (int u = 0; u < nh; ++u)
                    for (int v : amb.rot[u]) if (v < nh) adj_nh[u] |= (1u << v);

                struct Cand { int r, m; uint32_t mask; std::vector<std::pair<int, int>> edges; };
                std::vector<Cand> cands;
                std::vector<uint8_t> in_S(amb.V, 0);
                std::vector<int> S_list;

                // Enumerate all connected masks of size >= 2 in 0..nh-1!
                int max_mask = 1 << nh;
                for (int mask = 3; mask < max_mask; ++mask) {
                    int m = __builtin_popcount(mask);
                    if (m < 2 || m > 13) continue;
                    // Fast connectivity check via BFS bitmask
                    int start = __builtin_ctz(mask);
                    uint32_t reach = 1u << start, q = reach;
                    while (q) {
                        int u = __builtin_ctz(q); q &= q - 1;
                        uint32_t nxt = adj_nh[u] & uint32_t(mask) & ~reach;
                        reach |= nxt; q |= nxt;
                    }
                    if (reach != uint32_t(mask)) continue;

                    S_list.clear();
                    for (int u = 0; u < nh; ++u) {
                        if (mask & (1 << u)) { in_S[u] = 1; S_list.push_back(u); }
                        else in_S[u] = 0;
                    }
                    std::vector<std::pair<int, int>> ed;
                    int r = extract_disk_from_amb(amb, in_S, S_list, ed);
                    if (r >= 5 && r <= 14) {
                        cands.push_back({r, m, uint32_t(mask), std::move(ed)});
                    }
                }
                // Sort smallest ring FIRST!
                std::sort(cands.begin(), cands.end(), [](const Cand& a, const Cand& b) {
                    return std::tie(a.r, a.m) < std::tie(b.r, b.m);
                });

                bool killed = false;
                Cand killer;
                DResult kres{};
                for (const auto& c : cands) {
                    // Check up to r <= 13 first? NO — check ALL r <= 14!
                    auto res = check_d_reducible(c.r, c.m, c.edges);
                    if (res.is_d) {
                        killed = true; killer = c; kres = res; break;
                    }
                }
                if (killed) {
                    int dcnt = dead_cnt.fetch_add(1) + 1;
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  [DEAD #" << dcnt << "] tile[" << idx << "] " << tb.d << " " << tb.ws << " " << tb.ss
                              << " KILLED inside 0+w+s by r=" << killer.r << " m=" << killer.m
                              << " (S0=" << kres.s0_cnt << ", rounds=" << kres.rounds << ", cands=" << cands.size() << ")\n" << std::flush;
                } else {
                    int acnt = alive_cnt.fetch_add(1) + 1;
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  [TRUE ALIVE #" << acnt << "] tile[" << idx << "] " << tb.d << " " << tb.ws << " " << tb.ss
                              << " survived ALL " << cands.size() << " subsets in 0+w+s!\n" << std::flush;
                }
            }
        });
    }
    for (auto& th : ths) th.join();
    std::cout << "\n=== 189 DUAL-SUPPORT AUDIT SUMMARY ===\n"
              << "TRUE ALIVE (0+w+s exhaustive r<=14): " << alive_cnt.load() << " / " << targets.size() << "\n"
              << "KILLED BY MISSING r<=14 PURE-D CONFIGS: " << dead_cnt.load() << " / " << targets.size() << "\n"
              << "Elapsed: " << std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() << "s\n";
    return 0;
}
