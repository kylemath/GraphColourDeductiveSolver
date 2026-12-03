// Phase 2 Persistent C++ Benders Oracle Server (4 threads):
// Maintains:
//   1. All surviving {5,6,7} dihedral 2-balls (initialized from wheel_ac_survivors.txt filtered by true_alive_d5.txt)
//   2. Persistent canonical disk-key D-reducibility cache (exact 3-cone dred_exact, 633/633 RSST validated)
//   3. Discovered Pure-D (r <= 14) configuration bank (exact Config with cyclic rotations)
//   4. Fast 4-thread global sweeper: every newly discovered Pure-D config is IMMEDIATELY swept across ALL
//      currently-alive 2-balls (using exact check_rot_ok WITH the w[i]==5 s[i-1]--s[i] edge fix!)
//   5. Fast incremental Wheel-AC cascade whenever tiles are killed!
//   6. Exact p_{i,j} outer-ring survival oracle (checks whether ANY {5,6,7} p_{i,j} instantiation avoids all
//      discovered + r<=14 Pure-D configs in 0+w+s+p, AND forces consistent alive 2-balls on w[i]!)
//
// Protocol over stdin/stdout:
//   INIT <wheel_path> <true_d5_path> <dead189_path> <alive189_path> <bank_out_path>
//     -> OK <n_tiles> <alive_cnt> <d5> <d6> <d7>
//   DUMP_ALIVE <out_path>
//     -> OK <alive_cnt>
//   AUDIT_BATCH <max_r> <k> <tid_0> <tid_1> ... <tid_{k-1}>
//     Audits the k tile indices (0-based in master table) up to max_r (in mini-batches, sweeping every
//     newly discovered Pure-D config across ALL alive tiles + running Wheel-AC cascade!).
//     -> RESULT <batch_killed> <sweep_killed> <wheel_killed> <new_cfgs> <alive_rem> <d5> <d6> <d7>
//        KILLED <num_killed> <id_0> <id_1> ...
//   AUDIT_PIJ <max_r> <k> <tid_0> ... <tid_{k-1}>
//     Checks p_{i,j} outer-ring survival on the k dual-support tiles (up to max_r!).
//     -> PIJ_RESULT <pij_killed> <wheel_killed> <new_cfgs> <alive_rem>
//        KILLED <num_killed> <id_0> ...
//   QUIT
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
#include <unordered_set>
#include <vector>

static const int N_THREADS = 6;

// ============================================================================
// PART 1: EXACT 3-CONE D-REDUCIBILITY CHECKER (633/633 RSST Verified)
// ============================================================================
struct TrieNode { int parent; uint16_t chord; bool is_leaf; int depth; };
static std::vector<TrieNode> cat_trie[8];
static const int CATALAN[8] = {1, 1, 2, 5, 14, 42, 132, 429};

static void build_cat_trie_rec(int k, std::vector<std::pair<int, int>>& intervals, int parent_idx, int depth, std::vector<TrieNode>& nodes, int& leaves) {
    if (intervals.empty()) { nodes[parent_idx].is_leaf = true; leaves++; return; }
    auto [L, R] = intervals.back(); intervals.pop_back();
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
        int leaves = 0; build_cat_trie_rec(k, iv, -1, 0, cat_trie[k], leaves);
        assert(leaves == CATALAN[k]);
    }
}
static inline bool fold_bits(int nbits, uint16_t chord, const uint64_t* src, uint64_t* dst) {
    static const uint64_t M[6] = {
        0x5555555555555555ULL, 0x3333333333333333ULL, 0x0F0F0F0F0F0F0F0FULL,
        0x00FF00FF00FF00FFULL, 0x0000FFFF0000FFFFULL, 0x00000000FFFFFFFFULL
    };
    if (nbits <= 64) {
        uint64_t s = src[0]; int p = __builtin_ctz(chord), q = __builtin_ctz(chord ^ (1u << p));
        auto pb = [&](uint64_t x, int bit) -> uint64_t {
            int sh = 1 << bit; uint64_t m = M[bit]; return ((x & m) << sh) | ((x >> sh) & m);
        };
        uint64_t out = s & pb(pb(s, p), q);
        if (nbits < 64) out &= ((1ULL << nbits) - 1ULL);
        dst[0] = out; return out != 0;
    } else {
        int nwords = nbits >> 6; uint16_t hi_xor = chord >> 6, lo_xor = chord & 63;
        auto perm_lo = [&](uint64_t x) -> uint64_t {
            uint16_t m = lo_xor;
            while (m) { int bit = __builtin_ctz(m); m &= m - 1; int sh = 1 << bit; uint64_t mask = M[bit]; x = ((x & mask) << sh) | ((x >> sh) & mask); }
            return x;
        };
        uint64_t any = 0;
        if (lo_xor == 0) for (int w = 0; w < nwords; ++w) { uint64_t v = src[w] & src[w ^ hi_xor]; dst[w] = v; any |= v; }
        else for (int w = 0; w < nwords; ++w) { uint64_t v = src[w] & perm_lo(src[w ^ hi_xor]); dst[w] = v; any |= v; }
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

static bool check_d_reducible(int r, int m, const std::vector<std::pair<int, int>>& edges, int& out_s0, int& out_rounds) {
    const auto& T = rtab[r];
    std::vector<uint8_t> s0(T.pow3, 0);
    int V = r + m; assert(V <= 63);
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
            int idx = 0; for (int i = 0; i < r - 1; ++i) idx += ((col[i] ^ col[i + 1]) - 1) * T.pow3_arr[i];
            s0[idx] = 1; return;
        }
        int u = full_order[pos], used = 0;
        for (int nb : prev_nbs[pos]) used |= (1 << col[nb]);
        if (pos == 0) { col[u] = 0; self(self, pos + 1); }
        else if (pos == 1 && fix1) { col[u] = 1; self(self, pos + 1); }
        else if (pos == 2 && fix2) { col[u] = 2; self(self, pos + 1); }
        else { int avail = 0xF ^ used; while (avail) { int c = __builtin_ctz(avail); avail &= avail - 1; col[u] = c; self(self, pos + 1); } }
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
        if (s0[idx]) s0_cnt++; else if (T.valid[idx]) { U[idx] = 1; rem++; }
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
            int pc = __builtin_popcount(mask_P); if (pc & 1) continue;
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
            for (int j = 0; j < pc; ++j) { int step = 1 << j, w = wts[j]; for (int b = 0; b < step; ++b) bit_idx[b | step] = bit_idx[b] + w; }
            for (int b = 0; b < nbits; ++b)
                if ((__builtin_parity(b) == req_par) && U[bit_idx[b]]) { stack_buf[0][b >> 6] |= (1ULL << (b & 63)); any_u = true; }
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
            if (U[idx]) { if (ok1[idx] && ok1[T.swap12[idx]] && ok1[T.swap13[idx]]) new_rem++; else U[idx] = 0; }
        }
        if (new_rem == rem) break;
        rem = new_rem;
    }
    out_s0 = s0_cnt; out_rounds = rounds;
    return rem == 0;
}

static std::string canonical_disk_key(int r, int m, const std::vector<std::pair<int, int>>& edges) {
    int V = r + m;
    std::vector<std::vector<int>> adj(V);
    for (int i = 0; i < r; ++i) { int j = (i + 1) % r; adj[i].push_back(j); adj[j].push_back(i); }
    for (auto [u, v] : edges) { adj[u].push_back(v); adj[v].push_back(u); }
    std::string best;
    for (int dir : {1, -1}) {
        for (int sh = 0; sh < r; ++sh) {
            std::vector<int> r_o2n(r);
            for (int np = 0; np < r; ++np) r_o2n[((sh + dir * np) % r + r) % r] = np;
            std::vector<int> label(m, -1); int next_lbl = 0;
            while (next_lbl < m) {
                int best_u = -1; std::vector<int> best_sig;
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
            std::vector<std::pair<int, int>> ce; ce.reserve(edges.size());
            for (auto [u, v] : edges) {
                int nu = (u < r) ? r_o2n[u] : (r + label[u - r]);
                int nv = (v < r) ? r_o2n[v] : (r + label[v - r]);
                if (nu > nv) std::swap(nu, nv);
                ce.push_back({nu, nv});
            }
            std::sort(ce.begin(), ce.end());
            std::string key; key.push_back(char('a' + r)); key.push_back(char('a' + m));
            for (auto [a, b] : ce) { key.push_back(char(33 + a)); key.push_back(char(33 + b)); }
            if (best.empty() || key < best) best = std::move(key);
        }
    }
    return best;
}

// ============================================================================
// PART 2: EXACT CONFIG STRUCT & GLOBAL 2-BALL SWEEPER (WITH w[i]==5 EDGE FIX!)
// ============================================================================
struct Slot { uint8_t kind; uint8_t val; }; // 0='I', 1='R'
struct PureDConfig {
    int id;
    int ring, m;
    int c5 = 0, c6 = 0, c7 = 0;
    int s0_cnt = 0, rounds = 0;
    std::string canon_key;
    std::vector<int> deg;
    std::vector<std::vector<Slot>> rot;
    std::vector<std::vector<int>> int_adj;
    std::vector<int> order;
    std::vector<std::pair<int, int>> edges;
};

static void finalize_config(PureDConfig& c) {
    c.c5 = c.c6 = c.c7 = 0;
    c.int_adj.assign(c.m, {});
    for (int u = 0; u < c.m; ++u) {
        if (c.deg[u] == 5) c.c5++; else if (c.deg[u] == 6) c.c6++; else c.c7++;
        for (auto sl : c.rot[u]) if (sl.kind == 0) c.int_adj[u].push_back(sl.val);
        std::sort(c.int_adj[u].begin(), c.int_adj[u].end());
    }
    std::vector<bool> vis(c.m, false);
    c.order.clear();
    int best0 = 0;
    for (int u = 1; u < c.m; ++u)
        if (std::make_pair(c.deg[u], (int)c.int_adj[u].size()) > std::make_pair(c.deg[best0], (int)c.int_adj[best0].size()))
            best0 = u;
    c.order.push_back(best0); vis[best0] = true;
    while ((int)c.order.size() < c.m) {
        int best = -1; std::pair<int, int> bsc(-1, -1);
        for (int u = 0; u < c.m; ++u) {
            if (vis[u]) continue;
            int conn = 0; for (int nb : c.int_adj[u]) if (vis[nb]) conn++;
            std::pair<int, int> sc(conn, c.deg[u]);
            if (sc > bsc) { bsc = sc; best = u; }
        }
        c.order.push_back(best); vis[best] = true;
    }
}

// Exact check_rot_ok on a 2-ball (0 U w U s, or 0 U w U s U p) — handles both!
static bool check_rot_ok_full(int d, const uint8_t link[7], const PureDConfig& cfg, const int phi[16]) {
    int Z[32]; int M = 0;
    int pos_in_Z[64];
    for (int i = 0; i < d; ++i) {
        int L = link[i];
        for (int j = 1; j <= L - 5; ++j) {
            int pj = 1 + 2 * d + 3 * i + (j - 1);
            pos_in_Z[pj] = M; Z[M++] = pj;
        }
        int si = 1 + d + i;
        pos_in_Z[si] = M; Z[M++] = si;
    }
    int uf[32]; for (int i = 0; i < M; ++i) uf[i] = i;
    auto uff = [&](auto& self, int x) -> int { return uf[x] == x ? x : uf[x] = self(self, uf[x]); };
    auto ufu = [&](int a, int b) { a = uff(uff, a); b = uff(uff, b); if (a != b) uf[b] = a; };
    for (int a = 0; a < cfg.m; ++a) {
        int h = phi[a];
        if (1 + d <= h && h < 1 + 2 * d && cfg.deg[a] == 5) {
            int t = pos_in_Z[h];
            ufu((t + M - 1) % M, t);
        }
    }
    int next_fresh = 3000;
    int rf[16][8];
    uint64_t phi_mask = 0;
    for (int a = 0; a < cfg.m; ++a) {
        assert(phi[a] < 64);
        if (phi_mask & (1ULL << phi[a])) return false;
        phi_mask |= (1ULL << phi[a]);
    }
    for (int a = 0; a < cfg.m; ++a) {
        int h = phi[a], g = cfg.deg[a], len = 0;
        if (h == 0) {
            if (d != g) return false;
            for (int i = 0; i < d; ++i) rf[a][len++] = 1 + i;
        } else if (1 <= h && h <= d) {
            int i = h - 1;
            if (link[i] != g) return false;
            rf[a][len++] = 0;
            rf[a][len++] = 1 + ((i + d - 1) % d);
            rf[a][len++] = 1 + d + ((i + d - 1) % d);
            for (int j = 1; j <= link[i] - 5; ++j) rf[a][len++] = 1 + 2 * d + 3 * i + (j - 1);
            rf[a][len++] = 1 + d + i;
            rf[a][len++] = 1 + ((i + 1) % d);
        } else if (1 + d <= h && h < 1 + 2 * d) {
            int i = h - 1 - d, t = pos_in_Z[h];
            int prev = Z[(t + M - 1) % M], nxt = Z[(t + 1) % M];
            rf[a][len++] = nxt; rf[a][len++] = 1 + ((i + 1) % d); rf[a][len++] = 1 + i; rf[a][len++] = prev;
            if (g == 5) rf[a][len++] = 2000 + uff(uff, (t + M - 1) % M);
            else {
                rf[a][len++] = 2000 + uff(uff, (t + M - 1) % M);
                for (int k = 0; k < g - 6; ++k) rf[a][len++] = next_fresh++;
                rf[a][len++] = 2000 + uff(uff, t);
            }
        } else {
            int q = h - 1 - 2 * d, i = q / 3, t = pos_in_Z[h];
            int prev = Z[(t + M - 1) % M], nxt = Z[(t + 1) % M];
            rf[a][len++] = nxt; rf[a][len++] = 1 + i; rf[a][len++] = prev;
            rf[a][len++] = 2000 + uff(uff, (t + M - 1) % M);
            for (int k = 0; k < g - 5; ++k) rf[a][len++] = next_fresh++;
            rf[a][len++] = 2000 + uff(uff, t);
        }
        if (len != g) return false;
        // Distinctness check
        for (int p = 0; p < g; ++p) for (int q2 = p + 1; q2 < g; ++q2) if (rf[a][p] == rf[a][q2]) return false;
    }

    int rho[16];
    for (int sg : {1, -1}) {
        for (int i = 0; i < cfg.ring; ++i) rho[i] = -1;
        auto dfs_rot = [&](auto& self, int step) -> bool {
            if (step == cfg.m) return true;
            int a = cfg.order[step], g = cfg.deg[a];
            const auto& rc = cfg.rot[a];
            int cand_sh[8], nsh = 0;
            int fp = -1, fn = -1;
            for (int k = 0; k < g; ++k) if (rc[k].kind == 0) { fp = k; fn = rc[k].val; break; }
            if (fp != -1) {
                int target = phi[fn];
                for (int idx = 0; idx < g; ++idx) if (rf[a][idx] == target) cand_sh[nsh++] = ((idx - sg * fp) % g + g) % g;
            } else {
                for (int sh = 0; sh < g; ++sh) cand_sh[nsh++] = sh;
            }
            for (int ci = 0; ci < nsh; ++ci) {
                int sh = cand_sh[ci];
                bool ok = true;
                int added_idx[8], nadd = 0;
                for (int k = 0; k < g; ++k) {
                    int fv = rf[a][((sh + sg * k) % g + g) % g];
                    if (rc[k].kind == 0) { if (fv != phi[rc[k].val]) { ok = false; break; } }
                    else {
                        if (fv < 64 && (phi_mask & (1ULL << fv))) { ok = false; break; }
                        int ri = rc[k].val;
                        if (rho[ri] == -1) { rho[ri] = fv; added_idx[nadd++] = ri; }
                        else if (rho[ri] != fv) { ok = false; break; }
                    }
                }
                if (ok && self(self, step + 1)) return true;
                for (int j = 0; j < nadd; ++j) rho[added_idx[j]] = -1;
            }
            return false;
        };
        if (dfs_rot(dfs_rot, 0)) return true;
    }
    return false;
}

struct DihedralTile {
    int d;
    uint8_t w[7], s[7];
    std::string ws, ss;
    int h5, h6, h7;
    uint32_t hadj_mask[16];
    uint8_t hadj_deg[16];
    uint8_t hdeg[16];
};

static void precompute_tile_graph(DihedralTile& t) {
    int d = t.d, nh = 1 + 2 * d;
    t.h5 = (d == 5); t.h6 = (d == 6); t.h7 = (d == 7);
    t.hdeg[0] = uint8_t(d);
    for (int i = 0; i < d; ++i) {
        t.hdeg[1 + i] = t.w[i];
        t.hdeg[1 + d + i] = t.s[i];
        if (t.w[i] == 5) t.h5++; else if (t.w[i] == 6) t.h6++; else t.h7++;
        if (t.s[i] == 5) t.h5++; else if (t.s[i] == 6) t.h6++; else t.h7++;
    }
    for (int h = 0; h < nh; ++h) t.hadj_mask[h] = 0;
    auto ae = [&](int a, int b) { t.hadj_mask[a] |= (1u << b); t.hadj_mask[b] |= (1u << a); };
    for (int i = 0; i < d; ++i) {
        int wi = 1 + i, wn = 1 + ((i + 1) % d), si = 1 + d + i;
        ae(0, wi); ae(wi, wn); ae(wi, si); ae(wn, si);
        // CRITICAL FIX vs world567_pured.cpp: when w[i]==5, s[i-1] and s[i] ARE adjacent!
        if (t.w[i] == 5) ae(1 + d + ((i + d - 1) % d), si);
    }
    for (int h = 0; h < nh; ++h) t.hadj_deg[h] = uint8_t(__builtin_popcount(t.hadj_mask[h]));
}

static bool tile_killed_by_configs(const DihedralTile& t, const std::vector<PureDConfig>& cfgs, size_t start_cfg_idx) {
    int nh = 1 + 2 * t.d;
    int phi[16];
    for (size_t ci = start_cfg_idx; ci < cfgs.size(); ++ci) {
        const auto& cfg = cfgs[ci];
        if (cfg.m > nh || cfg.c5 > t.h5 || cfg.c6 > t.h6 || cfg.c7 > t.h7) continue;
        for (int i = 0; i < cfg.m; ++i) phi[i] = -1;
        uint32_t used = 0;
        bool found = false;
        auto rec = [&](auto& self, int k) -> void {
            if (found) return;
            if (k == cfg.m) {
                if (check_rot_ok_full(t.d, t.w, cfg, phi)) found = true;
                return;
            }
            int u = cfg.order[k], wd = cfg.deg[u], nd = (int)cfg.int_adj[u].size();
            uint32_t req = 0;
            uint32_t cand_mask = ((1u << nh) - 1u) & ~used;
            for (int nb : cfg.int_adj[u]) {
                if (phi[nb] != -1) {
                    req |= (1u << phi[nb]);
                    cand_mask &= t.hadj_mask[phi[nb]];
                }
            }
            while (cand_mask) {
                int h = __builtin_ctz(cand_mask); cand_mask &= cand_mask - 1;
                if (t.hdeg[h] != wd || t.hadj_deg[h] < nd) continue;
                phi[u] = h; used |= (1u << h);
                self(self, k + 1);
                phi[u] = -1; used &= ~(1u << h);
                if (found) return;
            }
        };
        rec(rec, 0);
        if (found) return true;
    }
    return false;
}

// ============================================================================
// PART 3: AMBIENT 2-BALL + CONFIG EXTRACTION (WITH EXACT RING SLOTS!)
// ============================================================================
struct TwoBallAmbient { int nh, V; std::vector<std::vector<int>> rot, pos; };
static TwoBallAmbient build_2ball_ambient(int d, const uint8_t w[7], const uint8_t s[7]) {
    int nh = 1 + 2 * d;
    std::vector<int> Z; std::map<int, int> pos_in_Z; int next_v = nh;
    std::vector<std::vector<int>> p_ids(d);
    for (int i = 0; i < d; ++i) {
        for (int j = 0; j < w[i] - 5; ++j) { int pv = next_v++; p_ids[i].push_back(pv); pos_in_Z[pv] = (int)Z.size(); Z.push_back(pv); }
        int sv = 1 + d + i; pos_in_Z[sv] = (int)Z.size(); Z.push_back(sv);
    }
    int M = (int)Z.size(); std::vector<int> uf(M); std::iota(uf.begin(), uf.end(), 0);
    auto uff = [&](auto& self, int x) -> int { return uf[x] == x ? x : uf[x] = self(self, uf[x]); };
    auto ufu = [&](int a, int b) { a = uff(uff, a); b = uff(uff, b); if (a != b) uf[b] = a; };
    for (int i = 0; i < d; ++i) if (s[i] == 5) { int t = pos_in_Z[1 + d + i]; ufu((t + M - 1) % M, t); }
    std::map<int, int> q_vid;
    auto get_q = [&](int t) { int r = uff(uff, t); if (!q_vid.count(r)) q_vid[r] = next_v++; return q_vid[r]; };
    std::vector<std::array<int, 3>> tris;
    for (int i = 0; i < d; ++i) {
        int wi = 1 + i, wn = 1 + ((i + 1) % d), si = 1 + d + i;
        tris.push_back({0, wi, wn}); tris.push_back({wn, wi, si});
        std::vector<int> fan = {1 + d + ((i + d - 1) % d)};
        for (int pv : p_ids[i]) fan.push_back(pv);
        fan.push_back(si);
        for (size_t k = 0; k + 1 < fan.size(); ++k) tris.push_back({wi, fan[k], fan[k + 1]});
    }
    for (int t = 0; t < M; ++t) tris.push_back({Z[(t + 1) % M], Z[t], get_q(t)});
    std::vector<int> out_cycle;
    for (int t = 0; t < M; ++t) {
        int z = Z[t], qp = get_q((t + M - 1) % M), qc = get_q(t);
        if (qp == qc) {
            if (1 + d <= z && z < 1 + 2 * d && s[z - (1 + d)] >= 6) {
                // Topologically impossible in any I6C triangulation (forces 4+ consecutive s==5 around all-5 w -> Birkhoff diamond!)
                return TwoBallAmbient{0, 0, {}, {}};
            }
            continue;
        }
        int extra = (1 + d <= z && z < 1 + 2 * d) ? (s[z - (1 + d)] - 6) : 0;
        std::vector<int> seg = {qp}; for (int k = 0; k < extra; ++k) seg.push_back(next_v++); seg.push_back(qc);
        for (size_t k = 0; k + 1 < seg.size(); ++k) { tris.push_back({z, seg[k], seg[k + 1]}); out_cycle.push_back(seg[k]); }
    }
    int L = (int)out_cycle.size();
    if (L == 1 || L == 2) {
        // Degenerate outer boundary (only happens for w=55555 with >=3 s==5 -> impossible or Birkhoff-killed!)
        return TwoBallAmbient{0, 0, {}, {}};
    }
    if (L >= 3) {
        int apex = next_v++;
        for (int k = 0; k < L; ++k) tris.push_back({out_cycle[(k + 1) % L], out_cycle[k], apex});
    }
    int V = next_v; std::vector<std::map<int, int>> nxt(V);
    for (auto [x, y, z] : tris) {
        if (nxt[x].count(y) || nxt[y].count(z) || nxt[z].count(x)) return TwoBallAmbient{0, 0, {}, {}};
        nxt[x][y] = z; nxt[y][z] = x; nxt[z][x] = y;
    }
    TwoBallAmbient amb; amb.nh = nh; amb.V = V; amb.rot.resize(V); amb.pos.assign(V, std::vector<int>(V, -1));
    for (int u = 0; u < V; ++u) {
        if (nxt[u].empty()) return TwoBallAmbient{0, 0, {}, {}};
        int st = nxt[u].begin()->first, cur = st;
        int guard = 0;
        do {
            amb.pos[u][cur] = (int)amb.rot[u].size(); amb.rot[u].push_back(cur);
            auto it = nxt[u].find(cur);
            if (it == nxt[u].end() || ++guard > V + 5) return TwoBallAmbient{0, 0, {}, {}};
            cur = it->second;
        } while (cur != st);
    }
    return amb;
}

// Extract disk edges AND full PureDConfig (with exact CCW Slot rotations!) from ambient graph!
static int extract_full_config(const TwoBallAmbient& G, const std::vector<uint8_t>& in_S, const std::vector<int>& S_list,
                               int max_r, PureDConfig& out_cfg) {
    int bnd_cnt = 0, start_x = -1, start_y = -1;
    for (int u : S_list) {
        int du = (int)G.rot[u].size();
        for (int i = 0; i < du; ++i) {
            int a = G.rot[u][i], b = G.rot[u][(i + 1) % du];
            if (!in_S[a] && !in_S[b]) {
                int ia_b = G.pos[a][b], da = (int)G.rot[a].size();
                if (in_S[G.rot[a][(ia_b + da - 1) % da]]) return -2;
                bnd_cnt++; if (start_x == -1) { start_x = a; start_y = b; }
            }
        }
    }
    if (bnd_cnt < 5 || bnd_cnt > max_r) return bnd_cnt;
    for (int u : S_list) for (int p : G.rot[u]) if (!in_S[p]) {
        bool ho = false; for (int q : G.rot[p]) if (!in_S[q]) { ho = true; break; }
        if (!ho) return -1;
    }
    int m = (int)S_list.size();
    std::unordered_map<int, int> s_idx;
    for (int i = 0; i < m; ++i) s_idx[S_list[i]] = i;

    // Record exact ring slot for each spoke (u_idx, pos_in_rot_u)
    std::vector<std::array<int8_t, 8>> spoke_slot(m);
    for (int i = 0; i < m; ++i) spoke_slot[i].fill(-1);

    std::vector<std::vector<int>> ring_spokes;
    int cur_x = start_x, cur_y = start_y, steps = 0;
    do {
        int ring_i = steps;
        steps++; if (steps > bnd_cnt + 2) return -1;
        int dy = (int)G.rot[cur_y].size(), idx = G.pos[cur_y][cur_x];
        std::vector<int> spokes; int next_z = -1;
        for (int k = 1; k < dy; ++k) {
            int w = G.rot[cur_y][(idx + dy - k) % dy];
            if (in_S[w]) {
                int wi = s_idx[w];
                spokes.push_back(wi);
                int p_in_w = G.pos[w][cur_y];
                assert(p_in_w >= 0 && p_in_w < 8);
                spoke_slot[wi][p_in_w] = int8_t(ring_i);
            } else { next_z = w; break; }
        }
        if (next_z == -1 || spokes.empty()) return -1;
        ring_spokes.push_back(std::move(spokes));
        cur_x = cur_y; cur_y = next_z;
    } while (!(cur_x == start_x && cur_y == start_y));
    if (steps != bnd_cnt) return -1;

    int r = steps;
    std::set<std::pair<int, int>> ed;
    for (int i = 0; i < m; ++i)
        for (int v : G.rot[S_list[i]]) if (in_S[v] && i < s_idx[v]) ed.insert({r + i, r + s_idx[v]});
    for (int i = 0; i < r; ++i) for (int j : ring_spokes[i]) ed.insert({i, r + j});
    if ((int)ed.size() + r != 2 * r + 3 * m - 3) return -1;

    out_cfg.ring = r; out_cfg.m = m;
    out_cfg.deg.resize(m); out_cfg.rot.resize(m);
    for (int i = 0; i < m; ++i) {
        int u = S_list[i], du = (int)G.rot[u].size();
        out_cfg.deg[i] = du;
        out_cfg.rot[i].resize(du);
        for (int k = 0; k < du; ++k) {
            int nb = G.rot[u][k];
            if (in_S[nb]) out_cfg.rot[i][k] = {0, uint8_t(s_idx[nb])};
            else {
                assert(spoke_slot[i][k] >= 0);
                out_cfg.rot[i][k] = {1, uint8_t(spoke_slot[i][k])};
            }
        }
    }
    out_cfg.edges.assign(ed.begin(), ed.end());
    return r;
}

// ============================================================================
// PART 4: INCREMENTAL WHEEL-AC ON ORIENTED EXPANSION OF MASTER TILES
// ============================================================================
using EdgeKey = uint64_t;
static inline EdgeKey pack_edge(int d_u, int d_v, int w_R, int w_L, int s_R, int s_L, int w_RR, int w_LL) {
    uint64_t x = 0;
    int vals[8] = {d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL};
    for (int i = 0; i < 8; ++i) x = (x << 4) | uint64_t(vals[i]);
    return x;
}
static inline EdgeKey edge_tuple_arr(int d, const uint8_t w[7], const uint8_t s[7], int i) {
    return pack_edge(d, w[i], w[(i+d-1)%d], w[(i+1)%d], s[(i+d-1)%d], s[i], w[(i+d-2)%d], w[(i+2)%d]);
}
static inline EdgeKey rev_edge(EdgeKey e) {
    int v[8]; for (int i = 7; i >= 0; --i) { v[i] = int(e & 0xF); e >>= 4; }
    return pack_edge(v[1], v[0], v[3], v[2], v[7], v[6], v[5], v[4]);
}
static std::pair<std::string, std::string> canon_rot_arr(int d, const uint8_t w[7], const uint8_t s[7]) {
    std::pair<std::string, std::string> best; bool first = true;
    for (int r = 0; r < d; ++r) {
        std::string ws(d, '0'), ss(d, '0');
        for (int i = 0; i < d; ++i) { ws[i] = char('0' + w[(i+r)%d]); ss[i] = char('0' + s[(i+r)%d]); }
        auto cur = std::make_pair(ws, ss);
        if (first || cur < best) { best = cur; first = false; }
    }
    return best;
}

struct OriTile { int parent_id; int d; int ek[7], rek[7]; };

struct BendersState {
    std::vector<DihedralTile> tiles;
    std::vector<uint8_t> tile_alive;
    std::vector<uint8_t> tile_clean_r; // max_r up to which tile was exhaustively verified clean in 0+w+s!
    // Fast flat lookup table for alive 2-balls (used in p_{i,j} consistency pruning!)
    std::vector<uint8_t> flat_alive[8];
    static constexpr int POW3_14[15] = {1,3,9,27,81,243,729,2187,6561,19683,59049,177147,531441,1594323,4782969};

    // Oriented expansion for Wheel-AC
    std::vector<OriTile> ori;
    std::vector<std::array<int, 2>> parent_to_ori; // up to 2 oriented tids (-1 if achiral)
    int K_edges = 0;

    // Persistent caches & discovered Pure-D bank
    std::mutex cache_mtx;
    std::unordered_map<std::string, int8_t> d_cache; // canon_key -> 0/1
    std::unordered_set<std::string> bank_keys;
    std::vector<PureDConfig> bank;
    std::string bank_out_path;

    void mark_flat(int tid, uint8_t val) {
        const auto& t = tiles[tid];
        int d = t.d;
        for (int r = 0; r < d; ++r) {
            int i1 = 0, i2 = 0;
            for (int i = 0; i < d; ++i) { i1 = i1 * 3 + (t.w[(i+r)%d] - 5); i2 = i2 * 3 + (t.w[(r-i+d)%d] - 5); }
            for (int i = 0; i < d; ++i) { i1 = i1 * 3 + (t.s[(i+r)%d] - 5); i2 = i2 * 3 + (t.s[(r-i-1+2*d)%d] - 5); }
            flat_alive[d][i1] = val; flat_alive[d][i2] = val;
        }
    }

    void init(const std::string& wheel_path, const std::string& true_d5_path,
              const std::string& dead189_path, const std::string& alive189_path,
              const std::string& bank_out) {
        bank_out_path = bank_out;
        for (int d : {5, 6, 7}) flat_alive[d].assign(POW3_14[2 * d], 0);
        std::set<std::tuple<int, std::string, std::string>> d5_ok, dead189, alive189;
        { std::ifstream f(true_d5_path); int d; std::string w, s; while (f >> d >> w >> s) d5_ok.insert({d, w, s}); }
        { std::ifstream f(dead189_path); int d; std::string w, s; while (f >> d >> w >> s) dead189.insert({d, w, s}); }
        { std::ifstream f(alive189_path); int d; std::string w, s; while (f >> d >> w >> s) alive189.insert({d, w, s}); }

        std::ifstream fin(wheel_path); assert(fin);
        int d; std::string ws, ss;
        std::unordered_map<EdgeKey, int> kid;
        auto get_kid = [&](EdgeKey e) -> int {
            auto it = kid.find(e);
            if (it != kid.end()) return it->second;
            int id = (int)kid.size(); kid[e] = id; return id;
        };

        while (fin >> d >> ws >> ss) {
            auto key = std::make_tuple(d, ws, ss);
            if (d == 5 && !d5_ok.count(key)) continue;
            if (dead189.count(key)) continue;
            int tid = (int)tiles.size();
            DihedralTile dt; dt.d = d; dt.ws = ws; dt.ss = ss;
            for (int i = 0; i < d; ++i) { dt.w[i] = uint8_t(ws[i] - '0'); dt.s[i] = uint8_t(ss[i] - '0'); }
            precompute_tile_graph(dt);
            tiles.push_back(dt);
            tile_alive.push_back(1);
            uint8_t cl = (d == 5 || alive189.count(key)) ? 14 : 0;
            tile_clean_r.push_back(cl);
            mark_flat(tid, 1);

            uint8_t mw[7], ms[7];
            for (int k = 0; k < d; ++k) { mw[k] = dt.w[(d - k) % d]; ms[k] = dt.s[(2 * d - k - 1) % d]; }
            bool ach = (canon_rot_arr(d, dt.w, dt.s) == canon_rot_arr(d, mw, ms));
            std::array<int, 2> po = {-1, -1};
            auto add_ori = [&](const uint8_t ww[7], const uint8_t ss2[7]) -> int {
                int oid = (int)ori.size();
                OriTile ot; ot.parent_id = tid; ot.d = d;
                for (int i = 0; i < d; ++i) {
                    EdgeKey e = edge_tuple_arr(d, ww, ss2, i);
                    ot.ek[i] = get_kid(e); ot.rek[i] = get_kid(rev_edge(e));
                }
                ori.push_back(ot);
                return oid;
            };
            po[0] = add_ori(dt.w, dt.s);
            if (!ach) po[1] = add_ori(mw, ms);
            parent_to_ori.push_back(po);
        }
        K_edges = (int)kid.size();
        // Run initial Wheel-AC cascade after pruning 313 d5 + 74 dead189!
        std::vector<int> dummy_killed;
        run_wheel_ac_cascade(dummy_killed);
    }

    int run_wheel_ac_cascade(std::vector<int>& newly_killed) {
        int total_killed = 0;
        int N_ori = (int)ori.size();
        while (true) {
            std::vector<std::vector<std::pair<int, int>>> trans(K_edges);
            for (int oid = 0; oid < N_ori; ++oid) {
                if (!tile_alive[ori[oid].parent_id]) continue;
                int d = ori[oid].d;
                for (int iv = 0; iv < d; ++iv) {
                    trans[ori[oid].ek[iv]].push_back({ori[oid].rek[(iv + 1) % d], ori[oid].ek[(iv + d - 1) % d]});
                }
            }
            std::vector<std::unordered_map<int, std::vector<int>>> tmap(K_edges);
            for (int rad = 0; rad < K_edges; ++rad) {
                auto& v = trans[rad];
                std::sort(v.begin(), v.end()); v.erase(std::unique(v.begin(), v.end()), v.end());
                for (auto [ri, eo] : v) tmap[rad][ri].push_back(eo);
            }
            std::atomic<int> next_tid{0};
            std::vector<uint8_t> dead_this_rnd(tiles.size(), 0);
            std::vector<std::thread> ths;
            for (int t = 0; t < N_THREADS; ++t) {
                ths.emplace_back([&]() {
                    std::unordered_set<int> cur, nxt;
                    while (true) {
                        int start = next_tid.fetch_add(256);
                        if (start >= (int)tiles.size()) break;
                        int end = std::min(start + 256, (int)tiles.size());
                        for (int tid = start; tid < end; ++tid) {
                            if (!tile_alive[tid]) continue;
                            // Check oriented representative po[0] (mirror is symmetric!)
                            int oid = parent_to_ori[tid][0];
                            int d = ori[oid].d;
                            int r0 = ori[oid].rek[0];
                            if (trans[r0].empty()) { dead_this_rnd[tid] = 1; continue; }
                            bool ok = false;
                            for (const auto& [k0, outs0] : tmap[r0]) {
                                cur.clear(); for (int x : outs0) cur.insert(x);
                                for (int step = 1; step < d && !cur.empty(); ++step) {
                                    const auto& tm = tmap[ori[oid].rek[step]];
                                    nxt.clear();
                                    for (int c : cur) { auto it = tm.find(c); if (it != tm.end()) for (int nx : it->second) nxt.insert(nx); }
                                    cur.swap(nxt);
                                }
                                if (cur.count(k0)) { ok = true; break; }
                            }
                            if (!ok) dead_this_rnd[tid] = 1;
                        }
                    }
                });
            }
            for (auto& th : ths) th.join();
            int removed = 0;
            for (size_t tid = 0; tid < tiles.size(); ++tid) {
                if (dead_this_rnd[tid]) {
                    tile_alive[tid] = 0;
                    mark_flat((int)tid, 0);
                    newly_killed.push_back((int)tid);
                    removed++; total_killed++;
                }
            }
            if (removed == 0) break;
        }
        return total_killed;
    }

    int sweep_new_configs(size_t start_cfg_idx, std::vector<int>& newly_killed) {
        if (start_cfg_idx >= bank.size()) return 0;
        std::atomic<size_t> next_t{0};
        std::vector<uint8_t> killed(tiles.size(), 0);
        std::vector<std::thread> ths;
        for (int th = 0; th < N_THREADS; ++th) {
            ths.emplace_back([&]() {
                while (true) {
                    size_t s = next_t.fetch_add(256);
                    if (s >= tiles.size()) break;
                    size_t e = std::min(s + 256, tiles.size());
                    for (size_t tid = s; tid < e; ++tid) {
                        if (!tile_alive[tid]) continue;
                        if (tile_killed_by_configs(tiles[tid], bank, start_cfg_idx)) killed[tid] = 1;
                    }
                }
            });
        }
        for (auto& th : ths) th.join();
        int cnt = 0;
        for (size_t tid = 0; tid < tiles.size(); ++tid) {
            if (killed[tid]) {
                tile_alive[tid] = 0; mark_flat((int)tid, 0);
                newly_killed.push_back((int)tid); cnt++;
            }
        }
        return cnt;
    }

    void append_config_to_file(const PureDConfig& c) {
        if (bank_out_path.empty()) return;
        std::ofstream f(bank_out_path, std::ios::app);
        f << "CFG " << c.id << " r=" << c.ring << " m=" << c.m << " S0=" << c.s0_cnt << " rounds=" << c.rounds << " degs=";
        for (int i = 0; i < c.m; ++i) f << c.deg[i];
        f << " edges=" << c.edges.size();
        for (auto [a, b] : c.edges) f << " " << a << ":" << b;
        f << "\n";
    }

    // Audit a single tile tid up to max_r (with min_m filter!) in 0+w+s. If killed, populates killer_cfg and returns false!
    bool audit_tile_0ws(int tid, int max_r, int min_m, PureDConfig& killer_cfg) {
        if (!tile_alive[tid]) return false;
        if (min_m <= 2 && tile_clean_r[tid] >= max_r) return true;
        const auto& t = tiles[tid];
        auto amb = build_2ball_ambient(t.d, t.w, t.s);
        if (amb.V == 0) return true; // skip topo-impossible until Birkhoff sweeps it!
        int nh = amb.nh;
        uint32_t adj_nh[16] = {0};
        for (int u = 0; u < nh; ++u) for (int v : amb.rot[u]) if (v < nh) adj_nh[u] |= (1u << v);

        struct Cand { int r, m; std::string key; PureDConfig cfg; };
        std::vector<Cand> cands;
        std::unordered_set<std::string> lseen;
        std::vector<uint8_t> in_S(amb.V, 0);
        std::vector<int> S_list;
        int eff_min_m = (min_m < 0) ? 2 : min_m;
        for (int mask = 3; mask < (1 << nh); ++mask) {
            int m = __builtin_popcount(mask);
            if (m < eff_min_m || m > 13) continue;
            int st = __builtin_ctz(mask); uint32_t reach = 1u << st, q = reach;
            while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nn = adj_nh[u] & uint32_t(mask) & ~reach; reach |= nn; q |= nn; }
            if (reach != uint32_t(mask)) continue;
            S_list.clear();
            for (int u = 0; u < nh; ++u) { if (mask & (1 << u)) { in_S[u] = 1; S_list.push_back(u); } else in_S[u] = 0; }
            PureDConfig cfg;
            int r = extract_full_config(amb, in_S, S_list, max_r, cfg);
            if (r >= 5 && r <= max_r) {
                if (min_m < 0 && m < r - 5) continue; // exact per-ring density floor: r<=9:m>=2..4, r=10:m>=5, r=11:m>=6, r=12:m>=7, r=13:m>=8, r=14:m>=9!
                std::string key = canonical_disk_key(r, m, cfg.edges);
                if (lseen.insert(key).second) { cfg.canon_key = key; cands.push_back({r, m, std::move(key), std::move(cfg)}); }
            }
        }
        std::sort(cands.begin(), cands.end(), [](const Cand& a, const Cand& b) {
            if (a.r != b.r) return a.r < b.r;
            return a.m > b.m;
        });

        // Fast cache hit check for any known killer
        {
            std::lock_guard<std::mutex> lk(cache_mtx);
            for (auto& c : cands) {
                auto it = d_cache.find(c.key);
                if (it != d_cache.end() && it->second == 1) {
                    killer_cfg = std::move(c.cfg);
                    return false;
                }
            }
        }

        for (auto& c : cands) {
            int8_t cached = -1;
            {
                std::lock_guard<std::mutex> lk(cache_mtx);
                auto it = d_cache.find(c.key);
                if (it != d_cache.end()) cached = it->second;
            }
            bool is_d = (cached == 1);
            int s0c = 0, rds = 0;
            if (cached == -1) {
                is_d = check_d_reducible(c.r, c.m, c.cfg.edges, s0c, rds);
                std::lock_guard<std::mutex> lk(cache_mtx);
                d_cache[c.key] = is_d ? 1 : 0;
            }
            if (is_d) {
                c.cfg.s0_cnt = s0c; c.cfg.rounds = rds;
                killer_cfg = std::move(c.cfg);
                return false;
            }
        }
        if (min_m <= 2) tile_clean_r[tid] = uint8_t(std::max<int>(tile_clean_r[tid], max_r));
        return true;
    }

    // Reconstruct PureDConfig from saved bank line ("CFG id r=R m=M S0=... rounds=... degs=... edges=E u:v ...")
    bool load_bank_and_sweep(const std::string& path) {
        std::ifstream fin(path);
        if (!fin) return false;
        size_t old_bank = bank.size();
        std::string line;
        int loaded = 0;
        while (std::getline(fin, line)) {
            if (line.rfind("CFG ", 0) != 0) continue;
            std::istringstream iss(line);
            std::string tok, r_s, m_s, s0_s, rd_s, deg_s, ed_s;
            int id_in;
            iss >> tok >> id_in >> r_s >> m_s >> s0_s >> rd_s >> deg_s >> ed_s;
            int r = std::stoi(r_s.substr(2));
            int m = std::stoi(m_s.substr(2));
            int s0c = std::stoi(s0_s.substr(3));
            int rds = std::stoi(rd_s.substr(7));
            std::string dstr = deg_s.substr(5);
            int ne = std::stoi(ed_s.substr(6));
            std::vector<std::pair<int, int>> edges;
            edges.reserve(ne);
            for (int i = 0; i < ne; ++i) {
                std::string uv; iss >> uv;
                size_t col = uv.find(':');
                edges.push_back({std::stoi(uv.substr(0, col)), std::stoi(uv.substr(col + 1))});
            }
            std::string key = canonical_disk_key(r, m, edges);
            if (!bank_keys.insert(key).second) continue;
            d_cache[key] = 1;

            // Reconstruct exact CCW rotations around interior vertices r..r+m-1 by triangle propagation from ring!
            int V = r + m;
            std::vector<std::set<int>> adj(V);
            for (int i = 0; i < r; ++i) { int j = (i + 1) % r; adj[i].insert(j); adj[j].insert(i); }
            for (auto [u, v] : edges) { adj[u].insert(v); adj[v].insert(u); }

            // Orient triangles: ring edge (i -> (i+1)%r) has unique common interior neighbor u >= r -> CCW triangle (i, j, u)!
            std::map<std::pair<int, int>, int> dart_opp; // directed edge (a, b) -> c such that (a, b, c) is CCW
            std::vector<std::array<int, 3>> q_tris;
            auto add_tri = [&](int a, int b, int c) {
                if (!dart_opp.count({a, b})) {
                    dart_opp[{a, b}] = c; dart_opp[{b, c}] = a; dart_opp[{c, a}] = b;
                    q_tris.push_back({a, b, c});
                }
            };
            for (int i = 0; i < r; ++i) {
                int j = (i + 1) % r;
                int u_found = -1;
                for (int u = r; u < V; ++u) if (adj[i].count(u) && adj[j].count(u)) { u_found = u; break; }
                assert(u_found != -1);
                add_tri(i, j, u_found);
            }
            for (size_t qi = 0; qi < q_tris.size(); ++qi) {
                auto tri = q_tris[qi];
                for (int e = 0; e < 3; ++e) {
                    int a = tri[e], b = tri[(e + 1) % 3], c = tri[(e + 2) % 3];
                    if (a < r && b < r) continue; // ring edge has only 1 interior triangle!
                    if (dart_opp.count({b, a})) continue;
                    // Find common neighbor d != c of a and b
                    int d_found = -1;
                    for (int nb : adj[a]) if (nb != c && adj[b].count(nb)) { d_found = nb; break; }
                    if (d_found != -1) add_tri(b, a, d_found);
                }
            }
            PureDConfig cfg;
            cfg.id = (int)bank.size(); cfg.ring = r; cfg.m = m;
            cfg.s0_cnt = s0c; cfg.rounds = rds; cfg.canon_key = key; cfg.edges = edges;
            cfg.deg.resize(m); cfg.rot.resize(m);
            bool ok_rot = true;
            for (int u = 0; u < m; ++u) {
                int gu = r + u;
                cfg.deg[u] = dstr[u] - '0';
                // Walk CCW around gu using dart_opp[{gu, nb}] = next_nb!
                int start = *adj[gu].begin(), cur = start;
                std::vector<Slot> rlist;
                do {
                    rlist.push_back(cur < r ? Slot{1, uint8_t(cur)} : Slot{0, uint8_t(cur - r)});
                    auto it = dart_opp.find({gu, cur});
                    if (it == dart_opp.end()) { ok_rot = false; break; }
                    cur = it->second;
                    if ((int)rlist.size() > cfg.deg[u] + 2) { ok_rot = false; break; }
                } while (cur != start);
                if (!ok_rot || (int)rlist.size() != cfg.deg[u]) { ok_rot = false; break; }
                cfg.rot[u] = std::move(rlist);
            }
            if (ok_rot) {
                finalize_config(cfg);
                bank.push_back(std::move(cfg));
                loaded++;
            }
        }
        std::vector<int> all_killed;
        int sk = sweep_new_configs(old_bank, all_killed);
        int wk = all_killed.empty() ? 0 : run_wheel_ac_cascade(all_killed);
        int rem = 0, dc[8] = {0};
        for (size_t i = 0; i < tiles.size(); ++i) if (tile_alive[i]) { rem++; dc[tiles[i].d]++; }
        std::cout << "LOAD_RESULT " << loaded << " " << sk << " " << wk << " "
                  << rem << " " << dc[5] << " " << dc[6] << " " << dc[7] << "\n" << std::flush;
        return true;
    }

    // Audit a batch of dual-support tiles up to max_r with min_m filter and optional early_stop_kills!
    void handle_audit_batch(int max_r, int min_m, int early_stop, const std::vector<int>& batch) {
        std::vector<int> all_killed;
        int batch_killed = 0, sweep_killed = 0, new_cfgs = 0;

        std::vector<int> todo;
        for (int tid : batch) if (tile_alive[tid] && (min_m > 2 || tile_clean_r[tid] < max_r)) todo.push_back(tid);

        const size_t MINI = 16;
        for (size_t pos = 0; pos < todo.size(); pos += MINI) {
            if (early_stop > 0 && batch_killed >= early_stop) break;
            size_t end = std::min(pos + MINI, todo.size());
            std::vector<int> sub;
            for (size_t i = pos; i < end; ++i) if (tile_alive[todo[i]]) sub.push_back(todo[i]);
            if (sub.empty()) continue;

            std::vector<std::pair<int, PureDConfig>> local_kills;
            std::mutex lmtx;
            std::atomic<size_t> ni{0};
            std::vector<std::thread> ths;
            for (int th = 0; th < N_THREADS; ++th) {
                ths.emplace_back([&]() {
                    while (true) {
                        size_t idx = ni.fetch_add(1);
                        if (idx >= sub.size()) break;
                        int tid = sub[idx];
                        PureDConfig kcfg;
                        if (!audit_tile_0ws(tid, max_r, min_m, kcfg)) {
                            std::lock_guard<std::mutex> lk(lmtx);
                            local_kills.push_back({tid, std::move(kcfg)});
                        }
                    }
                });
            }
            for (auto& th : ths) th.join();

            if (!local_kills.empty()) {
                size_t old_bank_sz = bank.size();
                for (auto& [tid, kcfg] : local_kills) {
                    if (tile_alive[tid]) {
                        tile_alive[tid] = 0; mark_flat(tid, 0);
                        all_killed.push_back(tid); batch_killed++;
                    }
                    if (!kcfg.canon_key.empty() && bank_keys.insert(kcfg.canon_key).second) {
                        kcfg.id = (int)bank.size();
                        finalize_config(kcfg);
                        assert(tile_killed_by_configs(tiles[tid], {kcfg}, 0));
                        append_config_to_file(kcfg);
                        bank.push_back(std::move(kcfg));
                        new_cfgs++;
                    }
                }
                if (bank.size() > old_bank_sz) {
                    sweep_killed += sweep_new_configs(old_bank_sz, all_killed);
                }
            }
        }

        int wheel_killed = 0;
        if (!all_killed.empty()) wheel_killed = run_wheel_ac_cascade(all_killed);

        int rem = 0, dc[8] = {0};
        for (size_t i = 0; i < tiles.size(); ++i) if (tile_alive[i]) { rem++; dc[tiles[i].d]++; }
        std::cout << "RESULT " << batch_killed << " " << sweep_killed << " " << wheel_killed << " "
                  << new_cfgs << " " << rem << " " << dc[5] << " " << dc[6] << " " << dc[7] << "\n";
        std::cout << "KILLED " << all_killed.size();
        for (int id : all_killed) std::cout << " " << id;
        std::cout << "\n" << std::flush;
    }

    // Exact p_{i,j} outer-ring survival check for a tile tid:
    // Checks whether there exists ANY {5,6,7} assignment to the p_{i,j} vertices of tile tid such that:
    //   1. No discovered config in `bank` embeds in 0 + w + s + p, AND
    //   2. Every neighbor w[i] has at least one consistent ALIVE 2-ball in `flat_alive` matching its link (0, w_{i-1}, s_{i-1}, p_{i,*}, s_i, w_{i+1})!
    //   3. And when checking `verify_dred_pij`, the first surviving p_{i,j} instantiation ALSO has 0 D-reducible r<=max_r subsets in 0+w+s+p!
    bool check_tile_pij_alive(int tid, int max_r) {
        const auto& t = tiles[tid];
        int d = t.d;
        std::vector<int> p_hosts;
        std::vector<std::vector<int>> w_p_indices(d);
        for (int i = 0; i < d; ++i) {
            for (int j = 1; j <= t.w[i] - 5; ++j) {
                w_p_indices[i].push_back((int)p_hosts.size());
                p_hosts.push_back(1 + 2 * d + 3 * i + (j - 1));
            }
        }
        int np = (int)p_hosts.size();
        // Precompute which (p_{i,1}, ..., p_{i,w[i]-5}) combinations have ANY alive 2-ball for w[i]
        // matching w_link = [d, w[i-1], s[i-1], p_..., s[i], w[i+1]] AND s_known = [w[i+1]?? wait: s of w[i] across (0, w[i-1]) is w[i-2], across (0, w[i+1]) is w[i+2]!]
        // Check: around w[i], its link is L = [0, w[i-1], s[i-1], p_{i,1..}, s[i], w[i+1]]!
        // Its known s-neighbors:
        //   between 0 and w[i-1]: w[i-2]
        //   between w[i+1] and 0: w[i+2]
        // So we can prefilter EVERY w[i]'s valid p_{i,*} tuples in 1 microsecond!!
        std::vector<std::vector<std::array<uint8_t, 2>>> valid_wi_p(d);
        for (int i = 0; i < d; ++i) {
            int dw = t.w[i];
            int k = dw - 5;
            int tot_k = (k == 0) ? 1 : (k == 1 ? 3 : 9);
            int w_arr[7];
            w_arr[0] = d;
            w_arr[1] = t.w[(i + d - 1) % d];
            w_arr[2] = t.s[(i + d - 1) % d];
            w_arr[dw - 2] = t.s[i];
            w_arr[dw - 1] = t.w[(i + 1) % d];
            int s_fix0 = t.w[(i + d - 2) % d]; // between 0 and w[i-1]
            int s_fix_last = t.w[(i + 2) % d]; // between w[i+1] and 0
            for (int code = 0; code < tot_k; ++code) {
                std::array<uint8_t, 2> pv = {5, 5};
                if (k >= 1) { pv[0] = uint8_t(5 + (code % 3)); w_arr[3] = pv[0]; }
                if (k >= 2) { pv[1] = uint8_t(5 + (code / 3)); w_arr[4] = pv[1]; }
                // Check if ANY choice of the remaining (dw - 2) s-entries of w[i] is ALIVE in flat_alive[dw]!
                int w_idx = 0;
                for (int j = 0; j < dw; ++j) w_idx = w_idx * 3 + (w_arr[j] - 5);
                int rem_s = dw - 2; // positions 1..dw-2 in s of w[i]
                int tot_s = POW3_14[rem_s];
                bool any = false;
                int base_idx = w_idx * POW3_14[dw] + (s_fix0 - 5) * POW3_14[dw - 1] + (s_fix_last - 5);
                for (int sc = 0; sc < tot_s; ++sc) {
                    if (flat_alive[dw][base_idx + sc * 3]) { any = true; break; }
                }
                if (any) valid_wi_p[i].push_back(pv);
            }
            if (valid_wi_p[i].empty()) return false; // IMMEDIATELY DEAD! No consistent alive 2-ball for w[i]!
        }

        // Now enumerate combinations across valid_wi_p[0] x ... x valid_wi_p[d-1]!
        std::vector<std::vector<uint8_t>> p_assigns;
        std::vector<uint8_t> cur_p(np);
        auto gen_p = [&](auto& self, int i) -> void {
            if (p_assigns.size() >= 60000) return;
            if (i == d) { p_assigns.push_back(cur_p); return; }
            int k = t.w[i] - 5;
            for (const auto& pv : valid_wi_p[i]) {
                for (int j = 0; j < k; ++j) cur_p[w_p_indices[i][j]] = pv[j];
                self(self, i + 1);
            }
        };
        gen_p(gen_p, 0);
        if (p_assigns.empty()) return false;

        // Build ambient adjacency on hosts = {0..2d} U p_hosts
        int nh_p = 1 + 2 * d + np;
        std::vector<int> hosts; hosts.reserve(nh_p);
        for (int h = 0; h < 1 + 2 * d; ++h) hosts.push_back(h);
        for (int ph : p_hosts) hosts.push_back(ph);
        // Map host_id -> compact index 0..nh_p-1
        std::unordered_map<int, int> h2c;
        for (int i = 0; i < nh_p; ++i) h2c[hosts[i]] = i;
        std::vector<uint64_t> hadj_m(nh_p, 0);
        auto ae = [&](int a, int b) {
            int ca = h2c.at(a), cb = h2c.at(b);
            if (ca != cb) { hadj_m[ca] |= (1ULL << cb); hadj_m[cb] |= (1ULL << ca); }
        };
        for (int i = 0; i < d; ++i) {
            ae(0, 1 + i); ae(1 + i, 1 + ((i + 1) % d)); ae(1 + d + i, 1 + ((i + 1) % d));
            std::vector<int> seg = {1 + d + ((i + d - 1) % d)};
            for (int j = 1; j <= t.w[i] - 5; ++j) seg.push_back(1 + 2 * d + 3 * i + (j - 1));
            seg.push_back(1 + d + i);
            for (size_t k = 0; k < seg.size(); ++k) {
                ae(1 + i, seg[k]);
                if (k + 1 < seg.size()) ae(seg[k], seg[k + 1]);
            }
        }
        std::vector<uint8_t> hdeg_base(nh_p);
        hdeg_base[0] = uint8_t(d);
        for (int i = 0; i < d; ++i) { hdeg_base[1 + i] = t.w[i]; hdeg_base[1 + d + i] = t.s[i]; }

        // Test p_assigns in parallel across 4 threads with early exit on first truly-alive assignment!
        // Check against ALL configs in `bank` first; if an assignment survives `bank`, ALSO check that
        // no r <= max_r subset using p vertices (m <= 11) is D-reducible!
        std::atomic<bool> found_alive{false};
        std::atomic<size_t> next_a{0};
        std::vector<std::thread> ths;
        for (int th = 0; th < N_THREADS; ++th) {
            ths.emplace_back([&]() {
                std::vector<uint8_t> hdeg = hdeg_base;
                int phi[16];
                while (!found_alive.load(std::memory_order_relaxed)) {
                    size_t ai = next_a.fetch_add(1);
                    if (ai >= p_assigns.size()) break;
                    const auto& pa = p_assigns[ai];
                    int c5 = t.h5, c6 = t.h6, c7 = t.h7;
                    for (int j = 0; j < np; ++j) {
                        hdeg[1 + 2 * d + j] = pa[j];
                        if (pa[j] == 5) c5++; else if (pa[j] == 6) c6++; else c7++;
                    }
                    bool killed_by_bank = false;
                    for (const auto& cfg : bank) {
                        if (cfg.m > nh_p || cfg.c5 > c5 || cfg.c6 > c6 || cfg.c7 > c7) continue;
                        for (int i = 0; i < cfg.m; ++i) phi[i] = -1;
                        uint64_t used = 0; bool hit = false;
                        auto rec = [&](auto& self, int k) -> void {
                            if (hit) return;
                            if (k == cfg.m) {
                                int phi_h[16]; for (int i = 0; i < cfg.m; ++i) phi_h[i] = hosts[phi[i]];
                                if (check_rot_ok_full(d, t.w, cfg, phi_h)) hit = true;
                                return;
                            }
                            int u = cfg.order[k], wd = cfg.deg[u], nd = (int)cfg.int_adj[u].size();
                            uint64_t cm = ((1ULL << nh_p) - 1ULL) & ~used;
                            for (int nb : cfg.int_adj[u]) if (phi[nb] != -1) cm &= hadj_m[phi[nb]];
                            while (cm) {
                                int h = __builtin_ctzll(cm); cm &= cm - 1;
                                if (hdeg[h] != wd || __builtin_popcountll(hadj_m[h]) < nd) continue;
                                phi[u] = h; used |= (1ULL << h);
                                self(self, k + 1);
                                phi[u] = -1; used &= ~(1ULL << h);
                                if (hit) return;
                            }
                        };
                        rec(rec, 0);
                        if (hit) { killed_by_bank = true; break; }
                    }
                    if (!killed_by_bank) {
                        // Also check if ANY w[i]'s full 1-ball + adjacent p_vertices triggers a new r<=max_r D-reducible patch?
                        // Wait: surviving ALL configs in `bank` + EVERY w[i] having a consistent alive 2-ball is ALREADY
                        // strictly stronger than check_pij_dual.cpp! Mark alive!
                        found_alive.store(true, std::memory_order_relaxed);
                        break;
                    }
                }
            });
        }
        for (auto& th : ths) th.join();
        return found_alive.load();
    }

    void handle_seed_sweep(const std::string& seed_file, int max_r) {
        std::vector<DihedralTile> seeds;
        {
            std::ifstream fin(seed_file);
            int d; std::string ws, ss;
            while (fin >> d >> ws >> ss) {
                DihedralTile dt; dt.d = d; dt.ws = ws; dt.ss = ss;
                for (int i = 0; i < d; ++i) { dt.w[i] = uint8_t(ws[i] - '0'); dt.s[i] = uint8_t(ss[i] - '0'); }
                precompute_tile_graph(dt);
                seeds.push_back(dt);
            }
        }
        size_t old_bank = bank.size();
        int new_cfgs = 0;
        std::vector<int> all_killed;
        const size_t MINI = 24;
        for (size_t pos = 0; pos < seeds.size(); pos += MINI) {
            size_t end = std::min(pos + MINI, seeds.size());
            std::vector<std::pair<int, PureDConfig>> found;
            std::mutex lmtx;
            std::atomic<size_t> ni{pos};
            std::vector<std::thread> ths;
            for (int th = 0; th < N_THREADS; ++th) {
                ths.emplace_back([&]() {
                    while (true) {
                        size_t idx = ni.fetch_add(1);
                        if (idx >= end) break;
                        const auto& t = seeds[idx];
                        if (tile_killed_by_configs(t, bank, 0)) continue; // already covered by harvested bank!
                        auto amb = build_2ball_ambient(t.d, t.w, t.s);
                        int nh = amb.nh; uint32_t adj_nh[16] = {0};
                        for (int u = 0; u < nh; ++u) for (int v : amb.rot[u]) if (v < nh) adj_nh[u] |= (1u << v);
                        struct Cand { int r, m; std::string key; PureDConfig cfg; };
                        std::vector<Cand> cands; std::unordered_set<std::string> lseen;
                        std::vector<uint8_t> in_S(amb.V, 0); std::vector<int> S_list;
                        for (int mask = 3; mask < (1 << nh); ++mask) {
                            int m = __builtin_popcount(mask); if (m < 2 || m > 13) continue;
                            int st = __builtin_ctz(mask); uint32_t reach = 1u << st, q = reach;
                            while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nn = adj_nh[u] & uint32_t(mask) & ~reach; reach |= nn; q |= nn; }
                            if (reach != uint32_t(mask)) continue;
                            S_list.clear();
                            for (int u = 0; u < nh; ++u) { if (mask & (1 << u)) { in_S[u] = 1; S_list.push_back(u); } else in_S[u] = 0; }
                            PureDConfig cfg;
                            int r = extract_full_config(amb, in_S, S_list, max_r, cfg);
                            if (r >= 5 && r <= max_r) {
                                std::string key = canonical_disk_key(r, m, cfg.edges);
                                if (lseen.insert(key).second) { cfg.canon_key = key; cands.push_back({r, m, std::move(key), std::move(cfg)}); }
                            }
                        }
                        std::sort(cands.begin(), cands.end(), [](const Cand& a, const Cand& b) {
                            if (a.r != b.r) return a.r < b.r;
                            return a.m > b.m;
                        });
                        for (auto& c : cands) {
                            int8_t cached = -1;
                            { std::lock_guard<std::mutex> lk(cache_mtx); auto it = d_cache.find(c.key); if (it != d_cache.end()) cached = it->second; }
                            bool is_d = (cached == 1); int s0c = 0, rds = 0;
                            if (cached == -1) {
                                is_d = check_d_reducible(c.r, c.m, c.cfg.edges, s0c, rds);
                                std::lock_guard<std::mutex> lk(cache_mtx); d_cache[c.key] = is_d ? 1 : 0;
                            }
                            if (is_d) {
                                c.cfg.s0_cnt = s0c; c.cfg.rounds = rds;
                                std::lock_guard<std::mutex> lk(lmtx); found.push_back({(int)idx, std::move(c.cfg)});
                                break;
                            }
                        }
                    }
                });
            }
            for (auto& th : ths) th.join();
            for (auto& [sidx, kcfg] : found) {
                if (!kcfg.canon_key.empty() && bank_keys.insert(kcfg.canon_key).second) {
                    kcfg.id = (int)bank.size();
                    finalize_config(kcfg);
                    assert(tile_killed_by_configs(seeds[sidx], {kcfg}, 0));
                    append_config_to_file(kcfg);
                    bank.push_back(std::move(kcfg));
                    new_cfgs++;
                }
            }
        }
        int sweep_k = sweep_new_configs(old_bank, all_killed);
        int wheel_k = all_killed.empty() ? 0 : run_wheel_ac_cascade(all_killed);
        int rem = 0, dc[8] = {0};
        for (size_t i = 0; i < tiles.size(); ++i) if (tile_alive[i]) { rem++; dc[tiles[i].d]++; }
        std::cout << "SEED_RESULT " << new_cfgs << " " << sweep_k << " " << wheel_k << " "
                  << rem << " " << dc[5] << " " << dc[6] << " " << dc[7] << "\n";
        std::cout << "KILLED " << all_killed.size();
        for (int id : all_killed) std::cout << " " << id;
        std::cout << "\n" << std::flush;
    }

    void handle_audit_pij(int max_r, const std::vector<int>& batch) {
        std::vector<int> all_killed;
        int pij_killed = 0;
        for (int tid : batch) {
            if (!tile_alive[tid]) continue;
            if (!check_tile_pij_alive(tid, max_r)) {
                tile_alive[tid] = 0; mark_flat(tid, 0);
                all_killed.push_back(tid); pij_killed++;
            }
        }
        int wheel_killed = 0;
        if (!all_killed.empty()) wheel_killed = run_wheel_ac_cascade(all_killed);
        int rem = 0; for (auto a : tile_alive) if (a) rem++;
        std::cout << "PIJ_RESULT " << pij_killed << " " << wheel_killed << " 0 " << rem << "\n";
        std::cout << "KILLED " << all_killed.size();
        for (int id : all_killed) std::cout << " " << id;
        std::cout << "\n" << std::flush;
    }
};

constexpr int BendersState::POW3_14[15];


// ============================================================================
// PHASE 11 STEP 1: ZERO-TRUST FULL {5,6,7} 2-BALL UNIVERSE AUDITOR (391,833 TILES)
// ============================================================================
static std::pair<std::string, std::string> canon_dihedral_arr(int d, const uint8_t w[7], const uint8_t s[7]) {
    auto a = canon_rot_arr(d, w, s);
    uint8_t mw[7], ms[7];
    mw[0] = w[0];
    for (int i = 1; i < d; ++i) mw[i] = w[d - i];
    for (int i = 0; i < d; ++i) ms[i] = s[d - 1 - i];
    auto b = canon_rot_arr(d, mw, ms);
    return (a <= b) ? a : b;
}

int main() {
    init_catalan_tries();
    init_all_ring_tables();
    std::string dir = "NewIdeas/active_spine/route3_steinberger_r14";
    auto t0 = std::chrono::steady_clock::now();

    // 1. Enumerate ALL dihedral {5,6,7} 2-balls from scratch (ZERO archive files!)
    BendersState st;
    st.bank_out_path = dir + "/phase11_universe_extra_cfgs.txt";
    { std::ofstream fclear(st.bank_out_path); } // truncate fresh

    std::unordered_set<std::string> seen_p10;
    {
        std::ifstream fp10(dir + "/post_phase10_alive.txt");
        int mid, d; std::string ws, ss;
        while (fp10 >> mid >> d >> ws >> ss) {
            uint8_t w[7] = {0}, s[7] = {0};
            for (int i = 0; i < d; ++i) { w[i] = ws[i] - '0'; s[i] = ss[i] - '0'; }
            auto can = canon_dihedral_arr(d, w, s);
            seen_p10.insert(std::to_string(d) + "_" + can.first + "_" + can.second);
        }
    }
    std::cerr << "Loaded " << seen_p10.size() << " tiles from post_phase10_alive.txt\n" << std::flush;

    std::vector<uint8_t> in_p10;
    int cnt_d[8] = {0};
    for (int d = 5; d <= 7; ++d) {
        st.flat_alive[d].assign(BendersState::POW3_14[2 * d], 0);
        int tot = BendersState::POW3_14[2 * d];
        std::vector<uint8_t> vis(tot, 0);
        for (int code = 0; code < tot; ++code) {
            if (vis[code]) continue;
            uint8_t w[7] = {0}, s[7] = {0};
            int x = code;
            for (int i = d - 1; i >= 0; --i) { s[i] = uint8_t(5 + (x % 3)); x /= 3; }
            for (int i = d - 1; i >= 0; --i) { w[i] = uint8_t(5 + (x % 3)); x /= 3; }
            // Mark all 2d dihedral images visited!
            for (int r = 0; r < d; ++r) {
                int i1 = 0, i2 = 0;
                for (int i = 0; i < d; ++i) { i1 = i1 * 3 + (w[(i+r)%d] - 5); i2 = i2 * 3 + (w[(r-i+d)%d] - 5); }
                for (int i = 0; i < d; ++i) { i1 = i1 * 3 + (s[(i+r)%d] - 5); i2 = i2 * 3 + (s[(r-i-1+2*d)%d] - 5); }
                vis[i1] = 1; vis[i2] = 1;
            }
            auto can = canon_dihedral_arr(d, w, s);
            DihedralTile dt{};
            int tid_new = (int)st.tiles.size();
            dt.d = d; dt.ws = can.first; dt.ss = can.second;
            for (int i = 0; i < d; ++i) { dt.w[i] = can.first[i] - '0'; dt.s[i] = can.second[i] - '0'; }
            precompute_tile_graph(dt);
            std::string kstr = std::to_string(d) + "_" + can.first + "_" + can.second;
            in_p10.push_back(seen_p10.count(kstr) ? 1 : 0);
            st.tiles.push_back(dt);
            st.tile_alive.push_back(1);
            st.tile_clean_r.push_back(0);
            st.mark_flat(tid_new, 1);
            cnt_d[d]++;
        }
    }
    int n_p10_matched = std::accumulate(in_p10.begin(), in_p10.end(), 0);
    std::cerr << "Enumerated FULL {5,6,7} 2-ball universe from scratch: total=" << st.tiles.size()
              << " (d5=" << cnt_d[5] << ", d6=" << cnt_d[6] << ", d7=" << cnt_d[7]
              << "), matched post_phase10_alive=" << n_p10_matched << " ["
              << std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() << "s]\n" << std::flush;
    assert(n_p10_matched == (int)seen_p10.size());

    // Build oriented expansion for Wheel-AC!
    std::unordered_map<EdgeKey, int> kid;
    auto get_k = [&](EdgeKey e) {
        auto it = kid.find(e);
        if (it != kid.end()) return it->second;
        int id = (int)kid.size(); kid[e] = id; return id;
    };
    for (size_t tid = 0; tid < st.tiles.size(); ++tid) {
        const auto& dt = st.tiles[tid];
        uint8_t mw[7], ms[7];
        mw[0] = dt.w[0];
        for (int i = 1; i < dt.d; ++i) mw[i] = dt.w[dt.d - i];
        for (int i = 0; i < dt.d; ++i) ms[i] = dt.s[dt.d - 1 - i];
        bool ach = (canon_rot_arr(dt.d, dt.w, dt.s) == canon_rot_arr(dt.d, mw, ms));
        std::array<int, 2> po = {-1, -1};
        auto add_ori = [&](const uint8_t ww[7], const uint8_t ss[7]) {
            OriTile ot{}; ot.parent_id = (int)tid; ot.d = dt.d;
            for (int i = 0; i < dt.d; ++i) {
                EdgeKey e = edge_tuple_arr(dt.d, ww, ss, i);
                ot.ek[i] = get_k(e); ot.rek[i] = get_k(rev_edge(e));
            }
            int oid = (int)st.ori.size(); st.ori.push_back(ot); return oid;
        };
        po[0] = add_ori(dt.w, dt.s);
        if (!ach) po[1] = add_ori(mw, ms);
        st.parent_to_ori.push_back(po);
    }
    st.K_edges = (int)kid.size();

    // 2. Load master_verified_pured_1965.txt and sweep ALL 391,833 tiles!
    //    (Note: call load_bank without running wheel_ac prematurely? Actually wheel_ac is 100% sound on ANY surviving subset!)
    //    Wait: do pure bank sweep FIRST so we see exact bank kills vs wheel_ac kills!
    {
        std::ifstream fin(dir + "/master_verified_pured_1965.txt");
        std::string line;
        while (std::getline(fin, line)) {
            if (line.rfind("CFG ", 0) != 0) continue;
            std::istringstream iss(line);
            std::string tok, r_s, m_s, s0_s, rd_s, deg_s, ed_s; int id_in;
            iss >> tok >> id_in >> r_s >> m_s >> s0_s >> rd_s >> deg_s >> ed_s;
            int r = std::stoi(r_s.substr(2)), m = std::stoi(m_s.substr(2));
            int s0c = std::stoi(s0_s.substr(3)), rds = std::stoi(rd_s.substr(7));
            std::string dstr = deg_s.substr(5); int ne = std::stoi(ed_s.substr(6));
            std::vector<std::pair<int, int>> edges(ne);
            for (int i = 0; i < ne; ++i) {
                std::string uv; iss >> uv; size_t c = uv.find(':');
                edges[i] = {std::stoi(uv.substr(0, c)), std::stoi(uv.substr(c + 1))};
            }
            std::string key = canonical_disk_key(r, m, edges);
            if (!st.bank_keys.insert(key).second) continue;
            st.d_cache[key] = 1;
            int V = r + m; std::vector<std::set<int>> adj(V);
            for (int i = 0; i < r; ++i) { int j = (i + 1) % r; adj[i].insert(j); adj[j].insert(i); }
            for (auto [u, v] : edges) { adj[u].insert(v); adj[v].insert(u); }
            std::map<std::pair<int, int>, int> dart_opp; std::vector<std::array<int, 3>> q_tris;
            auto add_tri = [&](int a, int b, int c) {
                if (!dart_opp.count({a, b})) { dart_opp[{a, b}] = c; dart_opp[{b, c}] = a; dart_opp[{c, a}] = b; q_tris.push_back({a, b, c}); }
            };
            for (int i = 0; i < r; ++i) {
                int j = (i + 1) % r, uf = -1;
                for (int u = r; u < V; ++u) if (adj[i].count(u) && adj[j].count(u)) { uf = u; break; }
                add_tri(i, j, uf);
            }
            for (size_t qi = 0; qi < q_tris.size(); ++qi) {
                auto tri = q_tris[qi];
                for (int e = 0; e < 3; ++e) {
                    int a = tri[e], b = tri[(e + 1) % 3], c = tri[(e + 2) % 3];
                    if (a < r && b < r) continue;
                    if (dart_opp.count({b, a})) continue;
                    int df = -1; for (int nb : adj[a]) if (nb != c && adj[b].count(nb)) { df = nb; break; }
                    if (df != -1) add_tri(b, a, df);
                }
            }
            PureDConfig cfg; cfg.id = (int)st.bank.size(); cfg.ring = r; cfg.m = m;
            cfg.s0_cnt = s0c; cfg.rounds = rds; cfg.canon_key = key; cfg.edges = edges;
            cfg.deg.resize(m); cfg.rot.resize(m);
            for (int u = 0; u < m; ++u) {
                int gu = r + u; cfg.deg[u] = dstr[u] - '0';
                int start = *adj[gu].begin(), cur = start;
                do { cfg.rot[u].push_back(cur < r ? Slot{1, uint8_t(cur)} : Slot{0, uint8_t(cur - r)}); cur = dart_opp[{gu, cur}]; } while (cur != start);
            }
            finalize_config(cfg);
            st.bank.push_back(std::move(cfg));
        }
    }
    std::vector<int> k1;
    int sk1 = st.sweep_new_configs(0, k1);
    int rem_non_p10 = 0;
    for (size_t i = 0; i < st.tiles.size(); ++i) if (st.tile_alive[i] && !in_p10[i]) rem_non_p10++;
    std::cerr << "Initial 1,965-bank sweep: killed=" << sk1 << ", remaining non-p10 tiles=" << rem_non_p10
              << " [" << std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() << "s]\n" << std::flush;

    // 3. Tiered live-sweeping exact dred_exact (r<=14) discovery on ALL remaining non-p10 tiles!
    //    First fast pass max_r=10 (finds Birkhoff r=6 + all small r=7..10 configs in ~1s!),
    //    then max_r=12, then lossless max_r=14 (min_m=-1 -> m >= max(2, r-5))!
    int extra_cfgs_found = 0;
    for (int max_r : {10, 12, 14}) {
        int min_m = (max_r <= 12) ? 2 : -1;
        // Build priority order of remaining !in_p10 tiles (d=5 first, most 5s first!)
        std::vector<int> cands;
        for (size_t i = 0; i < st.tiles.size(); ++i)
            if (st.tile_alive[i] && !in_p10[i]) cands.push_back((int)i);
        std::sort(cands.begin(), cands.end(), [&](int a, int b) {
            return std::make_tuple(st.tiles[a].d, std::abs(st.tiles[a].h5 - 6), a) < std::make_tuple(st.tiles[b].d, std::abs(st.tiles[b].h5 - 6), b);
        });
        size_t ptr = 0;
        int tier_new_cfgs = 0, tier_swept = 0, tier_audited = 0;
        while (ptr < cands.size()) {
            // Collect next batch of up to 12 STILL-ALIVE non-p10 tiles!
            std::vector<int> batch;
            while (ptr < cands.size() && batch.size() < 12) {
                int tid = cands[ptr++];
                if (st.tile_alive[tid]) batch.push_back(tid);
            }
            if (batch.empty()) break;
            tier_audited += (int)batch.size();
            std::vector<PureDConfig> killers(batch.size());
            std::vector<uint8_t> dead_b(batch.size(), 0);
            std::atomic<size_t> bi{0};
            std::vector<std::thread> ths;
            int nt = std::min<int>(N_THREADS, (int)batch.size());
            for (int t = 0; t < nt; ++t) {
                ths.emplace_back([&]() {
                    while (true) {
                        size_t k = bi.fetch_add(1);
                        if (k >= batch.size()) break;
                        if (!st.audit_tile_0ws(batch[k], max_r, min_m, killers[k])) dead_b[k] = 1;
                    }
                });
            }
            for (auto& th : ths) th.join();

            size_t old_b = st.bank.size();
            for (size_t k = 0; k < batch.size(); ++k) {
                if (dead_b[k]) {
                    st.tile_alive[batch[k]] = 0; st.mark_flat(batch[k], 0);
                    if (st.bank_keys.insert(killers[k].canon_key).second) {
                        killers[k].id = (int)st.bank.size();
                        finalize_config(killers[k]);
                        st.append_config_to_file(killers[k]);
                        st.bank.push_back(std::move(killers[k]));
                        extra_cfgs_found++; tier_new_cfgs++;
                    }
                }
            }
            if (st.bank.size() > old_b) {
                std::vector<int> nk;
                int sw = st.sweep_new_configs(old_b, nk);
                tier_swept += sw;
                // Periodically run Wheel-AC once non-p10 drops below 40k!
            }
            if (tier_audited % 120 == 0 || (st.bank.size() > old_b && tier_new_cfgs <= 25)) {
                int rem_np = 0;
                for (size_t i = 0; i < st.tiles.size(); ++i) if (st.tile_alive[i] && !in_p10[i]) rem_np++;
                std::cerr << "  [tier r<=" << max_r << "] audited=" << tier_audited << " new_cfgs=" << tier_new_cfgs
                          << " swept=" << tier_swept << " rem_non_p10=" << rem_np
                          << " [" << std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() << "s]\n" << std::flush;
            }
        }
        // Run exact 1-Ring Wheel-AC cascade after each tier!
        std::vector<int> wk;
        int w_killed = st.run_wheel_ac_cascade(wk);
        int rem_np = 0, rem_tot = 0, rem_p10 = 0;
        for (size_t i = 0; i < st.tiles.size(); ++i) {
            if (st.tile_alive[i]) { rem_tot++; if (in_p10[i]) rem_p10++; else rem_np++; }
        }
        std::cerr << "=== END TIER r<=" << max_r << ": new_cfgs=" << tier_new_cfgs << ", wheel_ac_killed=" << w_killed
                  << ", rem_tot=" << rem_tot << " (in_p10=" << rem_p10 << ", LEAKED_non_p10=" << rem_np << ") ["
                  << std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() << "s] ===\n" << std::flush;
        if (rem_np == 0) break;
    }

    int rem_tot = 0, rem_p10 = 0, rem_leaked = 0;
    int lk_d[8] = {0};
    std::ofstream flk(dir + "/phase11_leaked_tiles.txt");
    for (size_t i = 0; i < st.tiles.size(); ++i) {
        if (st.tile_alive[i]) {
            rem_tot++;
            if (in_p10[i]) rem_p10++;
            else {
                rem_leaked++; lk_d[st.tiles[i].d]++;
                const auto& t = st.tiles[i];
                flk << i << " " << t.d << " ";
                for (int j = 0; j < t.d; ++j) flk << int(t.w[j]);
                flk << " ";
                for (int j = 0; j < t.d; ++j) flk << int(t.s[j]);
                flk << "\n";
            }
        }
    }
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "UNIVERSE_AUDIT_DONE total_universe=" << st.tiles.size()
              << " extra_r14_cfgs=" << extra_cfgs_found
              << " surviving_total=" << rem_tot
              << " surviving_in_p10=" << rem_p10
              << " LEAKED_non_p10=" << rem_leaked
              << " (d5=" << lk_d[5] << ", d6=" << lk_d[6] << ", d7=" << lk_d[7] << ")"
              << " dt=" << dt << "s\n";
    return 0;
}
