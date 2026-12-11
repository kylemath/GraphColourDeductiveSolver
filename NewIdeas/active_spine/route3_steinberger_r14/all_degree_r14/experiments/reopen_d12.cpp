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
        if (qp == qc) continue;
        int extra = (1 + d <= z && z < 1 + 2 * d) ? (s[z - (1 + d)] - 6) : 0;
        std::vector<int> seg = {qp}; for (int k = 0; k < extra; ++k) seg.push_back(next_v++); seg.push_back(qc);
        for (size_t k = 0; k + 1 < seg.size(); ++k) { tris.push_back({z, seg[k], seg[k + 1]}); out_cycle.push_back(seg[k]); }
    }
    int apex = next_v++, L = (int)out_cycle.size();
    for (int k = 0; k < L; ++k) tris.push_back({out_cycle[(k + 1) % L], out_cycle[k], apex});
    int V = next_v; std::vector<std::map<int, int>> nxt(V);
    for (auto [x, y, z] : tris) { nxt[x][y] = z; nxt[y][z] = x; nxt[z][x] = y; }
    TwoBallAmbient amb; amb.nh = nh; amb.V = V; amb.rot.resize(V); amb.pos.assign(V, std::vector<int>(V, -1));
    for (int u = 0; u < V; ++u) {
        int st = nxt[u].begin()->first, cur = st;
        do { amb.pos[u][cur] = (int)amb.rot[u].size(); amb.rot[u].push_back(cur); cur = nxt[u][cur]; } while (cur != st);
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


struct Diamond12 {
    int id;
    uint8_t u, v, p, x, t0, t1, q, r, fpu, fpv, fxu, fxv;
};

static TwoBallAmbient build_diamond12_ambient(const Diamond12& D, int& out_nc, std::vector<int>& out_cdeg) {
    int next_v = 8;
    int fpu = next_v++;
    int fpv = (D.p == 5) ? fpu : next_v++;
    int fxu = next_v++;
    int fxv = (D.x == 5) ? fxu : next_v++;
    if (D.p == 5) assert(D.fpu == D.fpv);
    if (D.x == 5) assert(D.fxu == D.fxv);
    int nc = next_v;
    out_nc = nc;
    out_cdeg.assign(nc, 0);
    out_cdeg[0] = D.u; out_cdeg[1] = D.v; out_cdeg[2] = D.p; out_cdeg[3] = D.x;
    out_cdeg[4] = D.t0; out_cdeg[5] = D.t1; out_cdeg[6] = D.q; out_cdeg[7] = D.r;
    out_cdeg[fpu] = D.fpu; out_cdeg[fpv] = D.fpv; out_cdeg[fxu] = D.fxu; out_cdeg[fxv] = D.fxv;

    std::vector<std::array<int, 3>> tris;
    // Core + 4 side + 4 wing-flank CCW triangles
    tris.push_back({0, 2, 1});
    tris.push_back({0, 1, 3});
    tris.push_back({0, 4, 2});
    tris.push_back({1, 2, 5});
    tris.push_back({1, 6, 3});
    tris.push_back({0, 3, 7});
    tris.push_back({2, 4, fpu});
    tris.push_back({2, fpv, 5});
    tris.push_back({3, 6, fxv});
    tris.push_back({3, fxu, 7});

    std::vector<int> Z;
    // 1. t0 -> fpu
    Z.push_back(4);
    Z.push_back(fpu);
    // 2. across p (fpu -> fpv)
    if (D.p == 6) {
        tris.push_back({2, fpu, fpv});
        Z.push_back(fpv);
    } else if (D.p == 7) {
        int gp = next_v++;
        tris.push_back({2, fpu, gp});
        tris.push_back({2, gp, fpv});
        Z.push_back(gp); Z.push_back(fpv);
    }
    // 3. t1
    Z.push_back(5);
    // 4. across v (t1 -> q)
    if (D.v == 5) {
        tris.push_back({1, 5, 6});
    } else if (D.v == 6) {
        int gv = next_v++;
        tris.push_back({1, 5, gv}); tris.push_back({1, gv, 6});
        Z.push_back(gv);
    } else if (D.v == 7) {
        int gv1 = next_v++, gv2 = next_v++;
        tris.push_back({1, 5, gv1}); tris.push_back({1, gv1, gv2}); tris.push_back({1, gv2, 6});
        Z.push_back(gv1); Z.push_back(gv2);
    }
    // 5. q -> fxv
    Z.push_back(6);
    Z.push_back(fxv);
    // 6. across x (fxv -> fxu)
    if (D.x == 6) {
        tris.push_back({3, fxv, fxu});
        Z.push_back(fxu);
    } else if (D.x == 7) {
        int gx = next_v++;
        tris.push_back({3, fxv, gx}); tris.push_back({3, gx, fxu});
        Z.push_back(gx); Z.push_back(fxu);
    }
    // 7. r
    Z.push_back(7);
    // 8. across u (r -> t0)
    if (D.u == 5) {
        tris.push_back({0, 7, 4});
    } else if (D.u == 6) {
        int gu = next_v++;
        tris.push_back({0, 7, gu}); tris.push_back({0, gu, 4});
        Z.push_back(gu);
    } else if (D.u == 7) {
        int gu1 = next_v++, gu2 = next_v++;
        tris.push_back({0, 7, gu1}); tris.push_back({0, gu1, gu2}); tris.push_back({0, gu2, 4});
        Z.push_back(gu1); Z.push_back(gu2);
    }

    std::vector<int> d_cur(next_v, 0);
    std::set<std::pair<int, int>> cur_edges;
    auto reg_tri = [&](int a, int b, int c) {
        int e[3][2] = {{a, b}, {b, c}, {c, a}};
        for (int k = 0; k < 3; ++k) {
            int u1 = std::min(e[k][0], e[k][1]), u2 = std::max(e[k][0], e[k][1]);
            if (cur_edges.insert({u1, u2}).second) { d_cur[u1]++; d_cur[u2]++; }
        }
    };
    for (auto [a, b, c] : tris) reg_tri(a, b, c);

    while (true) {
        int M0 = (int)Z.size(), cut_pos = -1;
        for (int i = 0; i < M0; ++i) {
            int z = Z[i];
            if (z < nc && out_cdeg[z] == d_cur[z]) { cut_pos = i; break; }
        }
        if (cut_pos == -1) break;
        if (M0 < 4) { TwoBallAmbient bad; bad.nh = -1; return bad; }
        int z = Z[cut_pos], zp = Z[(cut_pos + M0 - 1) % M0], zn = Z[(cut_pos + 1) % M0];
        if (cur_edges.count({std::min(zp, zn), std::max(zp, zn)})) { TwoBallAmbient bad; bad.nh = -1; return bad; }
        tris.push_back({zn, z, zp});
        reg_tri(zn, z, zp);
        Z.erase(Z.begin() + cut_pos);
    }

    int M = (int)Z.size();
    for (int z : Z) if (z < nc && d_cur[z] > out_cdeg[z]) { TwoBallAmbient bad; bad.nh = -1; return bad; }

    std::vector<int> uf(M); std::iota(uf.begin(), uf.end(), 0);
    auto uff = [&](auto& self, int a) -> int { return uf[a] == a ? a : uf[a] = self(self, uf[a]); };
    auto ufu = [&](int a, int b) { a = uff(uff, a); b = uff(uff, b); if (a != b) uf[b] = a; };
    for (int i = 0; i < M; ++i) {
        int z = Z[i];
        if (z < nc && out_cdeg[z] - d_cur[z] == 1) ufu((i + M - 1) % M, i);
    }
    bool all_same = true;
    int r0 = uff(uff, 0);
    for (int i = 1; i < M; ++i) if (uff(uff, i) != r0) { all_same = false; break; }
    if (all_same) {
        int q0 = next_v++;
        for (int i = 0; i < M; ++i) tris.push_back({Z[(i + 1) % M], Z[i], q0});
    } else {
        std::map<int, int> q_vid;
        auto get_q = [&](int t) { int r = uff(uff, t); if (!q_vid.count(r)) q_vid[r] = next_v++; return q_vid[r]; };
        for (int i = 0; i < M; ++i) tris.push_back({Z[(i + 1) % M], Z[i], get_q(i)});
        std::vector<int> out_cycle;
        for (int i = 0; i < M; ++i) {
            int z = Z[i], qp = get_q((i + M - 1) % M), qc = get_q(i);
            if (qp == qc) continue;
            int extra = (z < nc) ? (out_cdeg[z] - d_cur[z] - 2) : 0;
            if (extra < 0) { TwoBallAmbient bad; bad.nh = -1; return bad; }
            std::vector<int> seg = {qp};
            for (int k = 0; k < extra; ++k) seg.push_back(next_v++);
            seg.push_back(qc);
            for (size_t k = 0; k + 1 < seg.size(); ++k) {
                tris.push_back({z, seg[k], seg[k + 1]});
                out_cycle.push_back(seg[k]);
            }
        }
        int apex = next_v++, L = (int)out_cycle.size();
        for (int k = 0; k < L; ++k) tris.push_back({out_cycle[(k + 1) % L], out_cycle[k], apex});
    }

    int V = next_v;
    std::vector<std::map<int, int>> nxt(V);
    for (auto [a, b, c] : tris) {
        if (a == b || b == c || c == a || nxt[a].count(b) || nxt[b].count(c) || nxt[c].count(a)) { TwoBallAmbient bad; bad.nh = -1; return bad; }
        nxt[a][b] = c; nxt[b][c] = a; nxt[c][a] = b;
    }
    TwoBallAmbient amb; amb.nh = nc; amb.V = V; amb.rot.resize(V); amb.pos.assign(V, std::vector<int>(V, -1));
    int E2 = 0;
    for (int u = 0; u < V; ++u) {
        if (nxt[u].empty()) { amb.nh = -1; return amb; }
        int st = nxt[u].begin()->first, cur = st;
        do { amb.pos[u][cur] = (int)amb.rot[u].size(); amb.rot[u].push_back(cur); cur = nxt[u][cur]; E2++; } while (cur != st);
        if ((int)amb.rot[u].size() != (int)nxt[u].size()) { amb.nh = -1; return amb; }
    }
    if (E2 % 2 != 0 || V - E2 / 2 + (int)tris.size() != 2) { amb.nh = -1; return amb; }
    for (int i = 0; i < nc; ++i) assert((int)amb.rot[i].size() == out_cdeg[i]);
    return amb;
}


// Exact rotation-preserving embedder of PureDConfig into amb (vertices 0..nc-1)!
static bool check_rot_amb(const TwoBallAmbient& amb, int nc, const PureDConfig& cfg, const int* phi) {
    uint32_t in_phi = 0;
    for (int i = 0; i < cfg.m; ++i) in_phi |= (1u << phi[i]);
    for (int dir : {1, -1}) {
        int ring_map[16];
        for (int i = 0; i < cfg.ring; ++i) ring_map[i] = -1;
        bool ok = true;
        for (int u = 0; u < cfg.m && ok; ++u) {
            int h = phi[u], du = cfg.deg[u];
            // Find first interior slot in cfg.rot[u] to anchor shift
            int k0 = -1;
            for (int k = 0; k < du; ++k) if (cfg.rot[u][k].kind == 0) { k0 = k; break; }
            assert(k0 != -1);
            int target_nb = phi[cfg.rot[u][k0].val];
            int p_h = amb.pos[h][target_nb];
            if (p_h < 0) { ok = false; break; }
            int sh = ((p_h - dir * k0) % du + du) % du;
            for (int k = 0; k < du; ++k) {
                int nb_h = amb.rot[h][((sh + dir * k) % du + du) % du];
                auto sl = cfg.rot[u][k];
                if (sl.kind == 0) {
                    if (nb_h != phi[sl.val]) { ok = false; break; }
                } else {
                    if (nb_h < nc && (in_phi & (1u << nb_h))) { ok = false; break; }
                    if (ring_map[sl.val] == -1) ring_map[sl.val] = nb_h;
                    else if (ring_map[sl.val] != nb_h) { ok = false; break; }
                }
            }
        }
        if (!ok) continue;
        // Verify ring vertices are pairwise distinct (simple ring, free completion!)
        for (int i = 0; i < cfg.ring && ok; ++i) {
            if (ring_map[i] == -1) { ok = false; break; }
            for (int j = i + 1; j < cfg.ring; ++j) if (ring_map[i] == ring_map[j]) { ok = false; break; }
        }
        if (ok) return true;
    }
    return false;
}

static bool crown_killed_by_cfgs(const TwoBallAmbient& amb, int nc, const std::vector<int>& cdeg,
                                 const uint32_t* adj_m, int c5, int c6, int c7,
                                 const std::vector<PureDConfig>& cfgs, size_t start_idx) {
    int phi[16];
    for (size_t ci = start_idx; ci < cfgs.size(); ++ci) {
        const auto& cfg = cfgs[ci];
        if (cfg.m > nc || cfg.c5 > c5 || cfg.c6 > c6 || cfg.c7 > c7) continue;
        for (int i = 0; i < cfg.m; ++i) phi[i] = -1;
        uint32_t used = 0; bool found = false;
        auto rec = [&](auto& self, int k) -> void {
            if (found) return;
            if (k == cfg.m) {
                if (check_rot_amb(amb, nc, cfg, phi)) found = true;
                return;
            }
            int u = cfg.order[k], wd = cfg.deg[u], nd = (int)cfg.int_adj[u].size();
            uint32_t cm = ((1u << nc) - 1u) & ~used;
            for (int nb : cfg.int_adj[u]) if (phi[nb] != -1) cm &= adj_m[phi[nb]];
            while (cm) {
                int h = __builtin_ctz(cm); cm &= cm - 1;
                if (cdeg[h] != wd || __builtin_popcount(adj_m[h]) < nd) continue;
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



struct DiamEntry {
    Diamond12 D;
    int nc = 0;
    std::vector<int> cdeg;
    TwoBallAmbient amb;
    uint32_t adj_m[16] = {0};
    int c5 = 0, c6 = 0, c7 = 0;
    uint8_t alive = 1;
    uint8_t clean_off = 0; // 4 = clean for m>=r-4, 5 = clean for m>=r-5
};

struct Diamond12Server {
    std::vector<DiamEntry> entries;
    std::mutex mtx;
    std::unordered_map<std::string, int8_t> d_cache;
    std::unordered_set<std::string> bank_keys;
    std::vector<PureDConfig> bank;

    void load_keys(const std::string& path) {
        std::ifstream fin(path);
        if (!fin) return;
        std::string line; int cnt = 0;
        while (std::getline(fin, line)) {
            if (line.rfind("CFG ", 0) != 0) continue;
            std::istringstream iss(line);
            std::string tok, r_s, m_s, s0_s, rd_s, deg_s, ed_s; int id_in;
            iss >> tok >> id_in >> r_s >> m_s >> s0_s >> rd_s >> deg_s >> ed_s;
            int r = std::stoi(r_s.substr(2)), m = std::stoi(m_s.substr(2)), ne = std::stoi(ed_s.substr(6));
            std::vector<std::pair<int, int>> edges;
            for (int i = 0; i < ne; ++i) {
                std::string uv; iss >> uv; size_t col = uv.find(':');
                edges.push_back({std::stoi(uv.substr(0, col)), std::stoi(uv.substr(col + 1))});
            }
            std::string key = canonical_disk_key(r, m, edges);
            d_cache[key] = 1; bank_keys.insert(key); cnt++;
        }
        std::cerr << "Pre-seeded " << cnt << " Pure-D keys from " << path << "\n";
    }

    void init(const std::string& diams_path) {
        std::ifstream fin(diams_path);
        int id, u, v, p, x, t0, t1, q, r, fpu, fpv, fxu, fxv;
        int topo_dead = 0;
        while (fin >> id >> u >> v >> p >> x >> t0 >> t1 >> q >> r >> fpu >> fpv >> fxu >> fxv) {
            DiamEntry e;
            e.D = {id, uint8_t(u), uint8_t(v), uint8_t(p), uint8_t(x), uint8_t(t0), uint8_t(t1),
                   uint8_t(q), uint8_t(r), uint8_t(fpu), uint8_t(fpv), uint8_t(fxu), uint8_t(fxv)};
            e.amb = build_diamond12_ambient(e.D, e.nc, e.cdeg);
            if (e.amb.nh < 0) {
                e.alive = 0; topo_dead++;
            } else {
                for (int i = 0; i < e.nc; ++i) {
                    if (e.cdeg[i] == 5) e.c5++; else if (e.cdeg[i] == 6) e.c6++; else e.c7++;
                    for (int nb : e.amb.rot[i]) if (nb < e.nc) e.adj_m[i] |= (1u << nb);
                }
            }
            assert((int)entries.size() == id);
            entries.push_back(std::move(e));
        }
        std::cout << "OK_INIT " << entries.size() << " " << topo_dead << "\n" << std::flush;
    }

    void load_dead(const std::string& path) {
        std::ifstream fin(path);
        int oid, cnt = 0;
        while (fin >> oid) {
            if (oid >= 0 && oid < (int)entries.size() && entries[oid].alive) {
                entries[oid].alive = 0; cnt++;
            }
        }
        std::cout << "OK_DEAD " << cnt << "\n" << std::flush;
    }

    void load_audited(const std::string& path) {
        std::ifstream fin(path);
        int oid, off, cnt = 0;
        while (fin >> oid >> off) {
            if (oid >= 0 && oid < (int)entries.size()) {
                entries[oid].clean_off = std::max<uint8_t>(entries[oid].clean_off, uint8_t(off));
                cnt++;
            }
        }
        std::cout << "OK_AUDITED " << cnt << "\n" << std::flush;
    }

    // Lock-free 6-thread global sweep of ALL alive diamond12 entries against bank_keys!
    void sweep_bank_keys(int max_r, int off) {
        auto t0 = std::chrono::steady_clock::now();
        std::atomic<size_t> ni{0};
        std::vector<int> local_k[N_THREADS];
        std::vector<std::thread> ths;
        for (int th = 0; th < N_THREADS; ++th) {
            ths.emplace_back([&, th]() {
                std::vector<uint8_t> in_S;
                std::vector<int> S_list;
                while (true) {
                    size_t idx = ni.fetch_add(1);
                    if (idx >= entries.size()) break;
                    auto& e = entries[idx];
                    if (!e.alive) continue;
                    int nc = e.nc;
                    in_S.assign(e.amb.V, 0);
                    bool killed = false;
                    for (int mask = 3; mask < (1 << nc) && !killed; ++mask) {
                        int m = __builtin_popcount(mask);
                        if (m < 4 || m > 12) continue;
                        int st = __builtin_ctz(mask);
                        uint32_t reach = 1u << st, q = reach;
                        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nn = e.adj_m[u] & uint32_t(mask) & ~reach; reach |= nn; q |= nn; }
                        if (reach != uint32_t(mask)) continue;
                        S_list.clear();
                        for (int u = 0; u < nc; ++u) { if (mask & (1 << u)) { in_S[u] = 1; S_list.push_back(u); } else in_S[u] = 0; }
                        PureDConfig cfg;
                        int r = extract_full_config(e.amb, in_S, S_list, max_r, cfg);
                        if (r >= 5 && r <= max_r && m >= std::max(2, r - off)) {
                            std::string key = canonical_disk_key(r, m, cfg.edges);
                            if (bank_keys.count(key)) { killed = true; break; }
                        }
                    }
                    if (killed) { e.alive = 0; local_k[th].push_back(e.D.id); }
                }
            });
        }
        for (auto& th : ths) th.join();
        std::vector<int> all_k;
        for (int th = 0; th < N_THREADS; ++th) all_k.insert(all_k.end(), local_k[th].begin(), local_k[th].end());
        int rem = 0; for (const auto& e : entries) if (e.alive) rem++;
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cerr << "SWEEP_BANK_KEYS done in " << dt << "s: killed=" << all_k.size() << " rem=" << rem << "\n";
        std::cout << "SWEEP_RES " << all_k.size() << " " << rem << "\n";
        std::cout << "KILLED " << all_k.size();
        for (int id : all_k) std::cout << " " << id;
        std::cout << "\n" << std::flush;
    }

    int sweep_new_cfgs(size_t start_cfg, std::vector<int>& killed_out) {
        if (start_cfg >= bank.size()) return 0;
        std::atomic<size_t> ni{0};
        std::vector<int> local_k[N_THREADS];
        std::vector<std::thread> ths;
        for (int th = 0; th < N_THREADS; ++th) {
            ths.emplace_back([&, th]() {
                while (true) {
                    size_t i = ni.fetch_add(1);
                    if (i >= entries.size()) break;
                    auto& e = entries[i];
                    if (!e.alive) continue;
                    if (crown_killed_by_cfgs(e.amb, e.nc, e.cdeg, e.adj_m, e.c5, e.c6, e.c7, bank, start_cfg)) {
                        e.alive = 0;
                        local_k[th].push_back(e.D.id);
                    }
                }
            });
        }
        for (auto& th : ths) th.join();
        int tot = 0;
        for (int th = 0; th < N_THREADS; ++th) {
            tot += (int)local_k[th].size();
            killed_out.insert(killed_out.end(), local_k[th].begin(), local_k[th].end());
        }
        return tot;
    }

    bool audit_entry(int idx, int max_r, int off, PureDConfig& killer) {
        const auto& e = entries[idx];
        if (!e.alive) return false;
        if (e.clean_off >= off) return true;
        int nc = e.nc;
        struct Cand { int r, m; std::string key; PureDConfig cfg; };
        std::vector<Cand> cands;
        std::unordered_set<std::string> lseen;
        std::vector<uint8_t> in_S(e.amb.V, 0);
        std::vector<int> S_list;

        for (int mask = 3; mask < (1 << nc); ++mask) {
            int m = __builtin_popcount(mask);
            if (m < 4 || m > 12) continue;
            int st = __builtin_ctz(mask);
            uint32_t reach = 1u << st, q = reach;
            while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nn = e.adj_m[u] & uint32_t(mask) & ~reach; reach |= nn; q |= nn; }
            if (reach != uint32_t(mask)) continue;
            S_list.clear();
            for (int u = 0; u < nc; ++u) { if (mask & (1 << u)) { in_S[u] = 1; S_list.push_back(u); } else in_S[u] = 0; }
            PureDConfig cfg;
            int r = extract_full_config(e.amb, in_S, S_list, max_r, cfg);
            if (r >= 5 && r <= max_r && m >= std::max(2, r - off)) {
                std::string key = canonical_disk_key(r, m, cfg.edges);
                if (lseen.insert(key).second) { cfg.canon_key = key; cands.push_back({r, m, std::move(key), std::move(cfg)}); }
            }
        }
        std::sort(cands.begin(), cands.end(), [](const Cand& x, const Cand& y) {
            if (x.r != y.r) return x.r < y.r;
            return x.m > y.m;
        });
        {
            std::lock_guard<std::mutex> lk(mtx);
            for (auto& cd : cands) {
                auto it = d_cache.find(cd.key);
                if (it != d_cache.end() && it->second == 1) { killer = std::move(cd.cfg); return false; }
            }
        }
        for (auto& cd : cands) {
            int8_t cached = -1;
            { std::lock_guard<std::mutex> lk(mtx); auto it = d_cache.find(cd.key); if (it != d_cache.end()) cached = it->second; }
            bool is_d = (cached == 1); int s0c = 0, rds = 0;
            if (cached == -1) {
                is_d = check_d_reducible(cd.r, cd.m, cd.cfg.edges, s0c, rds);
                std::lock_guard<std::mutex> lk(mtx);
                d_cache[cd.key] = is_d ? 1 : 0;
            }
            if (is_d) { cd.cfg.s0_cnt = s0c; cd.cfg.rounds = rds; killer = std::move(cd.cfg); return false; }
        }
        return true;
    }

    void handle_audit(int max_r, int off, const std::string& batch_cfg_out, const std::vector<int>& batch) {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<int> todo;
        for (int idx : batch) if (entries[idx].alive && entries[idx].clean_off < off) todo.push_back(idx);
        std::vector<int> all_killed;
        std::vector<PureDConfig> round_new;
        int bk = 0, sk = 0;
        const size_t MINI = 48;
        for (size_t pos = 0; pos < todo.size(); pos += MINI) {
            size_t end = std::min(pos + MINI, todo.size());
            std::vector<int> sub;
            for (size_t i = pos; i < end; ++i) if (entries[todo[i]].alive) sub.push_back(todo[i]);
            if (sub.empty()) continue;

            std::vector<std::pair<int, PureDConfig>> lk_vec;
            std::mutex lmtx; std::atomic<size_t> ni{0};
            std::vector<std::thread> ths;
            for (int th = 0; th < N_THREADS; ++th) {
                ths.emplace_back([&]() {
                    while (true) {
                        size_t k = ni.fetch_add(1);
                        if (k >= sub.size()) break;
                        int idx = sub[k]; PureDConfig kcfg;
                        if (!audit_entry(idx, max_r, off, kcfg)) {
                            std::lock_guard<std::mutex> lk(lmtx);
                            lk_vec.push_back({idx, std::move(kcfg)});
                        } else {
                            entries[idx].clean_off = std::max<uint8_t>(entries[idx].clean_off, uint8_t(off));
                        }
                    }
                });
            }
            for (auto& th : ths) th.join();

            if (!lk_vec.empty()) {
                size_t old_b = bank.size();
                for (auto& [idx, kcfg] : lk_vec) {
                    if (entries[idx].alive) {
                        entries[idx].alive = 0;
                        all_killed.push_back(entries[idx].D.id);
                        bk++;
                    }
                    if (!kcfg.canon_key.empty() && bank_keys.insert(kcfg.canon_key).second) {
                        kcfg.id = (int)bank.size();
                        finalize_config(kcfg);
                        assert(crown_killed_by_cfgs(entries[idx].amb, entries[idx].nc, entries[idx].cdeg,
                                                    entries[idx].adj_m, entries[idx].c5, entries[idx].c6, entries[idx].c7,
                                                    {kcfg}, 0));
                        round_new.push_back(kcfg);
                        bank.push_back(std::move(kcfg));
                    }
                }
                if (bank.size() > old_b) sk += sweep_new_cfgs(old_b, all_killed);
            }
            if ((pos / MINI) % 10 == 9 || end == todo.size()) {
                double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                std::cerr << "  audit(off=" << off << ") " << end << "/" << todo.size()
                          << " bk=" << bk << " sk=" << sk << " new=" << round_new.size()
                          << " cache=" << d_cache.size() << " [" << dt << "s]\n";
            }
        }
        {
            std::ofstream fout(batch_cfg_out);
            for (size_t i = 0; i < round_new.size(); ++i) {
                const auto& c = round_new[i];
                fout << "CFG " << c.id << " r=" << c.ring << " m=" << c.m
                     << " S0=" << c.s0_cnt << " rounds=" << c.rounds << " degs=";
                for (int j = 0; j < c.m; ++j) fout << c.deg[j];
                fout << " edges=" << c.edges.size();
                for (auto [a, b] : c.edges) fout << " " << a << ":" << b;
                fout << "\n";
            }
        }
        int rem = 0; for (const auto& e : entries) if (e.alive) rem++;
        std::cout << "RESULT " << bk << " " << sk << " " << round_new.size() << " " << rem << " " << d_cache.size() << "\n";
        std::cout << "KILLED " << all_killed.size();
        for (int id : all_killed) std::cout << " " << id;
        std::cout << "\n" << std::flush;
    }

    void dump_state(const std::string& dead_p, const std::string& aud_p) {
        std::ofstream fd(dead_p), fa(aud_p);
        int nd = 0, na = 0;
        for (const auto& e : entries) {
            if (!e.alive) { fd << e.D.id << "\n"; nd++; }
            if (e.clean_off > 0) { fa << e.D.id << " " << int(e.clean_off) << "\n"; na++; }
        }
        std::cout << "OK_DUMP " << nd << " " << na << "\n" << std::flush;
    }
};

static bool is_killed_clamped(const TwoBallAmbient& amb, int nc, const std::vector<int>& cdeg,
                              const uint32_t* adj_m, int c5, int c6, int c7,
                              const std::vector<PureDConfig>& cfgs) {
    int phi[16];
    for (size_t ci = 0; ci < cfgs.size(); ++ci) {
        const auto& cfg = cfgs[ci];
        if (cfg.m > nc || cfg.c5 > c5 || cfg.c6 > c6 || cfg.c7 > c7) continue;
        for (int i = 0; i < cfg.m; ++i) phi[i] = -1;
        uint32_t used = 0; bool found = false;
        auto rec = [&](auto& self, int k) -> void {
            if (found) return;
            if (k == cfg.m) { if (check_rot_amb(amb, nc, cfg, phi)) found = true; return; }
            int u = cfg.order[k], wd = cfg.deg[u], nd = (int)cfg.int_adj[u].size();
            uint32_t cm = ((1u << nc) - 1u) & ~used;
            for (int nb : cfg.int_adj[u]) if (phi[nb] != -1) cm &= adj_m[phi[nb]];
            while (cm) {
                int h = __builtin_ctz(cm); cm &= cm - 1;
                if (cdeg[h] != wd || __builtin_popcount(adj_m[h]) < nd) continue;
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

static std::vector<PureDConfig> load_p11_bank(const std::string& path) {
    std::vector<PureDConfig> bank;
    std::ifstream fin(path); std::string line;
    while (std::getline(fin, line)) {
        if (line.rfind("CFG ", 0) != 0) continue;
        std::istringstream iss(line);
        std::string tok, r_s, m_s, s0_s, rd_s, deg_s, ed_s; int id_in;
        iss >> tok >> id_in >> r_s >> m_s >> s0_s >> rd_s >> deg_s >> ed_s;
        int r = std::stoi(r_s.substr(2)), m = std::stoi(m_s.substr(2)), ne = std::stoi(ed_s.substr(6));
        std::string dstr = deg_s.substr(5);
        std::vector<std::pair<int, int>> edges(ne);
        for (int i = 0; i < ne; ++i) { std::string uv; iss >> uv; size_t c = uv.find(':'); edges[i] = {std::stoi(uv.substr(0, c)), std::stoi(uv.substr(c + 1))}; }
        int V = r + m; std::vector<std::set<int>> adj(V);
        for (int i = 0; i < r; ++i) { int j = (i + 1) % r; adj[i].insert(j); adj[j].insert(i); }
        for (auto [u, v] : edges) { adj[u].insert(v); adj[v].insert(u); }
        std::map<std::pair<int, int>, int> dart_opp; std::vector<std::array<int, 3>> q_tris;
        auto add_tri = [&](int a, int b, int c) {
            if (!dart_opp.count({a, b})) { dart_opp[{a, b}] = c; dart_opp[{b, c}] = a; dart_opp[{c, a}] = b; q_tris.push_back({a, b, c}); }
        };
        for (int i = 0; i < r; ++i) { int j = (i + 1) % r, uf = -1; for (int u = r; u < V; ++u) if (adj[i].count(u) && adj[j].count(u)) { uf = u; break; } add_tri(i, j, uf); }
        for (size_t qi = 0; qi < q_tris.size(); ++qi) {
            auto tri = q_tris[qi];
            for (int e = 0; e < 3; ++e) {
                int a = tri[e], b = tri[(e + 1) % 3], c = tri[(e + 2) % 3];
                if (a < r && b < r) continue; if (dart_opp.count({b, a})) continue;
                int df = -1; for (int nb : adj[a]) if (nb != c && adj[b].count(nb)) { df = nb; break; }
                if (df != -1) add_tri(b, a, df);
            }
        }
        PureDConfig cfg; cfg.id = id_in; cfg.ring = r; cfg.m = m; cfg.edges = edges;
        cfg.deg.resize(m); cfg.rot.resize(m);
        for (int u = 0; u < m; ++u) {
            int gu = r + u; cfg.deg[u] = dstr[u] - '0';
            int start = *adj[gu].begin(), cur = start;
            std::vector<int> cyc;
            while (true) { cyc.push_back(cur); auto it = dart_opp.find({gu, cur}); if (it == dart_opp.end()) break; cur = it->second; if (cur == start) break; }
            for (int nb : cyc) cfg.rot[u].push_back(nb >= r ? Slot{0, (uint8_t)(nb - r)} : Slot{1, (uint8_t)nb});
        }
        cfg.int_adj.assign(m, {});
        for (auto [u, v] : edges) if (u >= r && v >= r) { cfg.int_adj[u - r].push_back(v - r); cfg.int_adj[v - r].push_back(u - r); }
        cfg.c5 = cfg.c6 = cfg.c7 = 0;
        for (int u = 0; u < m; ++u) { if (cfg.deg[u] == 5) cfg.c5++; else if (cfg.deg[u] == 6) cfg.c6++; else cfg.c7++; }
        std::vector<int> vis(m, 0); int s0 = 0;
        for (int u = 1; u < m; ++u) if (cfg.deg[u] > cfg.deg[s0] || (cfg.deg[u] == cfg.deg[s0] && cfg.int_adj[u].size() > cfg.int_adj[s0].size())) s0 = u;
        cfg.order.push_back(s0); vis[s0] = 1;
        while ((int)cfg.order.size() < m) {
            int best = -1, bs = -1;
            for (int u = 0; u < m; ++u) if (!vis[u]) {
                int lnk = 0; for (int nb : cfg.int_adj[u]) if (vis[nb]) lnk++;
                if (lnk == 0) continue;
                int sc = lnk * 100 + cfg.deg[u] * 10 + (int)cfg.int_adj[u].size();
                if (sc > bs) { bs = sc; best = u; }
            }
            cfg.order.push_back(best); vis[best] = 1;
        }
        bank.push_back(std::move(cfg));
    }
    return bank;
}

int main(int argc, char** argv) {
    auto bank = load_p11_bank(argv[1]);
    std::unordered_set<int> dead_ids;
    { std::ifstream fd(argv[2]); int id; while (fd >> id) dead_ids.insert(id); }
    std::ifstream fa(argv[3]);
    std::ofstream fo(argv[4]);
    int id, u_, v_, p_, x_, t0_, t1_, q_, r_, fpu_, fpv_, fxu_, fxv_;
    int tot = 0, topo = 0, still_dead = 0, reopened = 0;
    while (fa >> id >> u_ >> v_ >> p_ >> x_ >> t0_ >> t1_ >> q_ >> r_
              >> fpu_ >> fpv_ >> fxu_ >> fxv_) {
        if (!dead_ids.count(id)) continue;
        Diamond12 D{id, (uint8_t)u_, (uint8_t)v_, (uint8_t)p_, (uint8_t)x_, (uint8_t)t0_, (uint8_t)t1_,
                    (uint8_t)q_, (uint8_t)r_, (uint8_t)fpu_, (uint8_t)fpv_, (uint8_t)fxu_, (uint8_t)fxv_};
        tot++;
        int nc; std::vector<int> cdeg;
        TwoBallAmbient amb = build_diamond12_ambient(D, nc, cdeg);
        if (amb.nh < 0) { topo++; still_dead++; continue; }
        // Relax ONLY outer f-vertices (h >= 8) with cdeg[h] == 7 to 99!
        for (int h = 8; h < nc; ++h) if (cdeg[h] == 7) cdeg[h] = 99;
        uint32_t adj_m[16] = {0}; int c5=0, c6=0, c7=0;
        for (int h = 0; h < nc; ++h) {
            if (cdeg[h]==5) c5++; else if (cdeg[h]==6) c6++; else if (cdeg[h]==7) c7++;
            for (int nb : amb.rot[h]) if (nb < nc) adj_m[h] |= (1u << nb);
        }
        if (is_killed_clamped(amb, nc, cdeg, adj_m, c5, c6, c7, bank)) {
            still_dead++;
        } else {
            reopened++;
            fo << id << "\n";
        }
    }
    std::cout << "D12_REOPEN tot_dead=" << tot << " topo=" << topo << " still_dead=" << still_dead << " REOPENED=" << reopened << "\n";
    return 0;
}
