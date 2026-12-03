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





// ============================================================================
// PART 4: GENERALIZED d in {5, 6, 7} WHEEL CORE & EDGE AMBIENT BUILDER
// ============================================================================
static TwoBallAmbient build_wheel_ambient_d567(int d, const int w[7], const int s[7],
                                               const std::vector<int>& pdeg_flat,
                                               int& out_ncore) {
    int nh = 1 + 2 * d;
    std::vector<int> Z;
    std::map<int, int> pos_in_Z;
    std::vector<int> target_deg(nh, 0);
    target_deg[0] = d;
    for (int i = 0; i < d; ++i) {
        target_deg[1 + i] = w[i];
        target_deg[1 + d + i] = s[i];
    }

    int next_v = nh, p_ptr = 0;
    std::vector<std::vector<int>> p_ids(d);
    for (int i = 0; i < d; ++i) {
        int np = w[i] - 5;
        for (int k = 0; k < np; ++k) {
            int pv = next_v++;
            p_ids[i].push_back(pv);
            target_deg.push_back(pdeg_flat[p_ptr++]);
            pos_in_Z[pv] = (int)Z.size();
            Z.push_back(pv);
        }
        int sv = 1 + d + i;
        pos_in_Z[sv] = (int)Z.size();
        Z.push_back(sv);
    }
    assert(p_ptr == (int)pdeg_flat.size());
    int ncore = next_v;
    assert(ncore <= 32);
    out_ncore = ncore;

    int M = (int)Z.size();
    std::vector<int> uf(M);
    std::iota(uf.begin(), uf.end(), 0);
    auto uff = [&](auto& self, int x) -> int { return uf[x] == x ? x : uf[x] = self(self, uf[x]); };
    auto ufu = [&](int a, int b) { a = uff(uff, a); b = uff(uff, b); if (a != b) uf[b] = a; };
    for (int i = 0; i < d; ++i) {
        if (s[i] == 5) {
            int t = pos_in_Z[1 + d + i];
            ufu((t + M - 1) % M, t);
        }
    }
    std::map<int, int> q_vid;
    auto get_q = [&](int t) {
        int r = uff(uff, t);
        if (!q_vid.count(r)) q_vid[r] = next_v++;
        return q_vid[r];
    };

    std::vector<std::array<int, 3>> tris;
    for (int i = 0; i < d; ++i) {
        int wi = 1 + i, wn = 1 + ((i + 1) % d), si = 1 + d + i;
        tris.push_back({0, wi, wn});
        tris.push_back({wn, wi, si});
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
        int extra = (1 + d <= z && z < 1 + 2 * d) ? (s[z - (1 + d)] - 6) : (target_deg[z] - 5);
        assert(extra >= 0);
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

    int V = next_v;
    assert((int)tris.size() == 2 * V - 4);
    std::vector<std::map<int, int>> nxt(V);
    for (auto [x, y, z] : tris) { nxt[x][y] = z; nxt[y][z] = x; nxt[z][x] = y; }
    TwoBallAmbient amb;
    amb.nh = ncore; amb.V = V; amb.rot.resize(V); amb.pos.assign(V, std::vector<int>(V, -1));
    for (int u = 0; u < V; ++u) {
        int st = nxt[u].begin()->first, cur = st;
        do { amb.pos[u][cur] = (int)amb.rot[u].size(); amb.rot[u].push_back(cur); cur = nxt[u][cur]; } while (cur != st);
    }
    for (int u = 0; u < ncore; ++u) assert((int)amb.rot[u].size() == target_deg[u]);
    return amb;
}

// Fast tile core topology (depends ONLY on d, w, s — NOT on p degrees!)
struct TileCoreTopo {
    int d, nh, ncore, np_tot;
    int w[7], s[7];
    int p_start[7], p_cnt[7]; // index into flat p array [0..np_tot-1]; vertex id = nh + idx
    uint32_t hadj[32];
    int hadj_deg[32];
    int base_deg[32]; // exact for 0..nh-1, 6 default for p's
};

static TileCoreTopo build_tile_core_topo(int d, const int w[7], const int s[7]) {
    TileCoreTopo T{};
    T.d = d; T.nh = 1 + 2 * d;
    for (int i = 0; i < d; ++i) { T.w[i] = w[i]; T.s[i] = s[i]; }
    int np = 0;
    for (int i = 0; i < d; ++i) {
        T.p_start[i] = np;
        T.p_cnt[i] = w[i] - 5;
        np += T.p_cnt[i];
    }
    T.np_tot = np;
    T.ncore = T.nh + np;
    assert(T.ncore <= 32);
    std::vector<int> dummy_p(np, 6);
    int nc_chk = 0;
    TwoBallAmbient amb = build_wheel_ambient_d567(d, w, s, dummy_p, nc_chk);
    assert(nc_chk == T.ncore);
    for (int u = 0; u < T.ncore; ++u) {
        T.hadj[u] = 0;
        for (int nb : amb.rot[u]) if (nb < T.ncore) T.hadj[u] |= (1u << nb);
        T.hadj_deg[u] = __builtin_popcount(T.hadj[u]);
        T.base_deg[u] = (int)amb.rot[u].size();
    }
    return T;
}

// Load master verified Pure-D bank (CFG format)
static std::vector<PureDConfig> load_cfg_bank(const std::string& path) {
    std::vector<PureDConfig> bank;
    std::unordered_set<std::string> seen;
    std::ifstream fin(path);
    std::string line;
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
        if (!seen.insert(key).second) continue;

        int V = r + m;
        std::vector<std::set<int>> adj(V);
        for (int i = 0; i < r; ++i) { int j = (i + 1) % r; adj[i].insert(j); adj[j].insert(i); }
        for (auto [u, v] : edges) { adj[u].insert(v); adj[v].insert(u); }
        std::map<std::pair<int, int>, int> dart_opp;
        std::vector<std::array<int, 3>> q_tris;
        auto add_tri = [&](int a, int b, int c) {
            if (!dart_opp.count({a, b})) {
                dart_opp[{a, b}] = c; dart_opp[{b, c}] = a; dart_opp[{c, a}] = b;
                q_tris.push_back({a, b, c});
            }
        };
        for (int i = 0; i < r; ++i) {
            int j = (i + 1) % r, u_f = -1;
            for (int u = r; u < V; ++u) if (adj[i].count(u) && adj[j].count(u)) { u_f = u; break; }
            assert(u_f != -1);
            add_tri(i, j, u_f);
        }
        for (size_t qi = 0; qi < q_tris.size(); ++qi) {
            auto tri = q_tris[qi];
            for (int e = 0; e < 3; ++e) {
                int a = tri[e], b = tri[(e + 1) % 3], c = tri[(e + 2) % 3];
                if (a < r && b < r) continue;
                if (dart_opp.count({b, a})) continue;
                int d_f = -1;
                for (int nb : adj[a]) if (nb != c && adj[b].count(nb)) { d_f = nb; break; }
                if (d_f != -1) add_tri(b, a, d_f);
            }
        }
        PureDConfig cfg;
        cfg.id = (int)bank.size(); cfg.ring = r; cfg.m = m;
        cfg.s0_cnt = s0c; cfg.rounds = rds; cfg.canon_key = key; cfg.edges = edges;
        cfg.deg.resize(m); cfg.rot.resize(m);
        bool ok = true;
        for (int u = 0; u < m; ++u) {
            int gu = r + u;
            cfg.deg[u] = dstr[u] - '0';
            int start = *adj[gu].begin(), cur = start;
            std::vector<Slot> rlist;
            do {
                rlist.push_back(cur < r ? Slot{1, uint8_t(cur)} : Slot{0, uint8_t(cur - r)});
                auto it = dart_opp.find({gu, cur});
                if (it == dart_opp.end()) { ok = false; break; }
                cur = it->second;
                if ((int)rlist.size() > cfg.deg[u] + 2) { ok = false; break; }
            } while (cur != start);
            if (!ok || (int)rlist.size() != cfg.deg[u]) { ok = false; break; }
            cfg.rot[u] = std::move(rlist);
        }
        assert(ok);
        finalize_config(cfg);
        bank.push_back(std::move(cfg));
    }
    return bank;
}

// Fast exact self-certified check: does ANY cfg in bank embed in known_mask (touching req_mask)
// with EXACT canonical disk isomorphism certified by extract_full_config(G, S)?
static int find_bank_killer(const TileCoreTopo& T, const std::vector<int>& pdeg_flat,
                            uint32_t known_mask, uint32_t req_mask,
                            const std::vector<PureDConfig>& bank) {
    if (req_mask == 0) return -1;
    int hdeg[32];
    int c5 = 0, c6 = 0, c7 = 0;
    for (int u = 0; u < T.nh; ++u) {
        hdeg[u] = T.base_deg[u];
        if ((known_mask >> u) & 1u) { if (hdeg[u] == 5) c5++; else if (hdeg[u] == 6) c6++; else c7++; }
    }
    for (int k = 0; k < T.np_tot; ++k) {
        int u = T.nh + k;
        hdeg[u] = pdeg_flat[k];
        if ((known_mask >> u) & 1u) { if (hdeg[u] == 5) c5++; else if (hdeg[u] == 6) c6++; else c7++; }
    }
    // Pre-build degree-filtered masks inside known_mask!
    uint32_t dmask[8] = {0};
    for (int u = 0; u < T.ncore; ++u) if ((known_mask >> u) & 1u) dmask[hdeg[u]] |= (1u << u);

    bool amb_built = false;
    TwoBallAmbient amb;
    std::vector<uint8_t> in_S;
    std::vector<int> S_list;

    int phi[16];
    for (const auto& cfg : bank) {
        if (cfg.c5 > c5 || cfg.c6 > c6 || cfg.c7 > c7) continue;
        // Quick check: at least one vertex of cfg must have degree matching some vertex in req_mask
        bool any_req = false;
        for (int u = 0; u < cfg.m; ++u) if (dmask[cfg.deg[u]] & req_mask) { any_req = true; break; }
        if (!any_req) continue;

        for (int i = 0; i < cfg.m; ++i) phi[i] = -1;
        uint32_t used = 0;
        bool found = false;

        auto rec = [&](auto& self, int k) -> void {
            if (found) return;
            if (k == cfg.m) {
                if ((used & req_mask) == 0) return;
                // Stage 2: Exact planar extraction & canonical disk isomorphism certification!
                if (!amb_built) {
                    int nc_chk = 0;
                    amb = build_wheel_ambient_d567(T.d, T.w, T.s, pdeg_flat, nc_chk);
                    in_S.assign(amb.V, 0);
                    amb_built = true;
                }
                S_list.clear();
                for (int i = 0; i < cfg.m; ++i) { in_S[phi[i]] = 1; S_list.push_back(phi[i]); }
                PureDConfig ext;
                int r = extract_full_config(amb, in_S, S_list, 14, ext);
                for (int u : S_list) in_S[u] = 0;
                if (r == cfg.ring && canonical_disk_key(r, cfg.m, ext.edges) == cfg.canon_key) {
                    found = true;
                }
                return;
            }
            int u = cfg.order[k], wd = cfg.deg[u], nd = (int)cfg.int_adj[u].size();
            uint32_t req = 0;
            uint32_t cand = dmask[wd] & ~used;
            for (int nb : cfg.int_adj[u]) {
                if (phi[nb] != -1) {
                    req |= (1u << phi[nb]);
                    cand &= T.hadj[phi[nb]];
                }
            }
            while (cand) {
                int h = __builtin_ctz(cand);
                cand &= cand - 1;
                // Induced subgraph exact check: h must NOT be adjacent to any already-placed non-neighbor of u!
                if ((T.hadj[h] & used) != req) continue;
                if (T.hadj_deg[h] < nd) continue;
                phi[u] = h; used |= (1u << h);
                self(self, k + 1);
                phi[u] = -1; used &= ~(1u << h);
                if (found) return;
            }
        };
        rec(rec, 0);
        if (found) return cfg.id;
    }
    return -1;
}

// Helper: populate pdeg_flat and p_mask for a subset of sectors/spokes of a wheel!
// Given a single sector state st_sec = (t2, t3, zq) at sector sec:
//   p_sec[-1] (if w[sec]>=6) gets degree t2
//   p_{sec+1}[0] (if w[(sec+1)%d]>=6) gets degree t3
static void apply_sector_state(const TileCoreTopo& T, int sec, int t2, int t3,
                               std::vector<int>& pdeg_flat, uint32_t& pmask) {
    int s_nxt = (sec + 1) % T.d;
    if (T.p_cnt[sec] > 0) {
        int idx = T.p_start[sec] + T.p_cnt[sec] - 1;
        pdeg_flat[idx] = t2;
        pmask |= (1u << (T.nh + idx));
    }
    if (T.p_cnt[s_nxt] > 0) {
        int idx = T.p_start[s_nxt];
        pdeg_flat[idx] = t3;
        pmask |= (1u << (T.nh + idx));
    }
}

int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "Usage:\n"
                  << "  dag_edge_bank_sweeper DIAG_WHEELS <bank.txt> <wheels.txt> [threads=6]\n"
                  << "  dag_edge_bank_sweeper SWEEP_EDGES <bank.txt> <edges_in.txt> <dead_out.txt> [threads=6]\n";
        return 1;
    }
    std::string mode = argv[1];
    std::string bank_path = argv[2];
    auto t0 = std::chrono::steady_clock::now();
    auto bank = load_cfg_bank(bank_path);
    std::cerr << "Loaded " << bank.size() << " verified Pure-D configs in "
              << std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() << "s\n" << std::flush;

    if (mode == "DIAG_WHEELS") {
        std::string wh_path = argv[3];
        int n_threads = (argc >= 5) ? std::atoi(argv[4]) : 6;
        struct WJob { int wid, d, w[7], s[7], t2[7], t3[7], zq[7]; };
        std::vector<WJob> jobs;
        std::ifstream fin(wh_path);
        std::string line;
        while (std::getline(fin, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream iss(line);
            WJob j{}; std::string ws, ss;
            if (!(iss >> j.wid >> j.d >> ws >> ss)) continue;
            for (int i = 0; i < j.d; ++i) {
                j.w[i] = ws[i] - '0'; j.s[i] = ss[i] - '0';
                iss >> j.t2[i] >> j.t3[i] >> j.zq[i];
            }
            jobs.push_back(j);
        }
        std::atomic<size_t> nxt{0};
        std::atomic<int> k_vtx{0}, k_edge{0}, k_wedge2{0}, k_full{0}, alive_cnt{0};
        std::atomic<int> k5_vtx{0}, k5_edge{0}, k5_wedge2{0}, k5_full{0};
        std::atomic<int> k6_vtx{0}, k6_edge{0}, k6_wedge2{0}, k6_full{0};
        std::mutex w2_mtx;
        std::vector<std::string> w2_lines;

        auto worker = [&]() {
            while (true) {
                size_t ji = nxt.fetch_add(1);
                if (ji >= jobs.size()) break;
                const auto& j = jobs[ji];
                TileCoreTopo T = build_tile_core_topo(j.d, j.w, j.s);
                uint32_t base_mask = (1u << T.nh) - 1u;

                // Level 1: Single DAG vertex (1 sector state -> up to 2 p-vertices)
                bool hit = false;
                for (int sec = 0; sec < j.d && !hit; ++sec) {
                    std::vector<int> pd(T.np_tot, 6); uint32_t pm = 0;
                    apply_sector_state(T, sec, j.t2[sec], j.t3[sec], pd, pm);
                    if (find_bank_killer(T, pd, base_mask | pm, pm, bank) >= 0) hit = true;
                }
                if (hit) { k_vtx++; if (j.d==5) k5_vtx++; else k6_vtx++; continue; }

                // Level 2: Single DAG edge (2 adjacent sectors -> up to 4 p-vertices!)
                for (int i = 0; i < j.d && !hit; ++i) {
                    int prev = (i + j.d - 1) % j.d;
                    std::vector<int> pd(T.np_tot, 6); uint32_t pm = 0;
                    apply_sector_state(T, prev, j.t2[prev], j.t3[prev], pd, pm);
                    apply_sector_state(T, i, j.t2[i], j.t3[i], pd, pm);
                    if (find_bank_killer(T, pd, base_mask | pm, pm, bank) >= 0) hit = true;
                }
                if (hit) { k_edge++; if (j.d==5) k5_edge++; else k6_edge++; continue; }

                // Level 3: 2-step DAG wedge (3 consecutive sectors -> up to 6 p-vertices!)
                for (int i = 0; i < j.d; ++i) {
                    int s0 = (i + j.d - 1) % j.d, s1 = i, s2 = (i + 1) % j.d;
                    std::vector<int> pd(T.np_tot, 6); uint32_t pm = 0;
                    apply_sector_state(T, s0, j.t2[s0], j.t3[s0], pd, pm);
                    apply_sector_state(T, s1, j.t2[s1], j.t3[s1], pd, pm);
                    apply_sector_state(T, s2, j.t2[s2], j.t3[s2], pd, pm);
                    int kid = find_bank_killer(T, pd, base_mask | pm, pm, bank);
                    if (kid >= 0) {
                        hit = true;
                        std::ostringstream oss;
                        oss << j.wid << " " << j.d << " " << s1 << " "
                            << j.t2[s0] << " " << j.t3[s0] << " "
                            << j.t2[s1] << " " << j.t3[s1] << " "
                            << j.t2[s2] << " " << j.t3[s2] << " " << kid;
                        std::lock_guard<std::mutex> lk(w2_mtx);
                        w2_lines.push_back(oss.str());
                        break;
                    }
                }
                if (hit) { k_wedge2++; if (j.d==5) k5_wedge2++; else k6_wedge2++; continue; }

                // Level 4: Full wheel (all d sectors)
                std::vector<int> pd(T.np_tot, 6); uint32_t pm = 0;
                for (int sec = 0; sec < j.d; ++sec) apply_sector_state(T, sec, j.t2[sec], j.t3[sec], pd, pm);
                if (find_bank_killer(T, pd, base_mask | pm, pm, bank) >= 0) {
                    k_full++; if (j.d==5) k5_full++; else k6_full++;
                } else {
                    alive_cnt++;
                }
            }
        };
        std::vector<std::thread> ths;
        for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
        for (auto& th : ths) th.join();
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        int tot_k = k_vtx + k_edge + k_wedge2 + k_full;
        std::cout << "DIAG_WHEELS_DONE total=" << jobs.size() << " killed=" << tot_k
                  << " (vtx=" << k_vtx << ", edge=" << k_edge << ", wedge2=" << k_wedge2 << ", full=" << k_full << ")"
                  << " | alive=" << alive_cnt << " [" << dt << "s]\n";
        std::cout << "  d=5: vtx=" << k5_vtx << ", edge=" << k5_edge << ", wedge2=" << k5_wedge2 << ", full=" << k5_full
                  << " (sum=" << (k5_vtx+k5_edge+k5_wedge2+k5_full) << ")\n";
        std::cout << "  d=6: vtx=" << k6_vtx << ", edge=" << k6_edge << ", wedge2=" << k6_wedge2 << ", full=" << k6_full
                  << " (sum=" << (k6_vtx+k6_edge+k6_wedge2+k6_full) << ")\n";
        if (argc >= 6) {
            std::ofstream fw(argv[5]);
            for (const auto& s_ln : w2_lines) fw << s_ln << "\n";
            std::cerr << "Wrote " << w2_lines.size() << " dead 2-step wedges to " << argv[5] << "\n";
        }
        return 0;
    } else if (mode == "SWEEP_EDGES") {
        // Input format: grouped by tile!
        // TILE <tid> <d> <w_str> <s_str> <n_vtx> <n_edges>
        // V <vid> <sec> <t2> <t3>
        // E <eid> <spoke_i> <si_t2> <si_t3> <so_t2> <so_t3>
        std::string in_path = argv[3];
        std::string out_path = argv[4];
        int n_threads = (argc >= 6) ? std::atoi(argv[5]) : 6;
        struct VItem { int vid, sec, t2, t3; };
        struct EItem { int eid, spoke_i, si_t2, si_t3, so_t2, so_t3; };
        struct TileBlock {
            int tid, d, w[7], s[7];
            std::vector<VItem> vtxs;
            std::vector<EItem> edges;
        };
        std::vector<TileBlock> blocks;
        std::ifstream fin(in_path);
        std::string tag;
        while (fin >> tag) {
            if (tag == "TILE") {
                TileBlock B{}; std::string ws, ss; int nv, ne;
                fin >> B.tid >> B.d >> ws >> ss >> nv >> ne;
                for (int i = 0; i < B.d; ++i) { B.w[i] = ws[i] - '0'; B.s[i] = ss[i] - '0'; }
                B.vtxs.resize(nv); B.edges.resize(ne);
                for (int k = 0; k < nv; ++k) {
                    std::string vt; fin >> vt >> B.vtxs[k].vid >> B.vtxs[k].sec >> B.vtxs[k].t2 >> B.vtxs[k].t3;
                }
                for (int k = 0; k < ne; ++k) {
                    std::string et; fin >> et >> B.edges[k].eid >> B.edges[k].spoke_i
                                        >> B.edges[k].si_t2 >> B.edges[k].si_t3 >> B.edges[k].so_t2 >> B.edges[k].so_t3;
                }
                blocks.push_back(std::move(B));
            }
        }
        std::cerr << "Loaded " << blocks.size() << " tile DAG blocks for SWEEP_EDGES (threads=" << n_threads << ")\n" << std::flush;
        std::atomic<size_t> nxt{0}, done_b{0}, tot_kv{0}, tot_ke{0};
        std::vector<std::vector<int>> dead_v_per(blocks.size()), dead_e_per(blocks.size());

        auto worker = [&]() {
            while (true) {
                size_t bi = nxt.fetch_add(1);
                if (bi >= blocks.size()) break;
                const auto& B = blocks[bi];
                TileCoreTopo T = build_tile_core_topo(B.d, B.w, B.s);
                uint32_t base_mask = (1u << T.nh) - 1u;

                // Step A: Sweep DAG vertices!
                std::unordered_set<uint64_t> dead_sec_st;
                for (const auto& v : B.vtxs) {
                    std::vector<int> pd(T.np_tot, 6); uint32_t pm = 0;
                    apply_sector_state(T, v.sec, v.t2, v.t3, pd, pm);
                    if (find_bank_killer(T, pd, base_mask | pm, pm, bank) >= 0) {
                        dead_v_per[bi].push_back(v.vid);
                        dead_sec_st.insert((uint64_t(v.sec) << 16) | (uint64_t(v.t2) << 8) | uint64_t(v.t3));
                    }
                }
                // Step B: Sweep surviving DAG edges!
                for (const auto& e : B.edges) {
                    int prev = (e.spoke_i + B.d - 1) % B.d;
                    uint64_t k_in  = (uint64_t(prev) << 16) | (uint64_t(e.si_t2) << 8) | uint64_t(e.si_t3);
                    uint64_t k_out = (uint64_t(e.spoke_i) << 16) | (uint64_t(e.so_t2) << 8) | uint64_t(e.so_t3);
                    if (dead_sec_st.count(k_in) || dead_sec_st.count(k_out)) {
                        dead_e_per[bi].push_back(e.eid);
                        continue;
                    }
                    std::vector<int> pd(T.np_tot, 6); uint32_t pm = 0;
                    apply_sector_state(T, prev, e.si_t2, e.si_t3, pd, pm);
                    apply_sector_state(T, e.spoke_i, e.so_t2, e.so_t3, pd, pm);
                    if (find_bank_killer(T, pd, base_mask | pm, pm, bank) >= 0) {
                        dead_e_per[bi].push_back(e.eid);
                    }
                }
                tot_kv.fetch_add(dead_v_per[bi].size(), std::memory_order_relaxed);
                tot_ke.fetch_add(dead_e_per[bi].size(), std::memory_order_relaxed);
                size_t dn = done_b.fetch_add(1) + 1;
                if (dn % 400 == 0 || dn == blocks.size()) {
                    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    std::cerr << "  [sweep] " << dn << "/" << blocks.size()
                              << " tiles | dead_vtx=" << tot_kv.load() << " | dead_edges=" << tot_ke.load()
                              << " [" << dt << "s]\n" << std::flush;
                }
            }
        };
        std::vector<std::thread> ths;
        for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
        for (auto& th : ths) th.join();

        std::ofstream fout(out_path);
        for (size_t bi = 0; bi < blocks.size(); ++bi) {
            if (dead_v_per[bi].empty() && dead_e_per[bi].empty()) continue;
            fout << "T " << blocks[bi].tid << " " << dead_v_per[bi].size() << " " << dead_e_per[bi].size();
            for (int v : dead_v_per[bi]) fout << " " << v;
            for (int e : dead_e_per[bi]) fout << " " << e;
            fout << "\n";
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "SWEEP_EDGES_DONE tiles=" << blocks.size()
                  << " dead_vtx=" << tot_kv.load() << " dead_edges=" << tot_ke.load() << " [" << dt << "s]\n";
        return 0;
    }
    return 1;
}
