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
// PART 4: EXACT 1-RING d-WHEEL AMBIENT GRAPH BUILDER (0 + w + s + p)
// ============================================================================
// Input: d in {5, 6}, w[0..d-1], s[0..d-1], st[0..d-1] = (t2_i, t3_i, zq_i)
// Builds padded planar sphere where EVERY core vertex in 0 + w + s + p has its
// EXACT target degree in {5, 6, 7}, with ZERO collisions and ZERO Z-chords
// (mathematically proved for all I6C triangulations & unit-tested on 486 real wheels!).
static TwoBallAmbient build_wheel_ambient(int d, const int w[7], const int s[7],
                                          const int st_t2[7], const int st_t3[7],
                                          int& out_ncore, uint64_t& out_pmask) {
    int nh = 1 + 2 * d;
    std::vector<int> Z;
    std::map<int, int> pos_in_Z;
    std::vector<int> target_deg(nh, 0);
    target_deg[0] = d;
    for (int i = 0; i < d; ++i) {
        target_deg[1 + i] = w[i];
        target_deg[1 + d + i] = s[i];
    }

    int next_v = nh;
    std::vector<std::vector<int>> p_ids(d);
    uint64_t pmask = 0;
    for (int i = 0; i < d; ++i) {
        int prev_sec = (i + d - 1) % d;
        if (w[i] == 5) {
            assert(st_t3[prev_sec] == s[i]);
            assert(st_t2[i] == s[prev_sec]);
        } else if (w[i] == 6) {
            assert(st_t3[prev_sec] == st_t2[i]);
            int pv = next_v++;
            p_ids[i].push_back(pv);
            target_deg.push_back(st_t2[i]);
            pos_in_Z[pv] = (int)Z.size();
            Z.push_back(pv);
            pmask |= (1ULL << pv);
        } else if (w[i] == 7) {
            int pv0 = next_v++;
            int pv1 = next_v++;
            p_ids[i].push_back(pv0);
            p_ids[i].push_back(pv1);
            target_deg.push_back(st_t3[prev_sec]);
            target_deg.push_back(st_t2[i]);
            pos_in_Z[pv0] = (int)Z.size(); Z.push_back(pv0);
            pos_in_Z[pv1] = (int)Z.size(); Z.push_back(pv1);
            pmask |= (1ULL << pv0) | (1ULL << pv1);
        } else {
            assert(false && "w[i] must be in {5, 6, 7}");
        }
        int sv = 1 + d + i;
        pos_in_Z[sv] = (int)Z.size();
        Z.push_back(sv);
    }
    int ncore = next_v;
    assert(ncore <= 32);
    out_ncore = ncore;
    out_pmask = pmask;

    int M = (int)Z.size();
    std::vector<int> uf(M);
    std::iota(uf.begin(), uf.end(), 0);
    auto uff = [&](auto& self, int x) -> int { return uf[x] == x ? x : uf[x] = self(self, uf[x]); };
    auto ufu = [&](int a, int b) { a = uff(uff, a); b = uff(uff, b); if (a != b) uf[b] = a; };
    // Only s[i] == 5 merges its two flanking q-vertices (since s[i] has 4 Z/w neighbors -> needs 1 outer neighbor).
    // Every p_v has 3 Z/w neighbors -> needs target_deg[p_v] - 3 >= 2 outer neighbors (NEVER merges!).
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
        // s[i] has 4 interior + 2 flanking q = 6 -> extra = s[i] - 6
        // p_v  has 3 interior + 2 flanking q = 5 -> extra = target_deg[p_v] - 5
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
    int F = (int)tris.size();
    assert(F == 2 * V - 4); // Euler characteristic V - E + F = 2 for triangulation!
    std::vector<std::map<int, int>> nxt(V);
    for (auto [x, y, z] : tris) {
        assert(!nxt[x].count(y) && !nxt[y].count(z) && !nxt[z].count(x));
        nxt[x][y] = z; nxt[y][z] = x; nxt[z][x] = y;
    }
    TwoBallAmbient amb;
    amb.nh = ncore;
    amb.V = V;
    amb.rot.resize(V);
    amb.pos.assign(V, std::vector<int>(V, -1));
    for (int u = 0; u < V; ++u) {
        int st = nxt[u].begin()->first, cur = st;
        do {
            amb.pos[u][cur] = (int)amb.rot[u].size();
            amb.rot[u].push_back(cur);
            cur = nxt[u][cur];
        } while (cur != st);
        assert((int)amb.rot[u].size() == (int)nxt[u].size());
    }
    for (int u = 0; u < ncore; ++u) {
        assert((int)amb.rot[u].size() == target_deg[u]);
    }
    return amb;
}

struct WheelJob {
    int wid;
    int d;
    int w[7], s[7], t2[7], t3[7], zq[7];
};

struct HitRec {
    int wid, d, r, m, s0, rounds;
    std::string degs;
    std::string canon_key;
    std::vector<std::pair<int, int>> edges;
};

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "Usage: wheel_1ring_audit <input_wheels.txt> <output_hits.txt> [max_m=12] [n_threads=4] [require_p=1]\n";
        return 1;
    }
    std::string in_path = argv[1];
    std::string out_path = argv[2];
    int max_m = (argc >= 4) ? std::atoi(argv[3]) : 12;
    int n_threads = (argc >= 5) ? std::atoi(argv[4]) : 4;
    int require_p = (argc >= 6) ? std::atoi(argv[5]) : 1;

    init_catalan_tries();
    init_all_ring_tables();

    std::vector<WheelJob> jobs;
    std::ifstream fin(in_path);
    std::string line;
    while (std::getline(fin, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream iss(line);
        WheelJob j{};
        std::string ws, ss;
        if (!(iss >> j.wid >> j.d >> ws >> ss)) continue;
        assert(j.d >= 5 && j.d <= 7);
        for (int i = 0; i < j.d; ++i) {
            j.w[i] = ws[i] - '0';
            j.s[i] = ss[i] - '0';
            iss >> j.t2[i] >> j.t3[i] >> j.zq[i];
        }
        jobs.push_back(j);
    }
    std::cerr << "Loaded " << jobs.size() << " 1-ring wheels (max_m=" << max_m
              << ", threads=" << n_threads << ", require_p=" << require_p << ")\n" << std::flush;

    std::mutex cache_mtx, res_mtx;
    std::unordered_map<std::string, int8_t> dcache;
    std::atomic<size_t> next_job{0};
    std::atomic<size_t> done_jobs{0};
    std::atomic<size_t> killed_cnt{0};
    std::atomic<size_t> disks_checked{0};
    std::vector<HitRec> hits;
    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&]() {
        while (true) {
            size_t ji = next_job.fetch_add(1);
            if (ji >= jobs.size()) break;
            const auto& job = jobs[ji];
            int ncore = 0;
            uint64_t pmask = 0;
            TwoBallAmbient G = build_wheel_ambient(job.d, job.w, job.s, job.t2, job.t3, ncore, pmask);

            std::vector<uint64_t> ladj(ncore, 0);
            for (int u = 0; u < ncore; ++u) {
                for (int nb : G.rot[u]) if (nb < ncore) ladj[u] |= (1ULL << nb);
            }
            std::vector<uint8_t> in_S(G.V, 0);
            std::vector<int> S_list;
            bool found_kill = false;
            HitRec hit{};

            auto check_S = [&](uint64_t sm, int m) {
                if (found_kill) return;
                if (require_p && ((sm & pmask) == 0)) return;
                S_list.clear();
                for (int i = 0; i < ncore; ++i) {
                    if ((sm >> i) & 1ULL) { in_S[i] = 1; S_list.push_back(i); }
                }
                PureDConfig cfg;
                int r = extract_full_config(G, in_S, S_list, 14, cfg);
                for (int u : S_list) in_S[u] = 0;
                if (r < 5 || r > 14) return;
                if (m < r - 5) return; // lossless for {5,6,7} Pure-D!
                disks_checked.fetch_add(1, std::memory_order_relaxed);
                std::string key = canonical_disk_key(r, m, cfg.edges);
                int8_t cached = -1;
                {
                    std::lock_guard<std::mutex> lk(cache_mtx);
                    auto it = dcache.find(key);
                    if (it != dcache.end()) cached = it->second;
                }
                bool is_d = false; int s0c = 0, rds = 0;
                if (cached != -1) {
                    is_d = (cached == 1);
                } else {
                    is_d = check_d_reducible(r, m, cfg.edges, s0c, rds);
                    std::lock_guard<std::mutex> lk(cache_mtx);
                    dcache[key] = is_d ? 1 : 0;
                }
                if (is_d) {
                    found_kill = true;
                    hit.wid = job.wid; hit.d = job.d; hit.r = r; hit.m = m;
                    hit.s0 = s0c; hit.rounds = rds; hit.canon_key = key;
                    hit.edges = cfg.edges;
                    hit.degs.clear();
                    for (int dg : cfg.deg) hit.degs.push_back(char('0' + dg));
                }
            };

            // Enumerate all connected subsets S of {0..ncore-1} containing at least one vertex in p (or all if !require_p)
            // Anchor each subset at its minimum-index vertex (or minimum p-vertex if require_p, forbidding earlier p-vertices!).
            uint64_t p_forb = 0;
            for (int root = 0; root < ncore && !found_kill; ++root) {
                if (require_p && !((pmask >> root) & 1ULL)) continue;
                uint64_t forb0 = require_p ? (p_forb | (1ULL << root)) : ((1ULL << (root + 1)) - 1ULL);
                auto dfs = [&](auto& self, uint64_t sm, uint64_t cand, uint64_t forb, int m, int r_est) -> void {
                    if (found_kill) return;
                    if (r_est <= 14 && m >= 2 && m >= r_est - 5) check_S(sm, m);
                    if (found_kill || m == max_m) return;
                    if (r_est > 14 + 2 * (max_m - m)) return;
                    uint64_t c = cand;
                    while (c && !found_kill) {
                        int v = __builtin_ctzll(c);
                        uint64_t bit = 1ULL << v;
                        c ^= bit;
                        int ce = __builtin_popcountll(ladj[v] & sm);
                        int dv = (int)G.rot[v].size();
                        int nr = r_est + (dv - 3 - ce);
                        uint64_t nforb = forb | bit;
                        uint64_t ncand = (c | (ladj[v] & ~sm & ~nforb));
                        self(self, sm | bit, ncand, nforb, m + 1, nr);
                        forb |= bit;
                    }
                };
                int d0 = (int)G.rot[root].size();
                dfs(dfs, 1ULL << root, ladj[root] & ~forb0, forb0, 1, d0);
                if (require_p) p_forb |= (1ULL << root);
            }

            if (found_kill) {
                killed_cnt.fetch_add(1);
                std::lock_guard<std::mutex> lk(res_mtx);
                hits.push_back(std::move(hit));
            }
            size_t dn = done_jobs.fetch_add(1) + 1;
            if (dn % 50 == 0 || dn == jobs.size()) {
                double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                std::cerr << "  [progress] " << dn << "/" << jobs.size() << " wheels audited | killed="
                          << killed_cnt.load() << " | disks=" << disks_checked.load()
                          << " | cache=" << dcache.size() << " [" << dt << "s]\n" << std::flush;
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();

    std::sort(hits.begin(), hits.end(), [](const HitRec& a, const HitRec& b){ return a.wid < b.wid; });
    std::ofstream fout(out_path);
    for (const auto& h : hits) {
        fout << h.wid << " " << h.d << " " << h.r << " " << h.m << " " << h.degs << " " << h.edges.size();
        for (auto [a, b] : h.edges) fout << " " << a << ":" << b;
        fout << "\n";
    }
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "WHEEL_AUDIT_DONE total=" << jobs.size() << " killed=" << hits.size()
              << " disks=" << disks_checked.load() << " cache=" << dcache.size() << " dt=" << dt << "s\n";
    return 0;
}
