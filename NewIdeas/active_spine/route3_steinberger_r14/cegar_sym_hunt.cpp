// Engine B + CEGAR: Symmetric Quotient Flip-SA with Live In-Process r<=14 Pure-D Banning!
// Whenever a symmetric I6C {5,6,7} sphere reaches 0 dead 2-balls and 0 hex_m10:
//   1. Exhaustively audits EVERY unique 2-ball of T against exact 3-cone D-reducibility (r <= 14) in 0+w+s!
//   2. Any 2-ball killed by a missing r<=14 Pure-D config is IMMEDIATELY banned in alive_tab & logged!
//   3. If ALL 2-balls of T survive exhaustive r<=14 0+w+s checking -> SAVES T as TRUE_2BALL_CLEAN_*.tri!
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
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

// ============================================================================
// EXACT 3-CONE D-REDUCIBILITY CHECKER (633/633 RSST & Textbook Python Verified)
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

static bool check_d_reducible(int r, int m, const std::vector<std::pair<int, int>>& edges) {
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
    int rem = 0;
    for (int idx = 0; idx < T.pow3; ++idx) if (!s0[idx] && T.valid[idx]) { U[idx] = 1; rem++; }
    std::vector<int> bit_idx(16384);
    alignas(64) uint64_t stack_buf[8][256], surv[256];
    while (rem > 0) {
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

// Global 2-ball survival tables + CEGAR banning mutex + global D-reducibility cache!
static std::vector<uint8_t> alive_tab[8];
static std::vector<uint8_t> dist_tab[8];
static std::vector<uint8_t> verified_clean_tab[8]; // 1 = exhaustively verified clean in 0+w+s (r<=14)!
static const int POW3_14[15] = {
    1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441, 1594323, 4782969
};
static std::mutex g_cegar_mtx;
static std::unordered_map<std::string, int8_t> g_d_cache;
static std::atomic<int> g_total_banned{0};
static std::atomic<int> g_clean_spheres{0};

static void mark_2ball_status(int d, const int w[7], const int s[7], uint8_t al, uint8_t dt, uint8_t cl) {
    for (int r = 0; r < d; ++r) {
        int idx1 = 0, idx2 = 0;
        for (int i = 0; i < d; ++i) {
            idx1 = idx1 * 3 + (w[(i + r) % d] - 5);
            idx2 = idx2 * 3 + (w[(r - i + d) % d] - 5);
        }
        for (int i = 0; i < d; ++i) {
            idx1 = idx1 * 3 + (s[(i + r) % d] - 5);
            idx2 = idx2 * 3 + (s[(r - i - 1 + 2 * d) % d] - 5);
        }
        alive_tab[d][idx1] = al; alive_tab[d][idx2] = al;
        dist_tab[d][idx1] = dt; dist_tab[d][idx2] = dt;
        verified_clean_tab[d][idx1] = cl; verified_clean_tab[d][idx2] = cl;
    }
}

static void load_tables(const std::string& wheel_path, const std::string& true_d5_path) {
    for (int d : {5, 6, 7}) {
        alive_tab[d].assign(POW3_14[2 * d], 0);
        dist_tab[d].assign(POW3_14[2 * d], 3);
        verified_clean_tab[d].assign(POW3_14[2 * d], 0);
    }
    bool has_true_d5 = false;
    std::set<std::tuple<int, std::string, std::string>> d5_allow;
    if (!true_d5_path.empty()) {
        std::ifstream f5(true_d5_path);
        if (f5) {
            int d; std::string ws, ss;
            while (f5 >> d >> ws >> ss) if (d == 5) d5_allow.insert({d, ws, ss});
            if (!d5_allow.empty()) has_true_d5 = true;
        }
    }
    std::ifstream fin(wheel_path);
    assert(fin);
    int d; std::string ws, ss; int kept[8] = {0};
    while (fin >> d >> ws >> ss) {
        if (d < 5 || d > 7) continue;
        if (d == 5 && has_true_d5 && !d5_allow.count({d, ws, ss})) continue;
        int w[7], s[7];
        for (int i = 0; i < d; ++i) { w[i] = ws[i] - '0'; s[i] = ss[i] - '0'; }
        mark_2ball_status(d, w, s, 1, 0, (d == 5 && has_true_d5) ? 1 : 0);
        kept[d]++;
    }
    for (int d : {5, 6, 7}) {
        int N = POW3_14[2 * d], len = 2 * d;
        for (int step = 0; step < 2; ++step) {
            for (int idx = 0; idx < N; ++idx) {
                if (dist_tab[d][idx] != step) continue;
                int x = idx;
                for (int p = 0; p < len; ++p) {
                    int dig = x % 3; x /= 3; int pw = POW3_14[p];
                    if (dig > 0 && dist_tab[d][idx - pw] > step + 1) dist_tab[d][idx - pw] = step + 1;
                    if (dig < 2 && dist_tab[d][idx + pw] > step + 1) dist_tab[d][idx + pw] = step + 1;
                }
            }
        }
    }
    std::cout << "Loaded tables: d5=" << kept[5] << (has_true_d5 ? " (EXHAUSTIVE TRUE ALIVE!)" : "")
              << ", d6=" << kept[6] << ", d7=" << kept[7] << "\n" << std::flush;
}

// Quick ambient 2-ball audit on (d, w, s): returns true if ALIVE (no r<=14 Pure-D in 0+w+s), false if KILLED!
static bool audit_single_2ball_0ws(int d, const int w[7], const int s[7], int& kill_r, int& kill_m) {
    // Check if already verified clean!
    int idx0 = 0;
    for (int i = 0; i < d; ++i) idx0 = idx0 * 3 + (w[i] - 5);
    for (int i = 0; i < d; ++i) idx0 = idx0 * 3 + (s[i] - 5);
    if (verified_clean_tab[d][idx0]) return true;
    if (!alive_tab[d][idx0]) { kill_r = -1; kill_m = -1; return false; }

    // Build ambient 2-ball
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
    std::vector<std::vector<int>> rot(V), pos(V, std::vector<int>(V, -1));
    for (int u = 0; u < V; ++u) {
        int st = nxt[u].begin()->first, cur = st;
        do { pos[u][cur] = (int)rot[u].size(); rot[u].push_back(cur); cur = nxt[u][cur]; } while (cur != st);
    }

    uint32_t adj_nh[16] = {0};
    for (int u = 0; u < nh; ++u) for (int v : rot[u]) if (v < nh) adj_nh[u] |= (1u << v);
    struct Cand { int r, m; std::string key; std::vector<std::pair<int, int>> edges; };
    std::vector<Cand> cands; std::unordered_set<std::string> lseen;
    std::vector<uint8_t> in_S(V, 0); std::vector<int> S_list;
    for (int mask = 3; mask < (1 << nh); ++mask) {
        int m = __builtin_popcount(mask); if (m < 2 || m > 13) continue;
        int start = __builtin_ctz(mask); uint32_t reach = 1u << start, q = reach;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nn = adj_nh[u] & uint32_t(mask) & ~reach; reach |= nn; q |= nn; }
        if (reach != uint32_t(mask)) continue;
        S_list.clear();
        for (int u = 0; u < nh; ++u) { if (mask & (1 << u)) { in_S[u] = 1; S_list.push_back(u); } else in_S[u] = 0; }
        int bnd_cnt = 0, sx = -1, sy = -1; bool ch = false;
        for (int u : S_list) {
            int du = (int)rot[u].size();
            for (int i = 0; i < du; ++i) {
                int a = rot[u][i], b = rot[u][(i + 1) % du];
                if (!in_S[a] && !in_S[b]) {
                    if (in_S[rot[a][(pos[a][b] + (int)rot[a].size() - 1) % rot[a].size()]]) { ch = true; break; }
                    bnd_cnt++; if (sx == -1) { sx = a; sy = b; }
                }
            }
            if (ch) break;
        }
        if (ch || bnd_cnt < 5 || bnd_cnt > 14) continue;
        bool isl = false;
        for (int u : S_list) for (int p : rot[u]) if (!in_S[p]) {
            bool ho = false; for (int q2 : rot[p]) if (!in_S[q2]) { ho = true; break; }
            if (!ho) { isl = true; break; }
        }
        if (isl) continue;
        std::unordered_map<int, int> si; for (int i = 0; i < m; ++i) si[S_list[i]] = i;
        std::vector<std::vector<int>> rsp; int cx = sx, cy = sy, stp = 0; bool bad = false;
        do {
            stp++; if (stp > bnd_cnt + 2) { bad = true; break; }
            int dy = (int)rot[cy].size(), idx = pos[cy][cx]; std::vector<int> sp; int nz = -1;
            for (int k = 1; k < dy; ++k) {
                int ww = rot[cy][(idx + dy - k) % dy];
                if (in_S[ww]) sp.push_back(si[ww]); else { nz = ww; break; }
            }
            if (nz == -1 || sp.empty()) { bad = true; break; }
            rsp.push_back(std::move(sp)); cx = cy; cy = nz;
        } while (!(cx == sx && cy == sy));
        if (bad || stp != bnd_cnt) continue;
        int r = stp; std::set<std::pair<int, int>> ed;
        for (int i = 0; i < m; ++i) for (int v : rot[S_list[i]]) if (in_S[v] && i < si[v]) ed.insert({r + i, r + si[v]});
        for (int i = 0; i < r; ++i) for (int j : rsp[i]) ed.insert({i, r + j});
        if ((int)ed.size() + r != 2 * r + 3 * m - 3) continue;
        std::vector<std::pair<int, int>> ev(ed.begin(), ed.end());
        std::string key = canonical_disk_key(r, m, ev);
        if (lseen.insert(key).second) cands.push_back({r, m, std::move(key), std::move(ev)});
    }
    std::sort(cands.begin(), cands.end(), [](const Cand& a, const Cand& b) {
        if (a.r != b.r) return a.r < b.r;
        return a.m > b.m;
    });

    for (const auto& c : cands) {
        int8_t cached = -1;
        {
            std::lock_guard<std::mutex> lk(g_cegar_mtx);
            auto it = g_d_cache.find(c.key);
            if (it != g_d_cache.end()) cached = it->second;
        }
        bool is_d = (cached == 1);
        if (cached == -1) {
            is_d = check_d_reducible(c.r, c.m, c.edges);
            std::lock_guard<std::mutex> lk(g_cegar_mtx);
            g_d_cache[c.key] = is_d ? 1 : 0;
        }
        if (is_d) {
            kill_r = c.r; kill_m = c.m;
            std::lock_guard<std::mutex> lk(g_cegar_mtx);
            if (alive_tab[d][idx0]) {
                mark_2ball_status(d, w, s, 0, 1, 0);
                g_total_banned++;
            }
            return false;
        }
    }
    std::lock_guard<std::mutex> lk(g_cegar_mtx);
    mark_2ball_status(d, w, s, 1, 0, 1);
    return true;
}

// TriSurface + Goldberg generator (reused from hunt_sym_and_control.cpp)
struct TriSurface {
    int V; std::vector<std::vector<int>> rot;
    inline int find_pos(int u, int v) const {
        const auto& r = rot[u]; for (int i = 0; i < (int)r.size(); ++i) if (r[i] == v) return i; return -1;
    }
    inline bool has_edge(int u, int v) const { return find_pos(u, v) != -1; }
    inline int vertex_penalty(int u) const {
        int d = (int)rot[u].size();
        if (d < 5 || d > 7) return 15 + 10 * std::abs(d - 6);
        int idx = 0; bool all6 = (d == 6);
        for (int i = 0; i < d; ++i) {
            int dv = (int)rot[rot[u][i]].size(); if (dv < 5 || dv > 7) return 6;
            if (dv != 6) all6 = false; idx = idx * 3 + (dv - 5);
        }
        for (int i = 0; i < d; ++i) {
            int v = rot[u][i], iv = find_pos(v, u), dv = (int)rot[v].size();
            int dq = (int)rot[rot[v][(iv + dv - 2) % dv]].size(); if (dq < 5 || dq > 7) return 6;
            idx = idx * 3 + (dq - 5);
        }
        int pen = dist_tab[d][idx];
        if (pen == 0 && all6) {
            for (int v : rot[u]) {
                bool v6 = true; for (int nb : rot[v]) if (rot[nb].size() != 6) { v6 = false; break; }
                if (v6) return 1;
            }
        }
        return pen;
    }
    inline bool is_alive(int u) const {
        int d = (int)rot[u].size(); if (d < 5 || d > 7) return false;
        int idx = 0;
        for (int i = 0; i < d; ++i) { int dv = (int)rot[rot[u][i]].size(); if (dv < 5 || dv > 7) return false; idx = idx * 3 + (dv - 5); }
        for (int i = 0; i < d; ++i) {
            int v = rot[u][i], iv = find_pos(v, u), dv = (int)rot[v].size();
            int dq = (int)rot[rot[v][(iv + dv - 2) % dv]].size(); if (dq < 5 || dq > 7) return false;
            idx = idx * 3 + (dq - 5);
        }
        return alive_tab[d][idx] != 0;
    }
    void get_2ball(int u, int& d, int w[7], int s[7]) const {
        d = (int)rot[u].size();
        for (int i = 0; i < d; ++i) {
            int v = rot[u][i]; w[i] = (int)rot[v].size();
            int iv = find_pos(v, u), dv = (int)rot[v].size();
            s[i] = (int)rot[rot[v][(iv + dv - 2) % dv]].size();
        }
    }
    bool can_flip(int u, int v, int min_d, int max_d, int& wL, int& wR) const {
        int du = (int)rot[u].size(), dv = (int)rot[v].size();
        if (du - 1 < min_d || dv - 1 < min_d) return false;
        int iu = find_pos(u, v); if (iu == -1) return false;
        wL = rot[u][(iu + 1) % du]; wR = rot[u][(iu + du - 1) % du];
        if (wL == wR || (int)rot[wL].size() + 1 > max_d || (int)rot[wR].size() + 1 > max_d || has_edge(wL, wR)) return false;
        return true;
    }
    void do_flip(int u, int v, int wL, int wR) {
        rot[u].erase(rot[u].begin() + find_pos(u, v));
        rot[v].erase(rot[v].begin() + find_pos(v, u));
        rot[wL].insert(rot[wL].begin() + find_pos(wL, u) + 1, wR);
        rot[wR].insert(rot[wR].begin() + find_pos(wR, v) + 1, wL);
    }
    int count_hex_m10() const {
        int hits = 0;
        for (int u = 0; u < V; ++u) {
            if (rot[u].size() != 6) continue;
            bool u6 = true; for (int nb : rot[u]) if (rot[nb].size() != 6) { u6 = false; break; }
            if (!u6) continue;
            for (int v : rot[u]) if (v > u) {
                bool v6 = true; for (int nb : rot[v]) if (rot[nb].size() != 6) { v6 = false; break; }
                if (v6) hits++;
            }
        }
        return hits;
    }
    int count_non_i6c_cuts() const {
        std::vector<std::vector<int>> adj(V);
        for (int u = 0; u < V; ++u) { adj[u] = rot[u]; std::sort(adj[u].begin(), adj[u].end()); }
        auto is_adj = [&](int a, int b) { return std::binary_search(adj[a].begin(), adj[a].end(), b); };
        std::set<std::array<int, 3>> faces;
        for (int u = 0; u < V; ++u) for (int i = 0; i < (int)rot[u].size(); ++i) {
            std::array<int, 3> t = {u, rot[u][i], rot[u][(i + 1) % rot[u].size()]}; std::sort(t.begin(), t.end()); faces.insert(t);
        }
        int bad = 0;
        for (int u = 0; u < V; ++u) for (int v : adj[u]) if (v > u) for (int w : adj[v]) if (w > v && is_adj(u, w) && !faces.count({u, v, w})) bad++;
        if (bad) return bad;
        for (int u = 0; u < V; ++u) for (int w = u + 1; w < V; ++w) if (!is_adj(u, w)) {
            std::vector<int> cn; for (int a : adj[u]) if (is_adj(a, w)) cn.push_back(a);
            for (size_t i = 0; i < cn.size(); ++i) for (size_t j = i + 1; j < cn.size(); ++j) if (!is_adj(cn[i], cn[j])) bad++;
        }
        if (bad) return bad;
        std::set<std::array<int, 5>> tr5;
        for (int u = 0; u < V; ++u) if (rot[u].size() == 5) { std::array<int, 5> r; for (int i = 0; i < 5; ++i) r[i] = rot[u][i]; std::sort(r.begin(), r.end()); tr5.insert(r); }
        for (int u0 = 0; u0 < V; ++u0) for (int u1 : adj[u0]) if (u1 > u0)
            for (int u4 : adj[u0]) if (u4 > u1 && !is_adj(u1, u4))
                for (int u2 : adj[u1]) if (u2 > u0 && u2 != u4 && !is_adj(u0, u2) && !is_adj(u4, u2))
                    for (int u3 : adj[u2]) if (u3 > u0 && u3 != u1 && u3 != u4 && is_adj(u3, u4) && !is_adj(u0, u3) && !is_adj(u1, u3)) {
                        std::array<int, 5> c = {u0, u1, u2, u3, u4}; std::sort(c.begin(), c.end());
                        if (!tr5.count(c)) bad++;
                    }
        return bad;
    }
    void save(const std::string& path) const {
        std::ofstream fout(path); fout << V << "\n";
        for (int u = 0; u < V; ++u) { fout << rot[u].size(); for (int v : rot[u]) fout << " " << v; fout << "\n"; }
    }
};

struct GoldbergWithGroup { TriSurface T; std::vector<std::vector<int>> perms_I; };
static GoldbergWithGroup make_goldberg_general(int a, int b) {
    std::vector<std::vector<int>> ico_rot = {
        {1,2,3,4,5},{0,5,10,6,2},{0,1,6,7,3},{0,2,7,8,4},{0,3,8,9,5},{0,4,9,10,1},
        {1,10,11,7,2},{2,6,11,8,3},{3,7,11,9,4},{4,8,11,10,5},{5,9,11,6,1},{6,10,9,8,7}
    };
    std::vector<std::array<int, 3>> faces; std::map<std::pair<int, int>, std::pair<int, int>> dart_face;
    for (int u = 0; u < 12; ++u) for (int i = 0; i < 5; ++i) {
        int v = ico_rot[u][i], w = ico_rot[u][(i + 1) % 5];
        if (u < v && u < w) {
            int fid = (int)faces.size(); faces.push_back({u, v, w});
            dart_face[{u, v}] = {fid, 0}; dart_face[{v, w}] = {fid, 1}; dart_face[{w, u}] = {fid, 2};
        }
    }
    std::vector<std::array<int, 12>> ico_aut_v;
    for (int u0 = 0; u0 < 12; ++u0) for (int i0 = 0; i0 < 5; ++i0) {
        int v0 = ico_rot[u0][i0]; std::array<int, 12> mp; mp.fill(-1); mp[0] = u0; mp[1] = v0;
        std::vector<std::pair<int, int>> q = {{0, 1}};
        for (size_t qi = 0; qi < q.size(); ++qi) {
            auto [x, y] = q[qi]; int mx = mp[x], my = mp[y], ix = 0, imx = 0;
            while (ico_rot[x][ix] != y) ix++; while (ico_rot[mx][imx] != my) imx++;
            for (int k = 1; k < 5; ++k) {
                int nx = ico_rot[x][(ix + k) % 5], nmx = ico_rot[mx][(imx + k) % 5];
                if (mp[nx] == -1) { mp[nx] = nmx; q.push_back({nx, x}); }
            }
        }
        ico_aut_v.push_back(mp);
    }
    int Tnorm = a * a + a * b + b * b;
    auto rot120 = [&](int x, int y) -> std::pair<int, int> { return {a - x - y, b + x}; };
    auto rot240 = [&](int x, int y) -> std::pair<int, int> { auto p = rot120(x, y); return rot120(p.first, p.second); };
    auto bary = [&](int x, int y) -> std::array<int, 3> {
        int u = x * (a + b) + y * b, v = -x * b + y * a; return {Tnorm - u - v, u, v};
    };
    auto step_across = [&](int fid, int x, int y) -> std::tuple<int, int, int> {
        for (int g = 0; g < 10; ++g) {
            auto bw = bary(x, y);
            if (bw[0] >= 0 && bw[1] >= 0 && bw[2] >= 0) return {fid, x, y};
            int nk = (bw[1] < bw[0]) ? 1 : 0; if (bw[2] < bw[nk]) nk = 2;
            int e_idx = (nk + 1) % 3, rx = x, ry = y;
            if (e_idx == 1) std::tie(rx, ry) = rot240(x, y); else if (e_idx == 2) std::tie(rx, ry) = rot120(x, y);
            int fx = a - rx, fy = b - ry;
            auto [nfid, ne] = dart_face.at({faces[fid][(e_idx + 1) % 3], faces[fid][e_idx]});
            int nx = fx, ny = fy;
            if (ne == 1) std::tie(nx, ny) = rot120(fx, fy); else if (ne == 2) std::tie(nx, ny) = rot240(fx, fy);
            fid = nfid; x = nx; y = ny;
        }
        assert(false); return {-1, 0, 0};
    };
    using VKey = std::vector<std::pair<int, int>>;
    auto get_vk = [&](int fid, int x, int y) -> VKey {
        auto bw = bary(x, y); VKey k;
        for (int i = 0; i < 3; ++i) if (bw[i] > 0) k.push_back({faces[fid][i], bw[i]});
        std::sort(k.begin(), k.end()); return k;
    };
    std::map<VKey, int> v2i; std::vector<VKey> i2v; std::vector<std::tuple<int, int, int>> i2r;
    for (int fid = 0; fid < 20; ++fid) for (int x = -b; x <= a; ++x) for (int y = 0; y <= a + b; ++y) {
        auto bw = bary(x, y);
        if (bw[0] >= 0 && bw[1] >= 0 && bw[2] >= 0) {
            VKey vk = get_vk(fid, x, y);
            if (!v2i.count(vk)) { v2i[vk] = (int)i2v.size(); i2v.push_back(vk); i2r.push_back({fid, x, y}); }
        }
    }
    int V = (int)i2v.size();
    const int DX[6] = {1, 0, -1, -1, 0, 1}, DY[6] = {0, 1, 1, 0, -1, -1};
    TriSurface TS; TS.V = V; TS.rot.resize(V);
    std::vector<std::map<int, int>> next_nb(V);
    for (int id = 0; id < V; ++id) {
        if (i2v[id].size() == 1) continue;
        auto [fid, x, y] = i2r[id]; int nbs[6];
        for (int k = 0; k < 6; ++k) { auto [nf, nx, ny] = step_across(fid, x + DX[k], y + DY[k]); nbs[k] = v2i.at(get_vk(nf, nx, ny)); }
        for (int k = 0; k < 6; ++k) { int v1 = nbs[k], v2 = nbs[(k + 1) % 6]; next_nb[id][v1] = v2; next_nb[v1][v2] = id; next_nb[v2][id] = v1; }
    }
    for (int u = 0; u < V; ++u) {
        int st = next_nb[u].begin()->first, cur = st;
        do { TS.rot[u].push_back(cur); cur = next_nb[u][cur]; } while (cur != st);
    }
    std::vector<std::vector<int>> perms_I;
    for (const auto& mp : ico_aut_v) {
        std::vector<int> perm(V);
        for (int id = 0; id < V; ++id) {
            VKey vk2; for (auto [iv, w] : i2v[id]) vk2.push_back({mp[iv], w});
            std::sort(vk2.begin(), vk2.end()); perm[id] = v2i.at(vk2);
        }
        perms_I.push_back(std::move(perm));
    }
    return {TS, perms_I};
}

static std::vector<std::vector<int>> get_subgroup(const std::vector<std::vector<int>>& I60, const std::string& sub) {
    if (sub == "I") return I60;
    int V = (int)I60[0].size();
    auto comp = [&](const std::vector<int>& p, const std::vector<int>& q) {
        std::vector<int> r(V); for (int i = 0; i < V; ++i) r[i] = p[q[i]]; return r;
    };
    if (sub == "C5") {
        std::vector<std::vector<int>> G; for (const auto& p : I60) if (p[0] == 0) G.push_back(p); return G;
    }
    auto ord_of = [&](const std::vector<int>& p) {
        std::vector<int> c = p;
        for (int k = 1; k <= 6; ++k) {
            bool id = true; for (int i = 0; i < V; ++i) if (c[i] != i) { id = false; break; }
            if (id) return k; c = comp(c, p);
        }
        return 0;
    };
    std::vector<int> o2, o3;
    for (int i = 0; i < 60; ++i) { int o = ord_of(I60[i]); if (o == 2) o2.push_back(i); else if (o == 3) o3.push_back(i); }
    for (int i2 : o2) for (int i3 : o3) {
        std::set<std::vector<int>> grp = {I60[i2], I60[i3]};
        while (true) {
            std::vector<std::vector<int>> add;
            for (const auto& a : grp) for (const auto& b : grp) { auto c = comp(a, b); if (!grp.count(c)) add.push_back(c); }
            if (add.empty()) break; for (auto& c : add) grp.insert(std::move(c)); if (grp.size() > 12) break;
        }
        if (grp.size() == 12) return std::vector<std::vector<int>>(grp.begin(), grp.end());
    }
    assert(false); return I60;
}

static void run_cegar_sym(TriSurface T, const std::vector<std::vector<int>>& G, const std::string& label, int seed, double max_secs, const std::string& out_dir) {
    std::mt19937_64 rng(seed);
    int V = T.V;
    std::vector<int> orb_id(V, -1), orb_rep, orb_sz;
    for (int u = 0; u < V; ++u) {
        if (orb_id[u] != -1) continue;
        int oid = (int)orb_rep.size(); orb_rep.push_back(u); int sz = 0;
        for (const auto& g : G) if (orb_id[g[u]] == -1) { orb_id[g[u]] = oid; sz++; }
        orb_sz.push_back(sz);
    }
    int n_orbs = (int)orb_rep.size();
    auto eval_all = [&](const TriSurface& S, int& dead_o, int& dead_v, int& sum_p) {
        dead_o = 0; dead_v = 0; sum_p = 0;
        for (int o = 0; o < n_orbs; ++o) {
            int u = orb_rep[o];
            sum_p += S.vertex_penalty(u);
            if (!S.is_alive(u)) { dead_o++; dead_v += orb_sz[o]; }
        }
    };

    int dead_o, dead_v, sum_p; eval_all(T, dead_o, dead_v, sum_p);
    int cur_E = dead_o * 6 + sum_p * 2;
    int best_dead_v = dead_v, cegar_hits = 0;
    auto t0 = std::chrono::steady_clock::now();
    long long iters = 0;
    std::vector<std::array<int, 4>> flipped; flipped.reserve(G.size());

    while (true) {
        iters++;
        if ((iters & 255) == 0 && std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_secs) break;
        double prog = std::min(1.0, std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() / max_secs);
        double cyc = std::fmod(prog * 5.0, 1.0);
        double temp = 14.0 * std::pow(0.15 / 14.0, cyc);

        int o = rng() % n_orbs;
        if ((rng() % 100) < 60 && dead_o > 0) {
            for (int tr = 0; tr < 15; ++tr) { int c = rng() % n_orbs; if (!T.is_alive(orb_rep[c])) { o = c; break; } }
        }
        int u0 = orb_rep[o], v0 = T.rot[u0][rng() % T.rot[u0].size()];
        std::set<std::pair<int, int>> e_orb;
        for (const auto& g : G) { int a = g[u0], b = g[v0]; e_orb.insert({std::min(a, b), std::max(a, b)}); }
        flipped.clear(); bool ok = true; std::set<std::pair<int, int>> nd;
        auto ne = [](int x, int y) { return std::make_pair(std::min(x, y), std::max(x, y)); };
        for (auto [a, b] : e_orb) {
            int wL, wR;
            if (!T.can_flip(a, b, 4, 8, wL, wR)) { ok = false; break; }
            if (e_orb.count(ne(a, wL)) || e_orb.count(ne(b, wL)) || e_orb.count(ne(a, wR)) || e_orb.count(ne(b, wR))) { ok = false; break; }
            if (!nd.insert(ne(wL, wR)).second) { ok = false; break; }
            flipped.push_back({a, b, wL, wR});
        }
        if (!ok) continue;
        bool dok = true; int app = 0;
        for (auto [a, b, wL, wR] : flipped) {
            T.do_flip(a, b, wL, wR); app++;
            if (T.rot[a].size() < 4 || T.rot[b].size() < 4 || T.rot[wL].size() > 8 || T.rot[wR].size() > 8) { dok = false; break; }
        }
        if (!dok) { for (int i = app - 1; i >= 0; --i) { auto [a, b, wL, wR] = flipped[i]; T.do_flip(wL, wR, b, a); } continue; }

        int ndo, ndv, nsp; eval_all(T, ndo, ndv, nsp);
        int new_E = ndo * 6 + nsp * 2, dE = new_E - cur_E;
        if (dE <= 0 || std::uniform_real_distribution<double>(0.0, 1.0)(rng) < std::exp(-double(dE) / temp)) {
            dead_o = ndo; dead_v = ndv; sum_p = nsp; cur_E = new_E;
            if (dead_v < best_dead_v) best_dead_v = dead_v;
            if (dead_v == 0 && T.count_hex_m10() == 0 && T.count_non_i6c_cuts() == 0) {
                cegar_hits++;
                // LIVE CEGAR AUDIT of ALL orbit 2-balls!
                int killed_orbs = 0;
                for (int oo = 0; oo < n_orbs; ++oo) {
                    int d, w[7], s[7], kr = 0, km = 0;
                    T.get_2ball(orb_rep[oo], d, w, s);
                    if (!audit_single_2ball_0ws(d, w, s, kr, km)) {
                        killed_orbs++;
                    }
                }
                if (killed_orbs == 0) {
                    int cs = g_clean_spheres.fetch_add(1) + 1;
                    std::string fn = out_dir + "/TRUE_2BALL_CLEAN_" + label + "_" + std::to_string(cs) + ".tri";
                    T.save(fn);
                    static std::mutex pm; std::lock_guard<std::mutex> lk(pm);
                    std::cout << "  *** [TRUE 2-BALL CLEAN I6C SPHERE #" << cs << "!] " << label << " V=" << V
                              << " saved to " << fn << " ***\n" << std::flush;
                    return; // Got a clean sphere for this job!
                } else {
                    // Recompute energy after CEGAR banned those dead 2-balls!
                    eval_all(T, dead_o, dead_v, sum_p);
                    cur_E = dead_o * 6 + sum_p * 2;
                }
            }
        } else {
            for (int i = (int)flipped.size() - 1; i >= 0; --i) { auto [a, b, wL, wR] = flipped[i]; T.do_flip(wL, wR, b, a); }
        }
    }
    static std::mutex pm; std::lock_guard<std::mutex> lk(pm);
    std::cout << "[CEGAR " << label << "] V=" << V << " orbs=" << n_orbs << " iters=" << iters
              << " cegar_audits=" << cegar_hits << " total_banned_global=" << g_total_banned.load()
              << " best_dead_V=" << best_dead_v << "\n" << std::flush;
}

int main(int argc, char** argv) {
    init_catalan_tries();
    init_all_ring_tables();
    std::string out_dir = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14";
    std::string true_d5 = (argc >= 2) ? argv[1] : "";
    double secs = (argc >= 3) ? std::stod(argv[2]) : 18.0;
    load_tables(out_dir + "/wheel_ac_survivors.txt", true_d5);

    struct Job { int a, b; std::string sub; int seed; };
    std::vector<Job> jobs = {
        {3, 2, "T", 101}, {4, 1, "T", 102}, {5, 0, "T", 103}, {3, 3, "T", 104},
        {4, 2, "T", 105}, {5, 1, "T", 106}, {4, 0, "T", 107}, {4, 3, "T", 108},
        {3, 2, "I", 201}, {4, 1, "I", 202}, {5, 0, "I", 203}, {3, 3, "I", 204},
        {4, 2, "I", 205}, {5, 1, "I", 206}, {4, 3, "I", 207}, {5, 2, "I", 208},
        {6, 1, "I", 209}, {5, 3, "I", 210}, {6, 2, "I", 211}, {6, 3, "I", 212},
    };
    std::atomic<size_t> nj{0};
    std::vector<std::thread> ths;
    for (int t = 0; t < 4; ++t) {
        ths.emplace_back([&]() {
            while (true) {
                size_t i = nj.fetch_add(1); if (i >= jobs.size()) break;
                const auto& j = jobs[i];
                auto gw = make_goldberg_general(j.a, j.b);
                auto G = get_subgroup(gw.perms_I, j.sub);
                run_cegar_sym(gw.T, G, "G" + std::to_string(j.a) + "_" + std::to_string(j.b) + "_" + j.sub, j.seed, secs, out_dir);
            }
        });
    }
    for (auto& th : ths) th.join();
    std::cout << "=== CEGAR RUN DONE: clean_spheres=" << g_clean_spheres.load()
              << ", total_2balls_banned=" << g_total_banned.load() << " ===\n";
    return 0;
}
