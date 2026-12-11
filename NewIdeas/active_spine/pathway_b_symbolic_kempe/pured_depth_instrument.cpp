// Exact Kempe-round depth L(K) & cone instrumentation for the {5,6,7} r <= 14 Pure-D bank.
// Mathematically identical to route3_steinberger_r14/dred_exact.cpp (zero truncation, exact Catalan trie),
// accelerated via exact (mask_P, b) bitset layout, contiguous CidPos swap tables, and alive-list tracking.
// Uses at most 2 worker threads (default 2, configurable via argv[2]).
//
// Usage:
//   /tmp/pured_depth_instrument <bank_file.txt> [num_threads=2] [run_2cone=1] [run_1cone=0]
//
// Output (one TSV line per config, in input order):
//   cfg_id\tr\tm\tall_r\ts0\ts0_file\trounds_file\tL3\trem3\tdecay3\tfail3_1_2_3\tL2\trem2\tL1\trem1

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

struct TrieNode {
    int parent;
    uint16_t chord;
    bool is_leaf;
    int depth;
};

static std::vector<TrieNode> cat_trie[8];
static const int CATALAN[8] = {1, 1, 2, 5, 14, 42, 132, 429};

static void build_cat_trie_rec(int k, std::vector<std::pair<int, int>>& intervals, int parent_idx, int depth, std::vector<TrieNode>& nodes, int& leaves) {
    if (intervals.empty()) {
        assert(parent_idx >= 0);
        nodes[parent_idx].is_leaf = true;
        leaves++;
        return;
    }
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

static inline bool fold_bits(int nbits, uint16_t chord, const uint64_t* __restrict__ src, uint64_t* __restrict__ dst) {
    static const uint64_t M[6] = {
        0x5555555555555555ULL,
        0x3333333333333333ULL,
        0x0F0F0F0F0F0F0F0FULL,
        0x00FF00FF00FF00FFULL,
        0x0000FFFF0000FFFFULL,
        0x00000000FFFFFFFFULL
    };
    if (nbits <= 64) {
        uint64_t s = src[0];
        int p = __builtin_ctz(chord);
        int q = __builtin_ctz(chord ^ (1u << p));
        int sh_p = 1 << p;
        uint64_t mp = M[p];
        uint64_t x = ((s & mp) << sh_p) | ((s >> sh_p) & mp);
        int sh_q = 1 << q;
        uint64_t mq = M[q];
        x = ((x & mq) << sh_q) | ((x >> sh_q) & mq);
        uint64_t out = s & x;
        if (nbits < 64) out &= ((1ULL << nbits) - 1ULL);
        dst[0] = out;
        return out != 0;
    } else {
        int nwords = nbits >> 6;
        uint16_t hi_xor = chord >> 6;
        uint16_t lo_xor = chord & 63;
        uint64_t any = 0;
        if (lo_xor == 0) {
            for (int w = 0; w < nwords; ++w) {
                uint64_t v = src[w] & src[w ^ hi_xor];
                dst[w] = v;
                any |= v;
            }
        } else {
            int p = __builtin_ctz(lo_xor);
            uint16_t rem_lo = lo_xor ^ (1u << p);
            if (rem_lo == 0) {
                int sh = 1 << p;
                uint64_t mask = M[p];
                for (int w = 0; w < nwords; ++w) {
                    uint64_t x = src[w ^ hi_xor];
                    x = ((x & mask) << sh) | ((x >> sh) & mask);
                    uint64_t v = src[w] & x;
                    dst[w] = v;
                    any |= v;
                }
            } else {
                int q = __builtin_ctz(rem_lo);
                int sh_p = 1 << p, sh_q = 1 << q;
                uint64_t mp = M[p], mq = M[q];
                for (int w = 0; w < nwords; ++w) {
                    uint64_t x = src[w ^ hi_xor];
                    x = ((x & mp) << sh_p) | ((x >> sh_p) & mp);
                    x = ((x & mq) << sh_q) | ((x >> sh_q) & mq);
                    uint64_t v = src[w] & x;
                    dst[w] = v;
                    any |= v;
                }
            }
        }
        return any != 0;
    }
}

struct MaskBlock {
    uint16_t mask_P;
    uint8_t k;
    uint16_t nbits;
    uint16_t nwords;
    uint32_t word_off;
};

struct CidPos {
    uint32_t p0;  // (word << 6) | bit for cid
    uint32_t p12; // (word << 6) | bit for swap12[cid]
    uint32_t p13; // (word << 6) | bit for swap13[cid]
};

struct RingTables {
    int r = 0;
    int pow3 = 0;
    int all_r = 0;
    uint32_t total_words = 0;
    int k0_word_off = -1;
    std::vector<int> pow3_arr;
    std::vector<int> idx_to_cid;
    std::vector<int> swap12_cid;
    std::vector<int> swap13_cid;
    std::vector<int> swap23_cid;
    std::vector<CidPos> cpos;
    std::vector<MaskBlock> blocks;
};

static RingTables rtab[15];

static void init_all_ring_tables() {
    static const int s12[4] = {0, 2, 1, 3};
    static const int s13[4] = {0, 3, 2, 1};
    static const int s23[4] = {0, 1, 3, 2};
    for (int r = 3; r <= 14; ++r) {
        auto& T = rtab[r];
        T.r = r;
        T.pow3_arr.resize(r);
        T.pow3_arr[0] = 1;
        for (int i = 1; i < r; ++i) T.pow3_arr[i] = T.pow3_arr[i - 1] * 3;
        T.pow3 = T.pow3_arr[r - 1];

        uint32_t cur_word = 0;
        std::vector<uint32_t> mask_word_off(1 << r, 0);
        if ((r & 1) == 0) {
            T.k0_word_off = (int)cur_word;
            mask_word_off[0] = cur_word;
            cur_word += 1;
        }
        int full_mask = 1 << r;
        for (int mask_P = 1; mask_P < full_mask; ++mask_P) {
            int pc = __builtin_popcount(mask_P);
            if (pc & 1) continue;
            int k = pc >> 1;
            int nbits = 1 << pc;
            int nwords = std::max(1, nbits >> 6);
            mask_word_off[mask_P] = cur_word;
            T.blocks.push_back({uint16_t(mask_P), uint8_t(k), uint16_t(nbits), uint16_t(nwords), cur_word});
            cur_word += nwords;
        }
        T.total_words = cur_word;

        T.idx_to_cid.assign(T.pow3, -1);
        std::vector<int> raw_swap12, raw_swap13, raw_swap23;
        std::vector<uint32_t> raw_p0;
        int cid = 0;
        int d[14];
        for (int idx = 0; idx < T.pow3; ++idx) {
            int x = idx;
            int xr = 0;
            int i12 = 0, i13 = 0, i23 = 0;
            for (int i = 0; i < r - 1; ++i) {
                int di = (x % 3) + 1;
                d[i] = di;
                x /= 3;
                xr ^= di;
                i12 += (s12[di] - 1) * T.pow3_arr[i];
                i13 += (s13[di] - 1) * T.pow3_arr[i];
                i23 += (s23[di] - 1) * T.pow3_arr[i];
            }
            if (xr != 0) {
                d[r - 1] = xr;
                T.idx_to_cid[idx] = cid;
                raw_swap12.push_back(i12);
                raw_swap13.push_back(i13);
                raw_swap23.push_back(i23);

                int mask_P = 0, b = 0, bit_j = 0;
                for (int i = 0; i < r; ++i) {
                    if (d[i] != 1) {
                        mask_P |= (1 << i);
                        if (d[i] == 3) b |= (1 << bit_j);
                        bit_j++;
                    }
                }
                uint32_t woff = mask_word_off[mask_P];
                raw_p0.push_back(((woff + (b >> 6)) << 6) | uint32_t(b & 63));
                cid++;
            }
        }
        T.all_r = cid;
        T.swap12_cid.resize(cid);
        T.swap13_cid.resize(cid);
        T.swap23_cid.resize(cid);
        T.cpos.resize(cid);
        for (int c = 0; c < cid; ++c) {
            int s12c = T.idx_to_cid[raw_swap12[c]];
            int s13c = T.idx_to_cid[raw_swap13[c]];
            int s23c = T.idx_to_cid[raw_swap23[c]];
            T.swap12_cid[c] = s12c;
            T.swap13_cid[c] = s13c;
            T.swap23_cid[c] = s23c;
            T.cpos[c] = {raw_p0[c], raw_p0[s12c], raw_p0[s13c]};
        }
    }
}

static int compute_S0_cid(int r, int m, const std::vector<std::pair<int, int>>& edges, std::vector<uint8_t>& s0_cid) {
    const auto& T = rtab[r];
    s0_cid.assign(T.all_r, 0);
    int V = r + m;
    std::vector<uint32_t> adj_mask(V, 0);
    for (int i = 0; i < r; ++i) {
        int j = (i + 1) % r;
        adj_mask[i] |= (1u << j);
        adj_mask[j] |= (1u << i);
    }
    for (auto [u, v] : edges) {
        if (u != v) {
            adj_mask[u] |= (1u << v);
            adj_mask[v] |= (1u << u);
        }
    }

    std::vector<int> int_order;
    std::vector<bool> vis(m, false);
    int best0 = 0;
    for (int i = 1; i < m; ++i) {
        int di = __builtin_popcount(adj_mask[r + i] >> r);
        int db = __builtin_popcount(adj_mask[r + best0] >> r);
        if (di > db) best0 = i;
    }
    int_order.push_back(r + best0);
    vis[best0] = true;
    while ((int)int_order.size() < m) {
        int best = -1, best_sc = -1;
        for (int i = 0; i < m; ++i) {
            if (vis[i]) continue;
            int conn = 0;
            for (int v : int_order) if (adj_mask[r + i] & (1u << v)) conn++;
            int sc = conn * 100 + __builtin_popcount(adj_mask[r + i]);
            if (sc > best_sc) { best_sc = sc; best = i; }
        }
        int_order.push_back(r + best);
        vis[best] = true;
    }

    bool fix1 = (m >= 2 && (adj_mask[int_order[1]] & (1u << int_order[0])));
    bool fix2 = (fix1 && m >= 3 && (adj_mask[int_order[2]] & (1u << int_order[0])) && (adj_mask[int_order[2]] & (1u << int_order[1])));

    std::vector<int> ring_order;
    std::vector<bool> rvis(r, false);
    for (int step = 0; step < r; ++step) {
        int best = -1, best_sc = -1;
        for (int i = 0; i < r; ++i) {
            if (rvis[i]) continue;
            int ic = __builtin_popcount(adj_mask[i] >> r);
            int rc = 0;
            for (int pv : ring_order) if (adj_mask[i] & (1u << pv)) rc++;
            int sc = (ic + rc) * 100 + ic;
            if (sc > best_sc) { best_sc = sc; best = i; }
        }
        ring_order.push_back(best);
        rvis[best] = true;
    }

    std::vector<int> full_order = int_order;
    full_order.insert(full_order.end(), ring_order.begin(), ring_order.end());
    std::vector<std::vector<int>> prev_nbs(V);
    for (int pos = 0; pos < V; ++pos) {
        int u = full_order[pos];
        for (int p2 = 0; p2 < pos; ++p2) {
            int v = full_order[p2];
            if (adj_mask[u] & (1u << v)) prev_nbs[pos].push_back(v);
        }
    }

    std::vector<int> col(V, -1);
    auto dfs = [&](auto& self, int pos) -> void {
        if (pos == V) {
            int idx = 0;
            for (int i = 0; i < r - 1; ++i) {
                int d = col[i] ^ col[i + 1];
                idx += (d - 1) * T.pow3_arr[i];
            }
            s0_cid[T.idx_to_cid[idx]] = 1;
            return;
        }
        int u = full_order[pos];
        int used = 0;
        for (int nb : prev_nbs[pos]) used |= (1 << col[nb]);
        if (pos == 0) {
            col[u] = 0;
            self(self, pos + 1);
        } else if (pos == 1 && fix1) {
            col[u] = 1;
            self(self, pos + 1);
        } else if (pos == 2 && fix2) {
            col[u] = 2;
            self(self, pos + 1);
        } else {
            int avail = 0xF ^ used;
            while (avail) {
                int c = __builtin_ctz(avail);
                avail &= avail - 1;
                col[u] = c;
                self(self, pos + 1);
            }
        }
    };
    if (m > 0) dfs(dfs, 0);

    if (fix2) {
        for (int c = 0; c < T.all_r; ++c) {
            if (s0_cid[c]) s0_cid[T.swap23_cid[c]] = 1;
        }
    }
    if (fix1) {
        std::vector<uint8_t> s0_copy = s0_cid;
        for (int c = 0; c < T.all_r; ++c) {
            if (s0_copy[c]) {
                s0_cid[T.swap12_cid[c]] = 1;
                s0_cid[T.swap13_cid[c]] = 1;
            }
        }
    }

    int cnt = 0;
    for (int c = 0; c < T.all_r; ++c) cnt += s0_cid[c];
    return cnt;
}

static void kempe_pass_theta1_packed(int r, const std::vector<uint64_t>& U_bits, std::vector<uint64_t>& ok_bits) {
    const auto& T = rtab[r];
    if (T.k0_word_off >= 0) {
        ok_bits[T.k0_word_off] = U_bits[T.k0_word_off];
    }

    alignas(64) uint64_t stack_buf[8][256];
    alignas(64) uint64_t surv[256];

    for (const auto& blk : T.blocks) {
        const uint64_t* src = &U_bits[blk.word_off];
        uint64_t* dst = &ok_bits[blk.word_off];
        int nw = blk.nwords;

        uint64_t any = 0;
        for (int w = 0; w < nw; ++w) any |= src[w];
        if (!any) {
            for (int w = 0; w < nw; ++w) dst[w] = 0ULL;
            continue;
        }

        if (blk.k == 1) {
            uint64_t s = src[0];
            uint64_t x = ((s & 0x5ULL) << 1) | ((s >> 1) & 0x5ULL);
            x = ((x & 0x3ULL) << 2) | ((x >> 2) & 0x3ULL);
            dst[0] = s & x & 0xFULL;
            continue;
        }

        if (blk.k == 2) {
            // C_2 = 2 matchings: {(0,1),(2,3)} and {(0,3),(1,2)} on 16 bits
            uint64_t s = src[0] & 0xFFFFULL;
            // Matching 1: fold (0,1) then (2,3)
            uint64_t a = ((s & 0x5555ULL) << 1) | ((s >> 1) & 0x5555ULL);
            a = ((a & 0x3333ULL) << 2) | ((a >> 2) & 0x3333ULL);
            uint64_t m1 = s & a;
            if (m1) {
                uint64_t b = ((m1 & 0x0F0FULL) << 4) | ((m1 >> 4) & 0x0F0FULL);
                b = ((b & 0x00FFULL) << 8) | ((b >> 8) & 0x00FFULL);
                m1 &= b;
            }
            // Matching 2: fold (0,3) then (1,2)
            uint64_t c = ((s & 0x5555ULL) << 1) | ((s >> 1) & 0x5555ULL);
            c = ((c & 0x00FFULL) << 8) | ((c >> 8) & 0x00FFULL);
            uint64_t m2 = s & c;
            if (m2) {
                uint64_t d = ((m2 & 0x3333ULL) << 2) | ((m2 >> 2) & 0x3333ULL);
                d = ((d & 0x0F0FULL) << 4) | ((d >> 4) & 0x0F0FULL);
                m2 &= d;
            }
            dst[0] = (m1 | m2) & 0xFFFFULL;
            continue;
        }

        for (int w = 0; w < nw; ++w) {
            stack_buf[0][w] = src[w];
            surv[w] = 0ULL;
        }
        const auto& nodes = cat_trie[blk.k];
        int skip_above_depth = 99;
        for (size_t ni = 0; ni < nodes.size(); ++ni) {
            const auto& nd = nodes[ni];
            if (nd.depth > skip_above_depth) continue;
            skip_above_depth = 99;
            bool nz = fold_bits(blk.nbits, nd.chord, stack_buf[nd.depth - 1], stack_buf[nd.depth]);
            if (!nz) {
                skip_above_depth = nd.depth;
                continue;
            }
            if (nd.is_leaf) {
                for (int w = 0; w < nw; ++w) surv[w] |= stack_buf[nd.depth][w];
            }
        }
        for (int w = 0; w < nw; ++w) dst[w] = surv[w];
    }
}

struct CfgInput {
    int id;
    int r;
    int m;
    int s0_file;
    int rounds_file;
    std::vector<std::pair<int, int>> edges;
};

struct CfgOutput {
    int id;
    int r;
    int m;
    int all_r;
    int s0;
    int s0_file;
    int rounds_file;
    int L3;
    int rem3;
    std::vector<int> decay3;
    std::array<int, 4> fail3_counts;
    int L2;
    int rem2;
    int L1;
    int rem1;
};

static inline uint64_t get_pos_bit(const uint64_t* bits, uint32_t pos) {
    return (bits[pos >> 6] >> (pos & 63)) & 1ULL;
}

static CfgOutput instrument_cfg(const CfgInput& cfg, bool run_2cone, bool run_1cone) {
    const auto& T = rtab[cfg.r];
    std::vector<uint8_t> s0_cid;
    int s0_cnt = compute_S0_cid(cfg.r, cfg.m, cfg.edges, s0_cid);

    CfgOutput out{};
    out.id = cfg.id;
    out.r = cfg.r;
    out.m = cfg.m;
    out.all_r = T.all_r;
    out.s0 = s0_cnt;
    out.s0_file = cfg.s0_file;
    out.rounds_file = cfg.rounds_file;
    out.fail3_counts = {0, 0, 0, 0};

    std::vector<CidPos> alive_init;
    alive_init.reserve(T.all_r - s0_cnt);
    std::vector<uint64_t> U_init_bits(T.total_words, 0ULL);
    for (int c = 0; c < T.all_r; ++c) {
        if (!s0_cid[c]) {
            const CidPos cp = T.cpos[c];
            alive_init.push_back(cp);
            U_init_bits[cp.p0 >> 6] |= (1ULL << (cp.p0 & 63));
        }
    }
    int rem_init = (int)alive_init.size();
    std::vector<uint64_t> ok_bits(T.total_words, 0ULL);
    std::vector<uint64_t> ok_bits_r1; // cached round-1 ok_bits shared across 3-cone, 2-cone, 1-cone

    // 1. Exact 3-cone D-reducibility sweep
    {
        std::vector<CidPos> alive = alive_init;
        std::vector<CidPos> next_alive;
        next_alive.reserve(alive.size());
        std::vector<uint64_t> U_bits = U_init_bits;
        int rounds = 0;
        out.decay3.push_back((int)alive.size());
        while (!alive.empty()) {
            rounds++;
            kempe_pass_theta1_packed(cfg.r, U_bits, ok_bits);
            if (rounds == 1 && (run_2cone || run_1cone)) {
                ok_bits_r1 = ok_bits;
            }
            const uint64_t* okp = ok_bits.data();
            next_alive.clear();
            for (const CidPos& cp : alive) {
                int ok_cnt = (int)get_pos_bit(okp, cp.p0)
                           + (int)get_pos_bit(okp, cp.p12)
                           + (int)get_pos_bit(okp, cp.p13);
                if (ok_cnt == 3) {
                    next_alive.push_back(cp);
                } else {
                    U_bits[cp.p0 >> 6] &= ~(1ULL << (cp.p0 & 63));
                    out.fail3_counts[3 - ok_cnt]++;
                }
            }
            if (next_alive.size() == alive.size()) {
                rounds--;
                break;
            }
            alive.swap(next_alive);
            out.decay3.push_back((int)alive.size());
        }
        out.L3 = rounds;
        out.rem3 = (int)alive.size();
    }

    // 2. Exact 2-cone D-reducibility sweep (theta in {1, 2}; U_t stays swap12-invariant)
    if (run_2cone) {
        std::vector<CidPos> alive = alive_init;
        std::vector<CidPos> next_alive;
        next_alive.reserve(alive.size());
        std::vector<uint64_t> U_bits = U_init_bits;
        int rounds = 0;
        while (!alive.empty()) {
            rounds++;
            const uint64_t* okp;
            if (rounds == 1 && !ok_bits_r1.empty()) {
                okp = ok_bits_r1.data();
            } else {
                kempe_pass_theta1_packed(cfg.r, U_bits, ok_bits);
                okp = ok_bits.data();
            }
            next_alive.clear();
            for (const CidPos& cp : alive) {
                if (get_pos_bit(okp, cp.p0) && get_pos_bit(okp, cp.p12)) {
                    next_alive.push_back(cp);
                } else {
                    U_bits[cp.p0 >> 6] &= ~(1ULL << (cp.p0 & 63));
                }
            }
            if (next_alive.size() == alive.size()) {
                rounds--;
                break;
            }
            alive.swap(next_alive);
        }
        out.L2 = rounds;
        out.rem2 = (int)alive.size();
    } else {
        out.L2 = -1;
        out.rem2 = -1;
    }

    // 3. Exact 1-cone D-reducibility sweep (theta = 1 only)
    if (run_1cone) {
        if (rem_init == 0) {
            out.L1 = 0;
            out.rem1 = 0;
        } else if ((cfg.r & 1) == 0 && T.k0_word_off >= 0 && (U_init_bits[T.k0_word_off] & 1ULL)) {
            out.L1 = -2;
            out.rem1 = -2;
        } else {
            std::vector<CidPos> alive = alive_init;
            std::vector<CidPos> next_alive;
            next_alive.reserve(alive.size());
            std::vector<uint64_t> U_bits = U_init_bits;
            int rounds = 0;
            while (!alive.empty()) {
                rounds++;
                const uint64_t* okp;
                if (rounds == 1 && !ok_bits_r1.empty()) {
                    okp = ok_bits_r1.data();
                } else {
                    kempe_pass_theta1_packed(cfg.r, U_bits, ok_bits);
                    okp = ok_bits.data();
                }
                next_alive.clear();
                for (const CidPos& cp : alive) {
                    if (get_pos_bit(okp, cp.p0)) {
                        next_alive.push_back(cp);
                    } else {
                        U_bits[cp.p0 >> 6] &= ~(1ULL << (cp.p0 & 63));
                    }
                }
                if (next_alive.size() == alive.size()) {
                    rounds--;
                    break;
                }
                alive.swap(next_alive);
            }
            out.L1 = rounds;
            out.rem1 = (int)alive.size();
        }
    } else {
        out.L1 = -1;
        out.rem1 = -1;
    }

    return out;
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " <bank_file.txt> [num_threads=2] [run_2cone=1] [run_1cone=0]\n";
        return 1;
    }
    std::string path = argv[1];
    int num_threads = (argc >= 3) ? std::stoi(argv[2]) : 2;
    if (num_threads < 1) num_threads = 1;
    if (num_threads > 2) num_threads = 2; // strict <= 2 CPU threads cap
    bool run_2cone = (argc >= 4) ? (std::stoi(argv[3]) != 0) : true;
    bool run_1cone = (argc >= 5) ? (std::stoi(argv[4]) != 0) : false;

    auto t0 = std::chrono::steady_clock::now();
    init_catalan_tries();
    init_all_ring_tables();

    std::ifstream fin(path);
    if (!fin) {
        std::cerr << "Failed to open " << path << "\n";
        return 1;
    }
    std::vector<CfgInput> cfgs;
    std::string line;
    while (std::getline(fin, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream iss(line);
        std::string tag, tok_r, tok_m, tok_s0, tok_rds, tok_degs, tok_edges;
        int id;
        if (!(iss >> tag >> id >> tok_r >> tok_m >> tok_s0 >> tok_rds >> tok_degs >> tok_edges)) continue;
        CfgInput c;
        c.id = id;
        c.r = std::stoi(tok_r.substr(tok_r.find('=') + 1));
        c.m = std::stoi(tok_m.substr(tok_m.find('=') + 1));
        c.s0_file = std::stoi(tok_s0.substr(tok_s0.find('=') + 1));
        c.rounds_file = std::stoi(tok_rds.substr(tok_rds.find('=') + 1));
        int ne = std::stoi(tok_edges.substr(tok_edges.find('=') + 1));
        c.edges.reserve(ne);
        std::string ep;
        while (iss >> ep) {
            auto colon = ep.find(':');
            if (colon != std::string::npos) {
                int u = std::stoi(ep.substr(0, colon));
                int v = std::stoi(ep.substr(colon + 1));
                c.edges.push_back({u, v});
            }
        }
        assert((int)c.edges.size() == ne);
        cfgs.push_back(std::move(c));
    }

    size_t N = cfgs.size();
    std::vector<CfgOutput> results(N);
    std::atomic<size_t> next_idx{0};

    auto worker = [&]() {
        while (true) {
            size_t i = next_idx.fetch_add(1);
            if (i >= N) break;
            results[i] = instrument_cfg(cfgs[i], run_2cone, run_1cone);
        }
    };

    std::vector<std::thread> threads;
    for (int t = 0; t < num_threads; ++t) threads.emplace_back(worker);
    for (auto& th : threads) th.join();

    auto t1 = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();
    std::cerr << "# Instrumented " << N << " configs in " << elapsed << "s using "
              << num_threads << " threads (2cone=" << run_2cone << ", 1cone=" << run_1cone << ")\n";

    std::cout << "cfg_id\tr\tm\tall_r\ts0\ts0_file\trounds_file\tL3\trem3\tdecay3\tfail3_1_2_3\tL2\trem2\tL1\trem1\n";
    for (const auto& o : results) {
        std::cout << o.id << '\t' << o.r << '\t' << o.m << '\t' << o.all_r << '\t'
                  << o.s0 << '\t' << o.s0_file << '\t' << o.rounds_file << '\t'
                  << o.L3 << '\t' << o.rem3 << '\t';
        for (size_t j = 0; j < o.decay3.size(); ++j) {
            if (j) std::cout << ',';
            std::cout << o.decay3[j];
        }
        std::cout << '\t' << o.fail3_counts[1] << ',' << o.fail3_counts[2] << ',' << o.fail3_counts[3]
                  << '\t' << o.L2 << '\t' << o.rem2 << '\t' << o.L1 << '\t' << o.rem1 << '\n';
    }
    return 0;
}
