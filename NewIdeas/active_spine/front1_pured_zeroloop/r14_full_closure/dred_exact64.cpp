// Exact, zero-truncation, full 3-cone D-reducibility checker (ring r <= 14).
// Uses exact Catalan matching prefix-trie bit-parallel folding over V_4 difference vectors.
// Input format (stdin, one config per line):
//   NAME r m num_edges u0 v0 u1 v1 ...
// where vertices 0..r-1 are the ring in cyclic order (ring edges (i, (i+1)%r) added automatically),
// and vertices r..r+m-1 are the interior vertices.
// Output format (stdout):
//   NAME r=R m=M S0=CNT rounds=RDS rem=REM D=true/false
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

struct TrieNode {
    int parent;        // -1 for root (not stored; nodes indexed 0..N-1 with parent -1 meaning root)
    uint16_t chord;    // (1 << p) | (1 << q)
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
        // Push sub-intervals in deterministic order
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

// Bitwise fold: dst[b] = src[b] & src[b ^ chord], over Nbits = 1 << (2k).
// Returns true if dst is nonzero.
static inline bool fold_bits(int nbits, uint16_t chord, const uint64_t* src, uint64_t* dst) {
    if (nbits <= 64) {
        uint64_t s = src[0];
        uint64_t out = 0;
        // Extract bit-by-bit? Better: fast loop over bits or SWAR!
        // For nbits <= 64, chord is a 2-bit mask (1<<p)|(1<<q) with p < q < 6.
        // Wait: XORing index b by chord when nbits <= 64 can be done via two swaps (p and q)!
        int p = __builtin_ctz(chord);
        int q = __builtin_ctz(chord ^ (1u << p));
        // XORing index by (1 << p) swaps adjacent 2^p-bit blocks!
        auto perm_bit = [](uint64_t x, int bit) -> uint64_t {
            static const uint64_t M[6] = {
                0x5555555555555555ULL,
                0x3333333333333333ULL,
                0x0F0F0F0F0F0F0F0FULL,
                0x00FF00FF00FF00FFULL,
                0x0000FFFF0000FFFFULL,
                0x00000000FFFFFFFFULL
            };
            int sh = 1 << bit;
            uint64_t m = M[bit];
            return ((x & m) << sh) | ((x >> sh) & m);
        };
        uint64_t shifted = perm_bit(perm_bit(s, p), q);
        out = s & shifted;
        if (nbits < 64) out &= ((1ULL << nbits) - 1ULL);
        dst[0] = out;
        return out != 0;
    } else {
        int nwords = nbits >> 6;
        uint16_t hi_xor = chord >> 6;   // XOR on word index
        uint16_t lo_xor = chord & 63;   // XOR on bit index within word
        static const uint64_t M[6] = {
            0x5555555555555555ULL,
            0x3333333333333333ULL,
            0x0F0F0F0F0F0F0F0FULL,
            0x00FF00FF00FF00FFULL,
            0x0000FFFF0000FFFFULL,
            0x00000000FFFFFFFFULL
        };
        auto perm_lo = [&](uint64_t x) -> uint64_t {
            uint16_t m = lo_xor;
            while (m) {
                int bit = __builtin_ctz(m);
                m &= m - 1;
                int sh = 1 << bit;
                uint64_t mask = M[bit];
                x = ((x & mask) << sh) | ((x >> sh) & mask);
            }
            return x;
        };
        uint64_t any = 0;
        if (lo_xor == 0) {
            for (int w = 0; w < nwords; ++w) {
                uint64_t v = src[w] & src[w ^ hi_xor];
                dst[w] = v;
                any |= v;
            }
        } else {
            for (int w = 0; w < nwords; ++w) {
                uint64_t v = src[w] & perm_lo(src[w ^ hi_xor]);
                dst[w] = v;
                any |= v;
            }
        }
        return any != 0;
    }
}

struct RingTables {
    int r = 0;
    int pow3 = 0; // 3^{r-1}
    std::vector<uint8_t> valid;      // valid[idx] = 1 iff xor_sum != 0
    std::vector<uint8_t> last_diff;  // d_{r-1} in {1,2,3}
    std::vector<int> swap12;         // idx -> idx under 1 <-> 2
    std::vector<int> swap13;         // idx -> idx under 1 <-> 3
    std::vector<int> swap23;         // idx -> idx under 2 <-> 3
    std::vector<int> pow3_arr;       // 3^0, 3^1, ..., 3^{r-2}
};

static RingTables rtab[15];

static void ensure_ring_table(int r) {
    assert(r >= 3 && r <= 14);
    if (rtab[r].r == r) return;
    auto& T = rtab[r];
    T.r = r;
    T.pow3_arr.resize(r);
    T.pow3_arr[0] = 1;
    for (int i = 1; i < r; ++i) T.pow3_arr[i] = T.pow3_arr[i - 1] * 3;
    T.pow3 = T.pow3_arr[r - 1];
    T.valid.assign(T.pow3, 0);
    T.last_diff.assign(T.pow3, 0);
    T.swap12.assign(T.pow3, 0);
    T.swap13.assign(T.pow3, 0);
    T.swap23.assign(T.pow3, 0);

    static const int s12[4] = {0, 2, 1, 3};
    static const int s13[4] = {0, 3, 2, 1};
    static const int s23[4] = {0, 1, 3, 2};

    for (int idx = 0; idx < T.pow3; ++idx) {
        int x = idx;
        int xr = 0;
        int i12 = 0, i13 = 0, i23 = 0;
        for (int i = 0; i < r - 1; ++i) {
            int d = (x % 3) + 1;
            x /= 3;
            xr ^= d;
            i12 += (s12[d] - 1) * T.pow3_arr[i];
            i13 += (s13[d] - 1) * T.pow3_arr[i];
            i23 += (s23[d] - 1) * T.pow3_arr[i];
        }
        T.swap12[idx] = i12;
        T.swap13[idx] = i13;
        T.swap23[idx] = i23;
        if (xr != 0) {
            T.valid[idx] = 1;
            T.last_diff[idx] = uint8_t(xr);
        }
    }
}

// Compute exact initial extendable set S0 (marked as 1 in s0[idx]) for graph on r ring + m interior vertices.
static int compute_S0(int r, int m, const std::vector<std::pair<int, int>>& edges, std::vector<uint8_t>& s0) {
    ensure_ring_table(r);
    const auto& T = rtab[r];
    s0.assign(T.pow3, 0);
    int V = r + m;
    std::vector<uint64_t> adj_mask(V, 0);
    for (int i = 0; i < r; ++i) {
        int j = (i + 1) % r;
        adj_mask[i] |= (1ULL << j);
        adj_mask[j] |= (1ULL << i);
    }
    for (auto [u, v] : edges) {
        if (u != v) {
            adj_mask[u] |= (1ULL << v);
            adj_mask[v] |= (1ULL << u);
        }
    }

    // Order interior vertices greedily to maximize placed neighbors (breaks symmetry on first 1..3 vertices)
    std::vector<int> int_order;
    std::vector<bool> vis(m, false);
    // Start with highest interior-degree vertex (preferring a triangle in interior)
    int best0 = 0;
    for (int i = 1; i < m; ++i) {
        int di = __builtin_popcountll(adj_mask[r + i] >> r);
        int db = __builtin_popcountll(adj_mask[r + best0] >> r);
        if (di > db) best0 = i;
    }
    int_order.push_back(r + best0);
    vis[best0] = true;
    while ((int)int_order.size() < m) {
        int best = -1, best_sc = -1;
        for (int i = 0; i < m; ++i) {
            if (vis[i]) continue;
            int conn = 0;
            for (int v : int_order) if (adj_mask[r + i] & (1ULL << v)) conn++;
            int sc = conn * 100 + __builtin_popcountll(adj_mask[r + i]);
            if (sc > best_sc) { best_sc = sc; best = i; }
        }
        int_order.push_back(r + best);
        vis[best] = true;
    }

    // Symmetry breaking on interior:
    // - Always fix int_order[0] = 0 (V_4 translation -> exact, 0 expansion needed since diff vector is V_4-invariant!)
    // - If m >= 2 and int_order[1] is adjacent to int_order[0], fix int_order[1] = 1 (3-fold S_3 -> expand via swap12, swap13!)
    // - If m >= 3 and int_order[2] is adjacent to both int_order[0] and int_order[1], fix int_order[2] = 2 (2-fold -> expand via swap23!)
    bool fix1 = (m >= 2 && (adj_mask[int_order[1]] & (1ULL << int_order[0])));
    bool fix2 = (fix1 && m >= 3 && (adj_mask[int_order[2]] & (1ULL << int_order[0])) && (adj_mask[int_order[2]] & (1ULL << int_order[1])));

    // Order ring vertices for fast extension: order 0..r-1 (or by most interior neighbors? Actually 0..r-1 is great,
    // or greedy by total constraints, and compute idx at leaf!).
    // Wait: ordering ring vertices greedily by (# interior neighbors, then placed ring neighbors) prunes MUCH faster!
    std::vector<int> ring_order;
    std::vector<bool> rvis(r, false);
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
        ring_order.push_back(best);
        rvis[best] = true;
    }

    // Precompute neighbor masks restricted to earlier vertices in the combined order (int_order then ring_order)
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
            for (int i = 0; i < r - 1; ++i) {
                int d = col[i] ^ col[i + 1];
                idx += (d - 1) * T.pow3_arr[i];
            }
            s0[idx] = 1;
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
    if (m > 0) {
        dfs(dfs, 0);
    }

    // Expand S_3 symmetries if we broke them on interior
    if (fix2) {
        for (int idx = 0; idx < T.pow3; ++idx) {
            if (s0[idx]) s0[T.swap23[idx]] = 1;
        }
    }
    if (fix1) {
        std::vector<uint8_t> s0_copy = s0;
        for (int idx = 0; idx < T.pow3; ++idx) {
            if (s0_copy[idx]) {
                s0[T.swap12[idx]] = 1;
                s0[T.swap13[idx]] = 1;
            }
        }
    }

    int cnt = 0;
    for (int idx = 0; idx < T.pow3; ++idx) {
        if (s0[idx]) {
            assert(T.valid[idx]);
            cnt++;
        }
    }
    return cnt;
}

// One Kempe consistency pass for theta = 1 (colors {2, 3} are the non-theta edge diffs; diff 1 is theta).
// Sets ok[idx] = 1 iff idx in U is theta=1 consistent with some Catalan matching.
static void kempe_pass_theta1(int r, const std::vector<uint8_t>& U, std::vector<uint8_t>& ok) {
    const auto& T = rtab[r];
    ok.assign(T.pow3, 0);

    // Scratch buffers for Catalan trie stack (max depth 7, max words 256)
    alignas(64) uint64_t stack_buf[8][256];
    alignas(64) uint64_t surv[256];

    // Special case k = 0 (all edges have d_i = 1; only valid if r is even)
    if ((r & 1) == 0) {
        // idx = 0 has d_0 = ... = d_{r-2} = 1, and xor = 1 (since r-1 is odd), so d_{r-1} = 1.
        if (U[0]) ok[0] = 1;
    }

    // Iterate over all subsets mask_P of {0..r-1} with EVEN popcount 2k >= 2.
    int full_mask = 1 << r;
    int pos[14];
    int base_idx_weights[14];
    for (int mask_P = 1; mask_P < full_mask; ++mask_P) {
        int pc = __builtin_popcount(mask_P);
        if (pc & 1) continue;
        int k = pc >> 1;
        int nbits = 1 << pc;
        int nwords = std::max(1, nbits >> 6);

        // Extract positions in P
        int cnt = 0;
        for (int i = 0; i < r; ++i) if (mask_P & (1 << i)) pos[cnt++] = i;

        // Check whether r-1 is in P.
        // For i not in P: d_i = 1 (base-3 digit 0 -> contributes 0 to idx!).
        // For i in P with i < r-1: d_i in {2, 3} -> digit 1 (bit=0) or digit 2 (bit=1).
        // For i = r-1 (if in P): d_{r-1} is determined by XOR of d_0..d_{r-2}, which equals 2 or 3!
        int idx_base = 0;
        int m_free = 0; // number of P positions < r-1
        for (int j = 0; j < pc; ++j) {
            if (pos[j] < r - 1) {
                idx_base += T.pow3_arr[pos[j]]; // digit 1 for color 2
                base_idx_weights[j] = T.pow3_arr[pos[j]];
                m_free++;
            } else {
                base_idx_weights[j] = 0;
            }
        }

        // Fill root bitset stack_buf[0]
        std::fill(stack_buf[0], stack_buf[0] + nwords, 0ULL);
        int req_parity = r & 1;
        bool any_in_U = false;

        // Fast enumeration of `bits` in [0, nbits) tracking idx incrementally via Gray or simple loop!
        // Actually even a simple loop with precomputed idx_for_bits or incremental add is super fast:
        // Notice: bits has pc <= 14 bits; we only need bits with popcount(bits) % 2 == req_parity!
        // Split into low half and high half, or iterate bits directly (max 16384 for k=7, 1 subset!).
        // Let's make idx computation O(1) using iterative table!
        static int bit_idx[16384];
        bit_idx[0] = idx_base;
        for (int j = 0; j < pc; ++j) {
            int step = 1 << j;
            int w = base_idx_weights[j];
            for (int b = 0; b < step; ++b) {
                bit_idx[b | step] = bit_idx[b] + w;
            }
        }
        // Check parity and load from U!
        for (int b = 0; b < nbits; ++b) {
            if ((__builtin_parity(b) == req_parity) && U[bit_idx[b]]) {
                stack_buf[0][b >> 6] |= (1ULL << (b & 63));
                any_in_U = true;
            }
        }
        if (!any_in_U) continue;

        // Traverse Catalan prefix-trie for k!
        std::fill(surv, surv + nwords, 0ULL);
        const auto& nodes = cat_trie[k];
        // Note: nodes are stored in DFS preorder!
        // So we can track whether parent depth is alive (skip subtree when fold produces 0!).
        int skip_above_depth = 99;
        for (size_t ni = 0; ni < nodes.size(); ++ni) {
            const auto& nd = nodes[ni];
            if (nd.depth > skip_above_depth) continue;
            skip_above_depth = 99;
            bool nz = fold_bits(nbits, nd.chord, stack_buf[nd.depth - 1], stack_buf[nd.depth]);
            if (!nz) {
                skip_above_depth = nd.depth;
                continue;
            }
            if (nd.is_leaf) {
                for (int w = 0; w < nwords; ++w) surv[w] |= stack_buf[nd.depth][w];
            }
        }

        // Write back surviving bits to ok[]
        for (int w = 0; w < nwords; ++w) {
            uint64_t word = surv[w];
            while (word) {
                int bit = __builtin_ctzll(word);
                word &= word - 1;
                int b = (w << 6) | bit;
                ok[bit_idx[b]] = 1;
            }
        }
    }
}

struct DResult {
    int s0_cnt;
    int rounds;
    int rem;
    bool is_d;
};

static DResult check_d_reducible(int r, int m, const std::vector<std::pair<int, int>>& edges) {
    ensure_ring_table(r);
    const auto& T = rtab[r];
    std::vector<uint8_t> s0;
    int s0_cnt = compute_S0(r, m, edges, s0);

    std::vector<uint8_t> U(T.pow3, 0);
    int rem = 0;
    for (int idx = 0; idx < T.pow3; ++idx) {
        if (T.valid[idx] && !s0[idx]) {
            U[idx] = 1;
            rem++;
        }
    }

    std::vector<uint8_t> ok1(T.pow3, 0);
    int rounds = 0;
    while (rem > 0) {
        rounds++;
        kempe_pass_theta1(r, U, ok1);
        int new_rem = 0;
        for (int idx = 0; idx < T.pow3; ++idx) {
            if (U[idx]) {
                // Full 3-cone check: must be consistent under ALL 3 pairings theta in {1, 2, 3}!
                if (ok1[idx] && ok1[T.swap12[idx]] && ok1[T.swap13[idx]]) {
                    new_rem++;
                } else {
                    U[idx] = 0;
                }
            }
        }
        if (new_rem == rem) break;
        rem = new_rem;
    }
    return {s0_cnt, rounds, rem, rem == 0};
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    init_catalan_tries();

    std::string line;
    while (std::getline(std::cin, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream iss(line);
        std::string name;
        int r, m, ne;
        if (!(iss >> name >> r >> m >> ne)) continue;
        std::vector<std::pair<int, int>> edges(ne);
        for (int i = 0; i < ne; ++i) iss >> edges[i].first >> edges[i].second;
        auto res = check_d_reducible(r, m, edges);
        std::cout << name << " r=" << r << " m=" << m
                  << " S0=" << res.s0_cnt << " rounds=" << res.rounds
                  << " rem=" << res.rem << " D=" << (res.is_d ? "true" : "false") << "\n" << std::flush;
    }
    return 0;
}
