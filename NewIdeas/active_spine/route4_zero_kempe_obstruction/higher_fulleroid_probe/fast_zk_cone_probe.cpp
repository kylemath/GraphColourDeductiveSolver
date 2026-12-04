// fast_zk_cone_probe.cpp
// Single-threaded, zero-truncation C++17 engine computing exact (Gamma x S_4)-compressed
// extendable set S_0(D) and sparse Riordan non-crossing partition matrix M for r <= 16.
// Compiled with: clang++ -O3 -std=c++17 fast_zk_cone_probe.cpp -o fast_zk_cone_probe

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>

using namespace std;

struct VecHash {
    size_t operator()(const vector<uint8_t>& v) const noexcept {
        uint64_t h = 1469598103934665603ULL;
        for (uint8_t x : v) {
            h ^= x + 1;
            h *= 1099511628211ULL;
        }
        return static_cast<size_t>(h);
    }
};

static inline void canonical_s4(const uint8_t* in, int r, uint8_t* out) {
    int8_t mp[4] = {-1, -1, -1, -1};
    uint8_t nxt = 0;
    for (int i = 0; i < r; ++i) {
        uint8_t c = in[i];
        if (mp[c] < 0) mp[c] = nxt++;
        out[i] = static_cast<uint8_t>(mp[c]);
    }
}

static inline void canonical_rgs(const uint8_t* in, int r, uint8_t* out) {
    int8_t mp[16];
    for (int i = 0; i < 16; ++i) mp[i] = -1;
    uint8_t nxt = 0;
    for (int i = 0; i < r; ++i) {
        uint8_t b = in[i];
        if (mp[b] < 0) mp[b] = nxt++;
        out[i] = static_cast<uint8_t>(mp[b]);
    }
}

struct Patch {
    int r, m;
    vector<uint32_t> int_adj_mask; // bitmask over 0..m-1
    vector<vector<int>> int_ring_adj;
    vector<vector<int>> gamma; // permutations of 0..r-1

    bool extends_coloring(const uint8_t* kappa) const {
        if (m == 0) return true;
        uint8_t avail[32];
        for (int u = 0; u < m; ++u) {
            uint8_t mk = 0xF;
            for (int ri : int_ring_adj[u]) {
                mk &= ~(1u << kappa[ri]);
            }
            if (!mk) return false;
            avail[u] = mk;
        }
        return solve(avail, 0u);
    }

    bool solve(uint8_t* cur_avail, uint32_t colored) const {
        const uint32_t full = (1u << m) - 1u;
        bool changed = true;
        while (changed) {
            changed = false;
            for (int u = 0; u < m; ++u) {
                if ((colored >> u) & 1u) continue;
                uint8_t mk = cur_avail[u];
                if (!mk) return false;
                if ((mk & (mk - 1u)) == 0) { // popcount == 1
                    colored |= (1u << u);
                    changed = true;
                    uint8_t inv = ~mk;
                    uint32_t nb_mask = int_adj_mask[u] & ~colored;
                    while (nb_mask) {
                        int v = __builtin_ctz(nb_mask);
                        nb_mask &= (nb_mask - 1u);
                        uint8_t nv = cur_avail[v] & inv;
                        if (!nv) return false;
                        cur_avail[v] = nv;
                    }
                }
            }
        }
        if (colored == full) return true;

        int best_u = -1, best_cnt = 5, best_deg = -1;
        for (int u = 0; u < m; ++u) {
            if ((colored >> u) & 1u) continue;
            int cnt = __builtin_popcount(cur_avail[u]);
            int deg = __builtin_popcount(int_adj_mask[u]);
            if (cnt < best_cnt || (cnt == best_cnt && deg > best_deg)) {
                best_cnt = cnt;
                best_deg = deg;
                best_u = u;
            }
        }
        uint8_t mk = cur_avail[best_u];
        uint32_t next_col = colored | (1u << best_u);
        while (mk) {
            uint8_t bit = mk & -mk;
            mk ^= bit;
            uint8_t nxt[32];
            for (int i = 0; i < m; ++i) nxt[i] = cur_avail[i];
            nxt[best_u] = bit;
            uint8_t inv = ~bit;
            bool ok = true;
            uint32_t nb_mask = int_adj_mask[best_u] & ~next_col;
            while (nb_mask) {
                int v = __builtin_ctz(nb_mask);
                nb_mask &= (nb_mask - 1u);
                uint8_t nv = nxt[v] & inv;
                if (!nv) { ok = false; break; }
                nxt[v] = nv;
            }
            if (ok && solve(nxt, next_col)) return true;
        }
        return false;
    }
};

int main(int argc, char** argv) {
    if (argc < 3) {
        cerr << "Usage: fast_zk_cone_probe <in_spec.txt> <out_bin.dat>\n";
        return 1;
    }
    ifstream fin(argv[1]);
    Patch P;
    int n_gamma;
    fin >> P.r >> P.m >> n_gamma;
    P.int_adj_mask.assign(P.m, 0u);
    P.int_ring_adj.resize(P.m);
    for (int u = 0; u < P.m; ++u) {
        int deg_i, deg_r;
        fin >> deg_i;
        for (int k = 0; k < deg_i; ++k) {
            int v; fin >> v;
            P.int_adj_mask[u] |= (1u << v);
        }
        fin >> deg_r;
        P.int_ring_adj[u].resize(deg_r);
        for (int k = 0; k < deg_r; ++k) fin >> P.int_ring_adj[u][k];
    }
    P.gamma.resize(n_gamma, vector<int>(P.r));
    for (int g = 0; g < n_gamma; ++g)
        for (int i = 0; i < P.r; ++i) fin >> P.gamma[g][i];

    const int r = P.r;
    // 1. Generate all canonical S_4 proper colorings of C_r
    vector<vector<uint8_t>> s4_orbs;
    vector<uint8_t> seq(r, 0);
    seq[0] = 0; seq[1] = 1;
    auto gen_cols = [&](auto& self, int pos, uint8_t max_u) -> void {
        if (pos == r) {
            if (seq[r - 1] != 0) s4_orbs.push_back(seq);
            return;
        }
        uint8_t prev = seq[pos - 1];
        uint8_t lim = min<uint8_t>(3, max_u + 1);
        for (uint8_t c = 0; c <= lim; ++c) {
            if (c == prev) continue;
            if (pos == r - 1 && c == 0) continue;
            seq[pos] = c;
            self(self, pos + 1, max(max_u, c));
        }
    };
    gen_cols(gen_cols, 2, 1);

    unordered_map<vector<uint8_t>, int, VecHash> s4_idx;
    s4_idx.reserve(s4_orbs.size() * 2);
    for (int i = 0; i < (int)s4_orbs.size(); ++i) s4_idx[s4_orbs[i]] = i;

    vector<uint8_t> vis(s4_orbs.size(), 0);
    vector<vector<uint8_t>> reps;
    vector<int64_t> labeled_sizes;
    vector<uint8_t> tmp(r), can(r);

    for (int i = 0; i < (int)s4_orbs.size(); ++i) {
        if (vis[i]) continue;
        vector<int> orb;
        for (int g = 0; g < n_gamma; ++g) {
            for (int k = 0; k < r; ++k) tmp[k] = s4_orbs[i][P.gamma[g][k]];
            canonical_s4(tmp.data(), r, can.data());
            int j = s4_idx[can];
            if (!vis[j]) {
                vis[j] = 1;
                orb.push_back(j);
            }
        }
        int best_j = *min_element(orb.begin(), orb.end());
        uint8_t mx = *max_element(s4_orbs[best_j].begin(), s4_orbs[best_j].end());
        int64_t mult = (mx == 1) ? 12 : 24;
        reps.push_back(s4_orbs[best_j]);
        labeled_sizes.push_back((int64_t)orb.size() * mult);
    }

    int n_orbs = (int)reps.size();
    vector<uint8_t> is_ext(n_orbs, 0);
    for (int i = 0; i < n_orbs; ++i) {
        is_ext[i] = P.extends_coloring(reps[i].data()) ? 1 : 0;
    }

    // 2. Precompute packed uint64 equality masks eq_masks[u][v] across n_orbs
    int n_words = (n_orbs + 63) / 64;
    vector<uint64_t> all_ones(n_words, ~0ULL);
    if (n_orbs % 64 != 0) all_ones.back() = (1ULL << (n_orbs % 64)) - 1ULL;

    vector<vector<vector<uint64_t>>> eq_masks(r, vector<vector<uint64_t>>(r, all_ones));
    for (int u = 0; u < r; ++u) {
        for (int v = u + 1; v < r; ++v) {
            vector<uint64_t> mw(n_words, 0ULL);
            for (int i = 0; i < n_orbs; ++i) {
                if (reps[i][u] == reps[i][v]) {
                    mw[i >> 6] |= (1ULL << (i & 63));
                }
            }
            eq_masks[u][v] = mw;
            eq_masks[v][u] = mw;
        }
    }

    // 3. Enumerate NC_prop(r) via RGS stack, canonicalize under Gamma, and accumulate sparse columns!
    // Store per Gamma-orbit a packed vector<uint64_t> OR dense vector<int32_t>?
    // Wait: for r=15, n_gamma=10 -> ~29,300 NC orbits! A dense int32 vector per orbit would be 29,300 * 60,000 * 4B = 7GB.
    // Instead, store for each Gamma-orbit ONLY a sparse map/vector of (row, count) OR accumulate over the ~10 members of each NC orbit!
    // EVEN BETTER: First generate all R_r RGS tuples (~292,864 * 16 bytes = 4.6 MB!!), group them into Gamma-orbits FIRST,
    // and THEN for each Gamma-orbit (size <= 10), evaluate its <= 10 members and merge their nonzeros into CSC directly!!
    // ZERO MEMORY BLOWUP (< 20 MB RAM total!) AND ULTRA FAST!!
    vector<array<uint8_t, 16>> all_nc;
    array<uint8_t, 16> rgs_seq{};
    array<uint8_t, 16> last_pos{};
    auto dfs_nc = [&](auto& self, int pos, vector<uint8_t>& stk, uint8_t next_new) -> void {
        if (pos == r) {
            all_nc.push_back(rgs_seq);
            return;
        }
        int start_idx = (pos == r - 1) ? 1 : 0;
        for (int idx = start_idx; idx < (int)stk.size() - 1; ++idx) {
            uint8_t blk = stk[idx];
            rgs_seq[pos] = blk;
            uint8_t old_last = last_pos[blk];
            last_pos[blk] = pos;
            vector<uint8_t> sub_stk(stk.begin(), stk.begin() + idx + 1);
            self(self, pos + 1, sub_stk, next_new);
            last_pos[blk] = old_last;
        }
        rgs_seq[pos] = next_new;
        last_pos[next_new] = pos;
        stk.push_back(next_new);
        self(self, pos + 1, stk, next_new + 1);
        stk.pop_back();
    };
    rgs_seq[0] = 0; last_pos[0] = 0;
    vector<uint8_t> init_stk = {0};
    dfs_nc(dfs_nc, 1, init_stk, 1);

    int n_nc = (int)all_nc.size();
    unordered_map<vector<uint8_t>, int, VecHash> nc_idx;
    nc_idx.reserve(n_nc * 2);
    for (int i = 0; i < n_nc; ++i) {
        nc_idx[vector<uint8_t>(all_nc[i].begin(), all_nc[i].begin() + r)] = i;
    }

    vector<uint8_t> nc_vis(n_nc, 0);
    vector<vector<int>> nc_orbits;
    for (int i = 0; i < n_nc; ++i) {
        if (nc_vis[i]) continue;
        vector<int> orb;
        for (int g = 0; g < n_gamma; ++g) {
            for (int k = 0; k < r; ++k) tmp[k] = all_nc[i][P.gamma[g][k]];
            canonical_rgs(tmp.data(), r, can.data());
            int j = nc_idx[can];
            if (!nc_vis[j]) {
                nc_vis[j] = 1;
                orb.push_back(j);
            }
        }
        nc_orbits.push_back(move(orb));
    }

    // Write binary CSC + metadata to argv[2]
    ofstream fout(argv[2], ios::binary);
    int32_t n_orbs32 = n_orbs, n_nc32 = n_nc, n_nc_orbs32 = (int32_t)nc_orbits.size();
    fout.write((const char*)&n_orbs32, 4);
    fout.write((const char*)&n_nc32, 4);
    fout.write((const char*)&n_nc_orbs32, 4);
    fout.write((const char*)is_ext.data(), n_orbs);
    fout.write((const char*)labeled_sizes.data(), n_orbs * sizeof(int64_t));
    for (int i = 0; i < n_orbs; ++i) {
        fout.write((const char*)reps[i].data(), r);
    }

    vector<int64_t> indptr;
    indptr.reserve(nc_orbits.size() + 1);
    indptr.push_back(0);
    vector<int32_t> indices;
    vector<int32_t> data;

    vector<uint64_t> cur_mask(n_words);
    vector<int32_t> counts(n_orbs, 0);
    vector<int32_t> touched;

    for (const auto& orb : nc_orbits) {
        touched.clear();
        for (int pid : orb) {
            const auto& seq_p = all_nc[pid];
            cur_mask = all_ones;
            int8_t first_pos[16];
            for (int b = 0; b < 16; ++b) first_pos[b] = -1;
            for (int pos = 0; pos < r; ++pos) {
                uint8_t b = seq_p[pos];
                if (first_pos[b] < 0) first_pos[b] = pos;
                else {
                    int u = first_pos[b];
                    const auto& em = eq_masks[u][pos];
                    for (int w = 0; w < n_words; ++w) cur_mask[w] &= em[w];
                    first_pos[b] = pos;
                }
            }
            for (int w = 0; w < n_words; ++w) {
                uint64_t word = cur_mask[w];
                int base = w << 6;
                while (word) {
                    int bit = __builtin_ctzll(word);
                    word &= (word - 1ULL);
                    int row = base + bit;
                    if (counts[row] == 0) touched.push_back(row);
                    counts[row] += 1;
                }
            }
        }
        sort(touched.begin(), touched.end());
        for (int row : touched) {
            indices.push_back(row);
            data.push_back(counts[row]);
            counts[row] = 0;
        }
        indptr.push_back((int64_t)indices.size());
    }

    int64_t nnz = (int64_t)indices.size();
    fout.write((const char*)&nnz, 8);
    fout.write((const char*)indptr.data(), indptr.size() * 8);
    fout.write((const char*)indices.data(), indices.size() * 4);
    fout.write((const char*)data.data(), data.size() * 4);
    fout.close();
    return 0;
}
