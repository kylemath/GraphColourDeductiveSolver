// Phase 6 Wave 5A: Exhaustive r <= 13 Pure-D Killer Hunt on Crystal3 (the unique 5-tile
// Pure-RSST r <= 13 Farkas crystal), checking which hits embed 100% inside a SINGLE
// double-2-ball B_2(u) U B_2(v) along a mirror-closed disjoint edge10 transition!
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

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

struct Ambient { int V; std::vector<std::vector<int>> rot, pos; };

static int extract_disk(const Ambient& G, const std::vector<uint8_t>& in_S, const std::vector<int>& S_list,
                        int max_r, std::vector<int>& out_degs, std::vector<std::pair<int, int>>& out_edges,
                        std::vector<int>& out_ring_verts) {
    int bnd_cnt = 0, start_x = -1, start_y = -1;
    for (int u : S_list) {
        int du = (int)G.rot[u].size();
        for (int i = 0; i < du; ++i) {
            int a = G.rot[u][i], b = G.rot[u][(i + 1) % du];
            if (a < 0 || b < 0) return -3;
            if (!in_S[a] && !in_S[b]) {
                int ia_b = G.pos[a][b], da = (int)G.rot[a].size();
                if (ia_b < 0) return -3;
                int prev_v = G.rot[a][(ia_b + da - 1) % da];
                if (prev_v < 0 || in_S[prev_v]) return -2;
                bnd_cnt++; if (start_x == -1) { start_x = a; start_y = b; }
            }
        }
    }
    if (bnd_cnt < 5 || bnd_cnt > max_r) return bnd_cnt;
    for (int u : S_list) for (int p : G.rot[u]) if (!in_S[p]) {
        bool ho = false; for (int q : G.rot[p]) if (q >= 0 && !in_S[q]) { ho = true; break; }
        if (!ho) return -1;
    }
    int m = (int)S_list.size();
    std::unordered_map<int, int> s_idx;
    for (int i = 0; i < m; ++i) s_idx[S_list[i]] = i;

    std::vector<std::vector<int>> ring_spokes;
    out_ring_verts.clear();
    int cur_x = start_x, cur_y = start_y, steps = 0;
    do {
        steps++; if (steps > bnd_cnt + 2) return -1;
        out_ring_verts.push_back(cur_y);
        int dy = (int)G.rot[cur_y].size(), idx = G.pos[cur_y][cur_x];
        if (idx < 0) return -1;
        std::vector<int> spokes; int next_z = -1;
        for (int k = 1; k < dy; ++k) {
            int w = G.rot[cur_y][(idx + dy - k) % dy];
            if (w < 0) return -1;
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
    for (int i = 0; i < m; ++i)
        for (int v : G.rot[S_list[i]]) if (in_S[v] && i < s_idx[v]) ed.insert({r + i, r + s_idx[v]});
    for (int i = 0; i < r; ++i) for (int j : ring_spokes[i]) ed.insert({i, r + j});
    if ((int)ed.size() + r != 2 * r + 3 * m - 3) return -1;

    out_degs.resize(m);
    for (int i = 0; i < m; ++i) out_degs[i] = (int)G.rot[S_list[i]].size();
    out_edges.assign(ed.begin(), ed.end());
    return r;
}

// Compute H(u): exact set of 1 + 2*d(u) degree-specified vertices of u's 2-ball!
static std::set<int> get_2ball_H(const Ambient& G, int u) {
    std::set<int> H;
    H.insert(u);
    int d = (int)G.rot[u].size();
    for (int i = 0; i < d; ++i) {
        int wi = G.rot[u][i], wn = G.rot[u][(i + 1) % d];
        H.insert(wi);
        // Opposite apex across (wi, wn) from u: in rot[wi], wn->u, so before wn is apex!
        int idx = G.pos[wi][wn], dwi = (int)G.rot[wi].size();
        int si = G.rot[wi][(idx + dwi - 1) % dwi];
        H.insert(si);
    }
    return H;
}

int main() {
    init_catalan_tries();
    init_all_ring_tables();
    std::ifstream fin("NewIdeas/active_spine/phase6_overnight_campaign/crystal3_patch.txt");
    int V; fin >> V;
    Ambient G; G.V = V; G.rot.resize(V); G.pos.assign(V, std::vector<int>(V, -1));
    std::vector<int> vtype(V), dist(V), complete(V, 1);
    for (int u = 0; u < V; ++u) {
        int d; fin >> vtype[u] >> dist[u] >> d;
        G.rot[u].resize(d);
        for (int i = 0; i < d; ++i) {
            fin >> G.rot[u][i];
            if (G.rot[u][i] < 0) complete[u] = 0;
            else G.pos[u][G.rot[u][i]] = i;
        }
    }
    std::string tag; int reps[5];
    fin >> tag >> reps[0] >> reps[1] >> reps[2] >> reps[3] >> reps[4];
    assert(tag == "REPS");

    // Precompute H(u) for all complete interior vertices with dist <= 4
    std::vector<std::set<int>> H_of(V);
    for (int u = 0; u < V; ++u) if (complete[u] && dist[u] <= 4) H_of[u] = get_2ball_H(G, u);

    // Precompute list of ALL complete directed edges (u, v) with vtype[u] < vtype[v] (all 7 disjoint pairs!)
    std::vector<std::pair<int, int>> d2b_edges;
    for (int u = 0; u < V; ++u) {
        if (!complete[u] || dist[u] > 4) continue;
        for (int v : G.rot[u]) {
            if (v >= 0 && complete[v] && dist[v] <= 4 && vtype[u] < vtype[v]) {
                d2b_edges.push_back({u, v});
            }
        }
    }
    std::cout << "Crystal3 loaded: V=" << V << ", candidate disjoint double-2-ball edges=" << d2b_edges.size() << "\n" << std::flush;

    // Directly hunt inside EVERY representative of the 7 disjoint double-2-ball types (Tu, Tv)!
    // This focuses 100% of search directly on S subset H(u) U H(v) with r <= 13, m <= 14!!
    std::set<std::pair<int, int>> seen_type_pairs;
    std::unordered_map<std::string, int8_t> dcache;
    int total_disks = 0, total_hits = 0;
    auto t0 = std::chrono::steady_clock::now();

    for (auto [u, v] : d2b_edges) {
        std::pair<int, int> tp = {vtype[u], vtype[v]};
        if (seen_type_pairs.count(tp)) continue;
        // Make sure u and v are well inside the patch (dist <= 3)
        if (dist[u] > 3 || dist[v] > 3) continue;
        seen_type_pairs.insert(tp);

        std::set<int> Huv = H_of[u];
        Huv.insert(H_of[v].begin(), H_of[v].end());
        std::vector<int> ball(Huv.begin(), Huv.end());
        int B = (int)ball.size();
        assert(B <= 63);
        std::vector<int> g2l(V, -1);
        for (int i = 0; i < B; ++i) g2l[ball[i]] = i;
        std::vector<uint64_t> ladj(B, 0);
        for (int i = 0; i < B; ++i)
            for (int nb : G.rot[ball[i]]) if (nb >= 0 && g2l[nb] >= 0) ladj[i] |= (1ULL << g2l[nb]);

        std::vector<uint8_t> in_S(V, 0);
        std::vector<int> S_list, out_degs, out_ring;
        std::vector<std::pair<int, int>> out_edges;
        int pair_disks = 0, pair_hits = 0;

        auto check_S = [&](uint64_t sm, int m) {
            S_list.clear();
            for (int i = 0; i < B; ++i) if ((sm >> i) & 1ULL) { in_S[ball[i]] = 1; S_list.push_back(ball[i]); }
            int r = extract_disk(G, in_S, S_list, 13, out_degs, out_edges, out_ring);
            for (int x : S_list) in_S[x] = 0;
            if (r >= 5 && r <= 13) {
                pair_disks++; total_disks++;
                std::string key = canonical_disk_key(r, m, out_edges);
                auto it = dcache.find(key);
                bool is_d = false; int s0c = 0, rds = 0;
                if (it != dcache.end()) is_d = (it->second == 1);
                else {
                    is_d = check_d_reducible(r, m, out_edges, s0c, rds);
                    dcache[key] = is_d ? 1 : 0;
                }
                if (is_d) {
                    pair_hits++; total_hits++;
                    // Check if S uses vertices strictly inside N[u] U N[v] or also outer apices!
                    std::set<int> N1;
                    N1.insert(u); for (int nb : G.rot[u]) N1.insert(nb);
                    N1.insert(v); for (int nb : G.rot[v]) N1.insert(nb);
                    int n_s2 = 0;
                    for (int x : S_list) if (!N1.count(x)) n_s2++;
                    std::cout << "  *** D2B PURE-D r<=13 HIT! T" << (tp.first + 1) << "-T" << (tp.second + 1)
                              << " (u=" << u << ",v=" << v << ") r=" << r << " m=" << m
                              << " n_outer_s=" << n_s2 << " S0=" << s0c << " rounds=" << rds << " degs=";
                    for (int d : out_degs) std::cout << d;
                    std::cout << " S_verts=[";
                    for (size_t i = 0; i < S_list.size(); ++i) std::cout << (i ? "," : "") << S_list[i];
                    std::cout << "] edges=" << out_edges.size();
                    for (auto [a, b] : out_edges) std::cout << " " << a << ":" << b;
                    std::cout << "\n" << std::flush;
                }
            }
        };

        // Enumerate ALL connected subsets S of H(u) U H(v) (m = 4..13, r <= 13)!
        // Anchor at each root in ball with canonical forb to avoid duplicates.
        int max_m = 13;
        uint64_t done_roots = 0;
        for (int r_l = 0; r_l < B; ++r_l) {
            uint64_t rbit = 1ULL << r_l;
            auto dfs = [&](auto& self, uint64_t sm, uint64_t cand, uint64_t forb, int m, int r_est) -> void {
                if (r_est <= 13 && m >= 4) check_S(sm, m);
                if (m == max_m) return;
                if (r_est > 13 + 2 * (max_m - m)) return;
                uint64_t c = cand;
                while (c) {
                    int w = __builtin_ctzll(c);
                    uint64_t bit = 1ULL << w;
                    c ^= bit;
                    int c_edges = __builtin_popcountll(ladj[w] & sm);
                    int dw = (int)G.rot[ball[w]].size();
                    int nr = r_est + (dw - 3 - c_edges);
                    uint64_t nforb = forb | bit;
                    uint64_t ncand = c | (ladj[w] & ~sm & ~nforb);
                    self(self, sm | bit, ncand, nforb, m + 1, nr);
                    forb |= bit;
                }
            };
            int d0 = (int)G.rot[ball[r_l]].size();
            dfs(dfs, rbit, ladj[r_l] & ~done_roots, done_roots | rbit, 1, d0);
            done_roots |= rbit;
            if (pair_hits >= 5) break; // Enough clean hits on this pair!
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "Pair T" << (tp.first + 1) << "-T" << (tp.second + 1) << " (u=" << u << ",v=" << v << ", |Huv|=" << B
                  << "): checked " << pair_disks << " r<=13 disks, hits=" << pair_hits
                  << ", dcache=" << dcache.size() << " [" << dt << "s]\n" << std::flush;
    }
    std::cout << "DONE: total_disks=" << total_disks << " total_hits=" << total_hits << "\n";
    return 0;
}
