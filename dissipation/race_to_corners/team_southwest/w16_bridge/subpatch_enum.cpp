// subpatch_enum.cpp
// Ultra-fast exact connected triangulated-disk sub-patch enumerator using 64-bit bitmasks,
// with built-in global canonical (r, m, rp, ip) body deduplication so pipe I/O is tiny.
//
// Input protocol (stdin):
//   Repeated blocks of:
//     GRAPH <graph_id> <n_int> <total_verts> <max_r> <max_m>
//     <deg_0> <v_0,0> ... <v_0,deg_0-1>
//     ...
//     <deg_{n_int-1}> ...
//
// Output protocol (stdout):
//   BODY <bid> <r> <m> <rp> <ip>
//   GSUBS <graph_id> <count> <bid_0> <bid_1> ...

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

struct DiskGraph {
    std::string gid;
    int n_int = 0;
    int total_v = 0;
    int max_r = 16;
    int max_m = 28;
    int deg[32];
    int rot[32][16];
    uint64_t nbr_mask[32];
    uint32_t int_adj[32];
    bool valid_simple = true;
};

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);

    std::unordered_map<std::string, int> body_to_id;
    body_to_id.reserve(65536);

    int out_to[64];
    int out_deg[64];
    int in_deg[64];
    int ring_pos[64];
    int int_pos[32];

    std::string tok;
    while (std::cin >> tok) {
        if (tok != "GRAPH") continue;
        DiskGraph G;
        std::cin >> G.gid >> G.n_int >> G.total_v >> G.max_r >> G.max_m;
        G.valid_simple = true;
        for (int u = 0; u < G.n_int; ++u) {
            int g = 0;
            std::cin >> g;
            G.deg[u] = g;
            G.nbr_mask[u] = 0;
            G.int_adj[u] = 0;
            if (g < 5 || g > 15) G.valid_simple = false;
            for (int k = 0; k < g; ++k) {
                int w = 0;
                std::cin >> w;
                if (k < 16) G.rot[u][k] = w;
                if (w < 0 || w >= 63) {
                    G.valid_simple = false;
                } else {
                    G.nbr_mask[u] |= (1ULL << w);
                    if (w < G.n_int) G.int_adj[u] |= (1U << w);
                }
            }
            if (__builtin_popcountll(G.nbr_mask[u]) != g) G.valid_simple = false;
        }

        if (!G.valid_simple || G.n_int <= 0 || G.n_int > 28 || G.total_v > 63 || G.max_m <= 0) {
            std::cout << "GSUBS " << G.gid << " 0\n";
            continue;
        }

        const int cap_m = std::min(G.max_m, G.n_int);
        std::vector<int> graph_bids;

        auto test_and_record = [&](uint32_t S) {
            int m = __builtin_popcount(S);
            if (m == 0 || m > cap_m) return;

            uint64_t union_nbrs = 0;
            int sum_deg = 0;
            int two_e_ii = 0;
            uint32_t tmp = S;
            while (tmp) {
                int u = __builtin_ctz(tmp);
                tmp &= (tmp - 1);
                sum_deg += G.deg[u];
                two_e_ii += __builtin_popcount(G.int_adj[u] & S);
                union_nbrs |= G.nbr_mask[u];
            }
            if (two_e_ii & 1) return;
            uint64_t B = union_nbrs & ~uint64_t(S);
            int r = __builtin_popcountll(B);
            if (r < 4 || r > G.max_r) return;
            int e_ii = two_e_ii >> 1;
            int e_ir = sum_deg - two_e_ii;
            if (e_ii + e_ir != 3 * m + r - 3) return;

            uint64_t btmp = B;
            while (btmp) {
                int x = __builtin_ctzll(btmp);
                btmp &= (btmp - 1);
                out_deg[x] = 0;
                in_deg[x] = 0;
                out_to[x] = -1;
            }

            tmp = S;
            int idx_i = 0;
            int s_nodes[32];
            while (tmp) {
                int u = __builtin_ctz(tmp);
                tmp &= (tmp - 1);
                int_pos[u] = idx_i;
                s_nodes[idx_i++] = u;
                int gu = G.deg[u];
                for (int k = 0; k < gu; ++k) {
                    int a = G.rot[u][k];
                    int b = G.rot[u][(k + 1 == gu) ? 0 : (k + 1)];
                    bool a_out = (a >= G.n_int) || !((S >> a) & 1U);
                    bool b_out = (b >= G.n_int) || !((S >> b) & 1U);
                    if (a_out && b_out) {
                        out_to[a] = b;
                        out_deg[a]++;
                        in_deg[b]++;
                    }
                }
            }

            btmp = B;
            int start_b = -1;
            while (btmp) {
                int x = __builtin_ctzll(btmp);
                btmp &= (btmp - 1);
                if (start_b < 0) start_b = x;
                if (out_deg[x] != 1 || in_deg[x] != 1) return;
            }

            int cur = start_b;
            for (int j = 0; j < r; ++j) {
                ring_pos[cur] = j;
                cur = out_to[cur];
                if (cur == start_b && j + 1 < r) return;
            }
            if (cur != start_b) return;

            std::string body = std::to_string(r) + " " + std::to_string(m) + " ";
            for (int i = 0; i < m; ++i) {
                if (i) body.push_back(';');
                int u = s_nodes[i];
                int rn[16];
                int nrn = 0;
                for (int k = 0; k < G.deg[u]; ++k) {
                    int w = G.rot[u][k];
                    if (w >= G.n_int || !((S >> w) & 1U)) rn[nrn++] = ring_pos[w];
                }
                std::sort(rn, rn + nrn);
                if (nrn == 0) {
                    body.push_back('-');
                } else {
                    for (int q = 0; q < nrn; ++q) {
                        if (q) body.push_back(',');
                        body += std::to_string(rn[q]);
                    }
                }
            }
            body.push_back(' ');
            for (int i = 0; i < m; ++i) {
                if (i) body.push_back(';');
                int u = s_nodes[i];
                int inb[16];
                int nin = 0;
                for (int k = 0; k < G.deg[u]; ++k) {
                    int w = G.rot[u][k];
                    if (w < G.n_int && ((S >> w) & 1U)) inb[nin++] = int_pos[w];
                }
                std::sort(inb, inb + nin);
                if (nin == 0) {
                    body.push_back('-');
                } else {
                    for (int q = 0; q < nin; ++q) {
                        if (q) body.push_back(',');
                        body += std::to_string(inb[q]);
                    }
                }
            }

            auto it = body_to_id.find(body);
            int bid;
            if (it == body_to_id.end()) {
                bid = (int)body_to_id.size();
                body_to_id.emplace(body, bid);
                std::cout << "BODY " << bid << ' ' << body << '\n';
            } else {
                bid = it->second;
            }
            graph_bids.push_back(bid);
        };

        auto dfs = [&](auto& self, uint32_t chosen, uint32_t frontier, uint32_t blocked) -> void {
            test_and_record(chosen);
            if (__builtin_popcount(chosen) >= cap_m) return;
            uint32_t f = frontier & ~blocked;
            while (f) {
                int nxt = __builtin_ctz(f);
                f &= (f - 1);
                uint32_t nc = chosen | (1U << nxt);
                uint32_t nf = (frontier & ~(1U << nxt)) | (G.int_adj[nxt] & ~nc & ~blocked);
                self(self, nc, nf, blocked);
                blocked |= (1U << nxt);
            }
        };

        for (int root = 0; root < G.n_int; ++root) {
            uint32_t b_init = (root == 0) ? 0U : ((1U << root) - 1U);
            dfs(dfs, 1U << root, G.int_adj[root] & ~b_init, b_init);
        }

        std::sort(graph_bids.begin(), graph_bids.end());
        graph_bids.erase(std::unique(graph_bids.begin(), graph_bids.end()), graph_bids.end());
        std::cout << "GSUBS " << G.gid << ' ' << graph_bids.size();
        for (int bid : graph_bids) std::cout << ' ' << bid;
        std::cout << '\n';
    }
    return 0;
}
