// k3_tl_fast.cpp
// Configuration-Blind Temperley-Lieb Non-Crossing Kempe Closure Engine (r <= 18)
// Accepts ONLY (r, ext_codes, n_ext) synthesized from SEED_K3 via K3Prog.
// Precomputes per-ring transition arcs once per r and supports thread-safe 4-worker execution.

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <utility>
#include <vector>

using u64 = uint64_t;

namespace {

inline int col_at(u64 k, int i) {
    return static_cast<int>((k >> (2 * i)) & 3ULL);
}

inline u64 canonc_r(u64 k, int r) {
    int mp[4] = {-1, -1, -1, -1};
    int nx = 0;
    u64 out = 0;
    for (int i = 0; i < r; ++i) {
        int c = static_cast<int>((k >> (2 * i)) & 3ULL);
        int d = mp[c];
        if (d < 0) {
            d = nx++;
            mp[c] = d;
        }
        out |= static_cast<u64>(d) << (2 * i);
    }
    return out;
}

void build_ncm(
    const std::vector<int>& pts,
    std::vector<std::pair<int, int>>& cur,
    std::vector<std::vector<std::pair<int, int>>>& out
) {
    if (pts.empty()) {
        out.push_back(cur);
        return;
    }
    int a = pts[0];
    for (size_t j = 1; j < pts.size(); j += 2) {
        std::vector<int> L(pts.begin() + 1, pts.begin() + j);
        std::vector<int> Rr(pts.begin() + j + 1, pts.end());
        cur.push_back({a, pts[j]});
        std::vector<std::vector<std::pair<int, int>>> o1, o2;
        std::vector<std::pair<int, int>> c1, c2;
        build_ncm(L, c1, o1);
        build_ncm(Rr, c2, o2);
        for (const auto& m1 : o1) {
            for (const auto& m2 : o2) {
                auto m = cur;
                m.insert(m.end(), m1.begin(), m1.end());
                m.insert(m.end(), m2.begin(), m2.end());
                out.push_back(std::move(m));
            }
        }
        cur.pop_back();
    }
}

std::vector<uint8_t> arc_regions(int n, const std::vector<std::pair<int, int>>& Mt) {
    std::vector<int> lab(n);
    for (int i = 0; i < n; ++i) lab[i] = i;
    for (auto [s, t] : Mt) {
        int i = std::min(s, t), j = std::max(s, t);
        int pr[2][2] = {{(i + n - 1) % n, j}, {i, (j + n - 1) % n}};
        for (auto& xy : pr) {
            int lx = lab[xy[0]], ly = lab[xy[1]];
            for (int& l : lab) {
                if (l == ly) l = lx;
            }
        }
    }
    std::vector<int> mp(n, -1);
    std::vector<uint8_t> out(n);
    int nx = 0;
    for (int j = 0; j < n; ++j) {
        int l = lab[j];
        if (mp[l] < 0) mp[l] = nx++;
        out[j] = static_cast<uint8_t>(mp[l]);
    }
    return out;
}

struct RingBasis {
    int r = 0;
    std::vector<u64> ks;
    uint64_t mask = 0;
    std::vector<u64> h_keys;
    std::vector<int32_t> h_vals;
    // Precomputed per-(class, th) transition count and arc index!
    std::vector<uint8_t> trans_n;      // size 3 * N
    std::vector<uint8_t> arc_of_flat;  // size 3 * N * r

    inline int32_t find_idx(u64 k) const {
        uint64_t h = (k * 11400714819323198485ULL) >> 32;
        uint64_t slot = (h ^ (k >> 17)) & mask;
        while (true) {
            int32_t v = h_vals[slot];
            if (v < 0) return -1;
            if (h_keys[slot] == k) return v;
            slot = (slot + 1) & mask;
        }
    }
};

std::once_flag g_match_once;
std::vector<std::vector<std::vector<uint8_t>>> g_match_table;
std::mutex g_basis_mtx;
RingBasis g_basis_cache[20];

void ensure_match_table() {
    std::call_once(g_match_once, []() {
        g_match_table.resize(10);
        for (int p = 0; p <= 9; ++p) {
            std::vector<int> pts(2 * p);
            for (int i = 0; i < 2 * p; ++i) pts[i] = i;
            std::vector<std::vector<std::pair<int, int>>> ms;
            std::vector<std::pair<int, int>> cur;
            build_ncm(pts, cur, ms);
            g_match_table[p].reserve(ms.size());
            for (const auto& m : ms) {
                g_match_table[p].push_back(arc_regions(2 * p, m));
            }
        }
    });
}

const RingBasis& get_ring_basis(int r) {
    std::lock_guard<std::mutex> lk(g_basis_mtx);
    if (g_basis_cache[r].r == r) {
        return g_basis_cache[r];
    }
    RingBasis& rb = g_basis_cache[r];
    rb.r = r;
    std::vector<std::pair<u64, int>> cur = {{0ULL, 1}};
    for (int i = 1; i < r; ++i) {
        std::vector<std::pair<u64, int>> nx;
        nx.reserve(cur.size() * 3);
        for (auto [k, used] : cur) {
            int prev_c = col_at(k, i - 1);
            int first_c = static_cast<int>(k & 3ULL);
            int lim = std::min(4, used + 1);
            for (int c = 0; c < lim; ++c) {
                if (c != prev_c && (i + 1 != r || c != first_c)) {
                    nx.push_back({k | (static_cast<u64>(c) << (2 * i)), c == used ? used + 1 : used});
                }
            }
        }
        cur.swap(nx);
    }
    const size_t N = cur.size();
    rb.ks.reserve(N);
    for (const auto& p : cur) rb.ks.push_back(p.first);

    size_t cap = 16;
    while (cap < N * 2 + 8) cap <<= 1;
    rb.mask = cap - 1;
    rb.h_keys.assign(cap, 0ULL);
    rb.h_vals.assign(cap, -1);
    for (size_t i = 0; i < N; ++i) {
        u64 k = rb.ks[i];
        uint64_t h = (k * 11400714819323198485ULL) >> 32;
        uint64_t slot = (h ^ (k >> 17)) & rb.mask;
        while (rb.h_vals[slot] >= 0) {
            slot = (slot + 1) & rb.mask;
        }
        rb.h_keys[slot] = k;
        rb.h_vals[slot] = static_cast<int32_t>(i);
    }

    rb.trans_n.assign(3 * N, 0);
    rb.arc_of_flat.assign(3 * N * r, 0);
    int T[32];
    for (size_t i = 0; i < N; ++i) {
        u64 k = rb.ks[i];
        for (int th = 1; th <= 3; ++th) {
            size_t slot = 3 * i + (th - 1);
            int n = 0;
            for (int v = 0; v < r; ++v) {
                int x = col_at(k, v) ^ col_at(k, (v + 1) % r);
                if (x != 0 && x != th) T[n++] = v;
            }
            rb.trans_n[slot] = static_cast<uint8_t>(n);
            if (n > 0) {
                uint8_t* aptr = &rb.arc_of_flat[slot * r];
                for (int v = 0; v < r; ++v) {
                    int c = 0;
                    for (int q = 0; q < n; ++q) {
                        if (T[q] < v) ++c;
                    }
                    aptr[v] = static_cast<uint8_t>((c + n - 1) % n);
                }
            }
        }
    }
    return rb;
}

}  // namespace

extern "C" {

int tl_kempe_closure_u64(
    int r,
    const u64* ext_codes,
    size_t n_ext,
    int64_t* out_metrics,
    u64* out_bad_codes,
    size_t max_bad
) {
    if (r < 2 || r > 19) return -1;
    ensure_match_table();
    const RingBasis& rb = get_ring_basis(r);
    const auto& ks = rb.ks;
    const size_t N = ks.size();

    std::vector<uint8_t> good(N, 0);
    size_t ext_cnt = 0;
    for (size_t e = 0; e < n_ext; ++e) {
        int32_t idx = rb.find_idx(ext_codes[e]);
        if (idx >= 0 && !good[idx]) {
            good[idx] = 1;
            ++ext_cnt;
        }
    }

    size_t reached = ext_cnt;
    int depth = 0;
    constexpr int DEAD = 1 << 30;
    std::vector<int> prog(3 * N, 0);
    std::vector<std::vector<int32_t>> cache(3 * N);
    std::vector<uint8_t> cached(3 * N, 0);

    for (size_t level = 0; level <= N; ++level) {
        if (reached == N) break;
        std::vector<int32_t> nw;
        for (size_t i = 0; i < N; ++i) {
            if (good[i]) continue;
            u64 k = ks[i];
            bool done = false;
            for (int th = 1; th <= 3 && !done; ++th) {
                size_t slot = 3 * i + (th - 1);
                int pi = prog[slot];
                if (pi == DEAD) continue;
                int n = rb.trans_n[slot];
                if (n == 0) {
                    prog[slot] = DEAD;
                    continue;
                }
                const uint8_t* arcOf = &rb.arc_of_flat[slot * r];
                const auto& mats = g_match_table[n / 2];
                int ptr = pi;
                bool stuck = false;
                while (ptr < static_cast<int>(mats.size()) && !stuck) {
                    bool sat = false;
                    if (cached[slot]) {
                        for (int32_t j : cache[slot]) {
                            if (good[j]) {
                                sat = true;
                                break;
                            }
                        }
                    } else {
                        const auto& lab = mats[ptr];
                        int P = n / 2;
                        u64 rm[16] = {0};
                        for (int v = 0; v < r; ++v) {
                            rm[lab[arcOf[v]]] |= static_cast<u64>(th) << (2 * v);
                        }
                        std::vector<int32_t> reach;
                        int lim = 1 << P;
                        for (int s = 1; s < lim; ++s) {
                            u64 k2 = k;
                            for (int b = 0; b < P; ++b) {
                                if ((s >> b) & 1) k2 ^= rm[b + 1];
                            }
                            int32_t j = rb.find_idx(canonc_r(k2, r));
                            if (j >= 0) {
                                if (good[j]) {
                                    sat = true;
                                    break;
                                }
                                reach.push_back(j);
                            }
                        }
                        if (!sat) {
                            std::sort(reach.begin(), reach.end());
                            reach.erase(std::unique(reach.begin(), reach.end()), reach.end());
                            cache[slot] = std::move(reach);
                            cached[slot] = 1;
                        }
                    }
                    if (sat) {
                        ++ptr;
                        cached[slot] = 0;
                        std::vector<int32_t>().swap(cache[slot]);
                    } else {
                        stuck = true;
                    }
                }
                prog[slot] = ptr;
                if (ptr == static_cast<int>(mats.size())) done = true;
            }
            if (done) nw.push_back(static_cast<int32_t>(i));
        }
        if (nw.empty()) break;
        for (int32_t idx : nw) good[idx] = 1;
        reached += nw.size();
        ++depth;
    }

    size_t bad = N - reached;
    out_metrics[0] = static_cast<int64_t>(N);
    out_metrics[1] = static_cast<int64_t>(ext_cnt);
    out_metrics[2] = static_cast<int64_t>(reached);
    out_metrics[3] = static_cast<int64_t>(bad);
    out_metrics[4] = static_cast<int64_t>(depth);
    out_metrics[5] = (bad == 0) ? 1 : 0;

    if (out_bad_codes != nullptr && bad > 0) {
        if (bad > max_bad) return -2;
        size_t pos = 0;
        for (size_t i = 0; i < N; ++i) {
            if (!good[i]) out_bad_codes[pos++] = ks[i];
        }
    }
    return 0;
}

}  // extern "C"
