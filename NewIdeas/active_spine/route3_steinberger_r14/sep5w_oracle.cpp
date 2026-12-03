// sep5w_oracle.cpp
// Ultra-fast (~3ms) C++ separation oracle shared library for Python ctypes:
// Separates ALL 49,378 crown15 rows, ALL 144,340 d=6,7 tile rows, AND ALL 12,311,057
// exact 1-ring 5-wheels via exact 5-layer max-weight cycle DP!

#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <string>
#include <vector>

struct CrownRow { int na, np; int a[3], p[3]; };
struct D67Row   { int mid, d; int p[7]; };
struct D5Dag {
    int mid;
    std::vector<int> acols[5];
    std::vector<std::vector<int>> adj[5];
};

static int g_na = 0, g_np = 0, g_nc = 0, g_n67 = 0, g_n5 = 0;
static std::vector<CrownRow> g_crowns;
static std::vector<D67Row> g_d67;
static std::vector<D5Dag> g_d5;

extern "C" {

int oracle_load(const char* path, int* out_dims) {
    std::ifstream fin(path);
    if (!fin.good()) return -1;
    fin >> g_na >> g_np >> g_nc >> g_n67 >> g_n5;
    g_crowns.resize(g_nc);
    for (int i = 0; i < g_nc; ++i) {
        fin >> g_crowns[i].na;
        for (int k = 0; k < g_crowns[i].na; ++k) fin >> g_crowns[i].a[k];
        fin >> g_crowns[i].np;
        for (int k = 0; k < g_crowns[i].np; ++k) fin >> g_crowns[i].p[k];
    }
    g_d67.resize(g_n67);
    std::string ws, ss;
    for (int i = 0; i < g_n67; ++i) {
        fin >> g_d67[i].mid >> g_d67[i].d >> ws >> ss;
        for (int k = 0; k < g_d67[i].d; ++k) fin >> g_d67[i].p[k];
    }
    g_d5.resize(g_n5);
    for (int i = 0; i < g_n5; ++i) {
        fin >> g_d5[i].mid >> ws >> ss;
        for (int s = 0; s < 5; ++s) {
            int K; fin >> K; g_d5[i].acols[s].resize(K);
            for (int k = 0; k < K; ++k) fin >> g_d5[i].acols[s][k];
        }
        for (int l = 0; l < 5; ++l) {
            int Kp = (int)g_d5[i].acols[(l + 4) % 5].size();
            g_d5[i].adj[l].assign(Kp, {});
            int ne; fin >> ne;
            for (int e = 0; e < ne; ++e) {
                int pk, nk; fin >> pk >> nk;
                g_d5[i].adj[l][pk].push_back(nk);
            }
        }
    }
    out_dims[0] = g_na; out_dims[1] = g_np; out_dims[2] = g_nc; out_dims[3] = g_n67; out_dims[4] = g_n5;
    return 0;
}

// Evaluate max violations across all 3 families in ~3ms; optionally collect top-K violated rows!
// out_max[3] = {max_vc, max_v67, max_v5w}
// out_cnt[3] = {tot_viol_c, tot_viol_67, tot_viol_5w}
// out_ret[3] = {returned_c, returned_67, returned_5w}
void oracle_separate(
    double t_cur, const double* al, const double* ps, double tol,
    int max_ret_c, int max_ret_67, int max_ret_5w,
    double* out_max, int* out_cnt, int* out_ret,
    int* out_c_idx, int* out_67_idx,
    int* out_5w_u, int* out_5w_cyc // out_5w_cyc has length 5 * max_ret_5w
) {
    // 1. Crowns
    double max_vc = -1e18;
    std::vector<std::pair<double, int>> vc;
    vc.reserve(4096);
    for (int i = 0; i < g_nc; ++i) {
        const auto& c = g_crowns[i];
        double s = 0.0;
        for (int k = 0; k < c.na; ++k) s += al[c.a[k]];
        for (int k = 0; k < c.np; ++k) s += ps[c.p[k]];
        double v = -s;
        if (v > max_vc) max_vc = v;
        if (v > tol && max_ret_c > 0) vc.push_back({v, i});
    }
    // 2. d67 tiles
    double max_v67 = -1e18;
    std::vector<std::pair<double, int>> v67;
    v67.reserve(4096);
    for (int i = 0; i < g_n67; ++i) {
        const auto& r = g_d67[i];
        double s = (6.0 - r.d) - t_cur;
        for (int k = 0; k < r.d; ++k) s += ps[r.p[k]];
        if (s > max_v67) max_v67 = s;
        if (s > tol && max_ret_67 > 0) v67.push_back({s, i});
    }
    // 3. Exact 12.3M 5-wheels via 5-layer max-weight cycle DP!
    double max_v5w = -1e18;
    struct V5 { double v; int u; std::array<int, 5> cyc; };
    std::vector<V5> v5;
    v5.reserve(g_n5);
    double dp[5][64], wt[5][64];
    int par[5][64];
    for (int u = 0; u < g_n5; ++u) {
        const auto& dg = g_d5[u];
        int K[5];
        for (int s = 0; s < 5; ++s) {
            K[s] = (int)dg.acols[s].size();
            for (int k = 0; k < K[s]; ++k) wt[s][k] = al[dg.acols[s][k]];
        }
        double best_val = -1e18;
        std::array<int, 5> best_cyc = {0, 0, 0, 0, 0};
        for (int s4 = 0; s4 < K[4]; ++s4) {
            for (int k = 0; k < K[0]; ++k) dp[0][k] = -1e18;
            for (int n0 : dg.adj[0][s4]) {
                double val = wt[4][s4] + wt[0][n0];
                if (val > dp[0][n0]) dp[0][n0] = val;
            }
            for (int s = 1; s < 5; ++s) {
                int Ks = K[s], Kp = K[s - 1];
                for (int k = 0; k < Ks; ++k) { dp[s][k] = -1e18; par[s][k] = -1; }
                for (int pk = 0; pk < Kp; ++pk) {
                    double pv = dp[s - 1][pk];
                    if (pv < -1e17) continue;
                    if (s < 4) {
                        for (int nk : dg.adj[s][pk]) {
                            double nv = pv + wt[s][nk];
                            if (nv > dp[s][nk]) { dp[s][nk] = nv; par[s][nk] = pk; }
                        }
                    } else {
                        for (int nk : dg.adj[4][pk]) {
                            if (nk == s4 && pv > dp[4][s4]) { dp[4][s4] = pv; par[4][s4] = pk; }
                        }
                    }
                }
            }
            if (dp[4][s4] > best_val) {
                best_val = dp[4][s4];
                int st3 = par[4][s4], st2 = par[3][st3], st1 = par[2][st2], st0 = par[1][st1];
                best_cyc = {dg.acols[0][st0], dg.acols[1][st1], dg.acols[2][st2], dg.acols[3][st3], dg.acols[4][s4]};
            }
        }
        double vu = 1.0 + best_val - t_cur;
        if (vu > max_v5w) max_v5w = vu;
        if (vu > tol && max_ret_5w > 0) v5.push_back({vu, u, best_cyc});
    }

    out_max[0] = max_vc; out_max[1] = max_v67; out_max[2] = max_v5w;
    out_cnt[0] = (int)vc.size(); out_cnt[1] = (int)v67.size(); out_cnt[2] = (int)v5.size();

    auto partial_top = [](auto& vec, int k) {
        if ((int)vec.size() > k) {
            std::nth_element(vec.begin(), vec.begin() + k, vec.end(),
                             [](const auto& x, const auto& y) { return x.first > y.first; });
            vec.resize(k);
        }
    };
    int rc = 0, r67 = 0, r5 = 0;
    if (max_ret_c > 0 && !vc.empty()) {
        partial_top(vc, max_ret_c);
        rc = (int)vc.size();
        for (int i = 0; i < rc; ++i) out_c_idx[i] = vc[i].second;
    }
    if (max_ret_67 > 0 && !v67.empty()) {
        partial_top(v67, max_ret_67);
        r67 = (int)v67.size();
        for (int i = 0; i < r67; ++i) out_67_idx[i] = v67[i].second;
    }
    if (max_ret_5w > 0 && !v5.empty()) {
        if ((int)v5.size() > max_ret_5w) {
            std::nth_element(v5.begin(), v5.begin() + max_ret_5w, v5.end(),
                             [](const V5& x, const V5& y) { return x.v > y.v; });
            v5.resize(max_ret_5w);
        }
        r5 = (int)v5.size();
        for (int i = 0; i < r5; ++i) {
            out_5w_u[i] = v5[i].u;
            for (int k = 0; k < 5; ++k) out_5w_cyc[5 * i + k] = v5[i].cyc[k];
        }
    }
    out_ret[0] = rc; out_ret[1] = r67; out_ret[2] = r5;
}

} // extern "C"
