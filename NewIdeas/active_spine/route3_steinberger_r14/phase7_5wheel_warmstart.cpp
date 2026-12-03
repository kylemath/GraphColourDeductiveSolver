// phase7_5wheel_warmstart.cpp
// Native C++ GLPK 5.0 warm-started dual-simplex (GLP_DUAL) cutting-plane solver for the
// exact 12,311,057-constraint 1-ring 5-wheel + converged crown15 discharging LP!
// Separates ALL 49,378 crown15 rows, ALL 144,340 d=6,7 tile rows, AND ALL 12,311,057
// exact 1-ring 5-wheels in ~3ms per round via 5-layer max-weight cycle DP!

#include <glpk.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>

struct CrownRow {
    int na, np;
    int a[3], p[3];
};
struct D67Row {
    int mid, d;
    std::string ws, ss;
    int p[7];
};
struct D5Dag {
    int mid;
    std::string ws, ss;
    std::vector<int> acols[5];                 // acols[sec][state_idx] -> alpha_id
    std::vector<std::vector<int>> adj[5];      // adj[layer][prev_state] -> list of next_state
};

struct RowMeta {
    int kind; // 0 = crown, 1 = d67, 2 = 5wheel
    int idx;  // crown_idx, d67_idx, or d5_u_idx
    std::array<int, 5> cyc; // for kind == 2: sorted/ordered 5 alpha_ids
    int age_slack = 0;
};

struct Viol5W {
    double v;
    int u_idx;
    std::array<int, 5> cyc;
};

int main(int argc, char** argv) {
    auto t0 = std::chrono::steady_clock::now();
    std::string base = "NewIdeas/active_spine/route3_steinberger_r14";
    double max_wall = (argc >= 2) ? std::stod(argv[1]) : 420.0;

    int n_alpha, n_psi, n_crowns, n_d67, n_d5;
    std::vector<CrownRow> crowns;
    std::vector<D67Row> d67s;
    std::vector<D5Dag> d5s;
    {
        std::ifstream fin(base + "/phase7_5wheel_instance.txt");
        assert(fin.good());
        fin >> n_alpha >> n_psi >> n_crowns >> n_d67 >> n_d5;
        crowns.resize(n_crowns);
        for (int i = 0; i < n_crowns; ++i) {
            fin >> crowns[i].na;
            for (int k = 0; k < crowns[i].na; ++k) fin >> crowns[i].a[k];
            fin >> crowns[i].np;
            for (int k = 0; k < crowns[i].np; ++k) fin >> crowns[i].p[k];
        }
        d67s.resize(n_d67);
        for (int i = 0; i < n_d67; ++i) {
            fin >> d67s[i].mid >> d67s[i].d >> d67s[i].ws >> d67s[i].ss;
            for (int k = 0; k < d67s[i].d; ++k) fin >> d67s[i].p[k];
        }
        d5s.resize(n_d5);
        for (int i = 0; i < n_d5; ++i) {
            fin >> d5s[i].mid >> d5s[i].ws >> d5s[i].ss;
            for (int s = 0; s < 5; ++s) {
                int K; fin >> K; d5s[i].acols[s].resize(K);
                for (int k = 0; k < K; ++k) fin >> d5s[i].acols[s][k];
            }
            for (int l = 0; l < 5; ++l) {
                int Kprev = (int)d5s[i].acols[(l + 4) % 5].size();
                d5s[i].adj[l].assign(Kprev, {});
                int ne; fin >> ne;
                for (int e = 0; e < ne; ++e) {
                    int pk, nk; fin >> pk >> nk;
                    d5s[i].adj[l][pk].push_back(nk);
                }
            }
        }
    }
    auto elapsed = [&]() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };
    std::cout << "Loaded instance [" << elapsed() << "s]: n_alpha=" << n_alpha << ", n_psi=" << n_psi
              << ", crowns=" << n_crowns << ", d67=" << n_d67 << ", d5=" << n_d5 << "\n" << std::flush;

    // Exact 5-layer max-weight cycle DP separation oracle across all 1,496 d=5 tiles!
    auto separate_5wheels = [&](double t_cur, const std::vector<double>& al, double tol,
                                double& out_max_v, std::vector<Viol5W>& out_viols) {
        out_viols.clear();
        out_max_v = -1e18;
        double dp[5][64];
        int par[5][64];
        double wt[5][64];
        for (int u = 0; u < n_d5; ++u) {
            const auto& dg = d5s[u];
            int K[5];
            for (int s = 0; s < 5; ++s) {
                K[s] = (int)dg.acols[s].size();
                assert(K[s] <= 64);
                for (int k = 0; k < K[s]; ++k) wt[s][k] = al[dg.acols[s][k]];
            }
            double best_val = -1e18;
            std::array<int, 5> best_cyc = {0, 0, 0, 0, 0};
            for (int s4 = 0; s4 < K[4]; ++s4) {
                for (int k = 0; k < K[0]; ++k) dp[0][k] = -1e18;
                for (int n0 : dg.adj[0][s4]) {
                    double v = wt[4][s4] + wt[0][n0];
                    if (v > dp[0][n0]) dp[0][n0] = v;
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
            if (vu > out_max_v) out_max_v = vu;
            if (vu > tol) out_viols.push_back({vu, u, best_cyc});
        }
    };

    // Build GLPK LP:
    // Cols 1-based: 1 = t, 2..(1+n_alpha) = alpha, (2+n_alpha)..(1+n_alpha+n_psi) = psi
    int nvars = 1 + n_alpha + n_psi;
    int off_a = 2, off_p = 2 + n_alpha;
    glp_prob* lp = glp_create_prob();
    glp_set_obj_dir(lp, GLP_MIN);
    glp_add_cols(lp, nvars);
    glp_set_col_bnds(lp, 1, GLP_FR, 0.0, 0.0);
    glp_set_obj_coef(lp, 1, 1.0);
    double box = 8.0;
    for (int j = 2; j <= nvars; ++j) {
        glp_set_col_bnds(lp, j, GLP_DB, -box, box);
        glp_set_obj_coef(lp, j, 0.0);
    }

    std::vector<RowMeta> row_meta; // 0-based index -> GLPK row (idx + 1)
    std::vector<uint8_t> in_lp_crown(n_crowns, 0), in_lp_d67(n_d67, 0);
    auto hash_5w = [](int u, std::array<int, 5> c) {
        std::sort(c.begin(), c.end());
        uint64_t h = (uint64_t)u * 1000003ULL;
        for (int x : c) h = h * 1315423911ULL ^ (uint64_t)(x + 17);
        return h;
    };
    std::unordered_set<uint64_t> in_lp_5w;

    auto add_crown_row = [&](int ci) {
        if (in_lp_crown[ci]) return;
        in_lp_crown[ci] = 1;
        int r = glp_add_rows(lp, 1);
        glp_set_row_bnds(lp, r, GLP_UP, 0.0, 0.0);
        std::map<int, double> acc;
        for (int k = 0; k < crowns[ci].na; ++k) acc[off_a + crowns[ci].a[k]] -= 1.0;
        for (int k = 0; k < crowns[ci].np; ++k) acc[off_p + crowns[ci].p[k]] -= 1.0;
        int ind[8]; double val[8]; int len = 0;
        for (auto [col, v] : acc) { ++len; ind[len] = col; val[len] = v; }
        glp_set_mat_row(lp, r, len, ind, val);
        row_meta.push_back({0, ci, {0,0,0,0,0}, 0});
    };
    auto add_d67_row = [&](int di) {
        if (in_lp_d67[di]) return;
        in_lp_d67[di] = 1;
        int r = glp_add_rows(lp, 1);
        glp_set_row_bnds(lp, r, GLP_UP, 0.0, -(6.0 - d67s[di].d));
        std::map<int, double> acc;
        acc[1] = -1.0;
        for (int k = 0; k < d67s[di].d; ++k) acc[off_p + d67s[di].p[k]] += 1.0;
        int ind[10]; double val[10]; int len = 0;
        for (auto [col, v] : acc) { ++len; ind[len] = col; val[len] = v; }
        glp_set_mat_row(lp, r, len, ind, val);
        row_meta.push_back({1, di, {0,0,0,0,0}, 0});
    };
    auto add_5w_row = [&](int u, const std::array<int, 5>& cyc) {
        uint64_t h = hash_5w(u, cyc);
        if (!in_lp_5w.insert(h).second) return false;
        int r = glp_add_rows(lp, 1);
        glp_set_row_bnds(lp, r, GLP_UP, 0.0, -1.0);
        std::map<int, double> acc;
        acc[1] = -1.0;
        for (int a : cyc) acc[off_a + a] += 1.0;
        int ind[8]; double val[8]; int len = 0;
        for (auto [col, v] : acc) { ++len; ind[len] = col; val[len] = v; }
        glp_set_mat_row(lp, r, len, ind, val);
        row_meta.push_back({2, u, cyc, 0});
        return true;
    };

    // Seed initial rows:
    // - 1 valid 5-wheel per d=5 tile (covering alphas in 3 passes)
    // - all crowns touching d=5 (9,636 crowns) + 5,000 d=6,7 crowns
    // - 3,000 d=6 + 3,000 d=7 tiles
    {
        std::vector<double> al_cov(n_alpha, 1.0);
        for (int pass = 0; pass < 4; ++pass) {
            double mv = 0; std::vector<Viol5W> vw;
            separate_5wheels(0.0, al_cov, -1e9, mv, vw);
            int added = 0;
            for (const auto& x : vw) {
                if (add_5w_row(x.u_idx, x.cyc)) {
                    added++;
                    for (int a : x.cyc) al_cov[a] = 0.0;
                }
            }
            if (!added) break;
        }
        for (int ci = 0; ci < n_crowns; ++ci) if (crowns[ci].na > 0 || ci % 8 == 0) add_crown_row(ci);
        int c6 = 0, c7 = 0;
        for (int di = 0; di < n_d67; ++di) {
            if (d67s[di].d == 6 && c6 < 2500) { add_d67_row(di); c6++; }
            else if (d67s[di].d == 7 && c7 < 2500) { add_d67_row(di); c7++; }
        }
    }
    std::cout << "Seeded initial LP rows=" << row_meta.size() << " [" << elapsed() << "s]\n" << std::flush;

    glp_smcp parm;
    glp_init_smcp(&parm);
    parm.msg_lev = GLP_MSG_OFF;
    parm.meth = GLP_DUAL;
    parm.pricing = GLP_PT_PSE;
    parm.r_test = GLP_RT_HAR;
    parm.presolve = GLP_OFF;

    std::vector<double> al(n_alpha), ps(n_psi);
    bool converged = false;
    double final_t = 0.0;
    double last_vc = 0, last_v67 = 0, last_v5w = 0;

    for (int it = 0; it < 200; ++it) {
        auto ts0 = std::chrono::steady_clock::now();
        int ret = glp_simplex(lp, &parm);
        if (ret != 0 || glp_get_status(lp) != GLP_OPT) {
            glp_std_basis(lp);
            parm.meth = GLP_DUAL;
            ret = glp_simplex(lp, &parm);
            if (ret != 0 || glp_get_status(lp) != GLP_OPT) {
                parm.meth = GLP_PRIMAL;
                ret = glp_simplex(lp, &parm);
                parm.meth = GLP_DUAL;
            }
        }
        assert(ret == 0 && glp_get_status(lp) == GLP_OPT);
        double dt_lp = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts0).count();

        double t_cur = glp_get_col_prim(lp, 1);
        final_t = t_cur;
        double max_var = 0.0;
        for (int a = 0; a < n_alpha; ++a) { al[a] = glp_get_col_prim(lp, off_a + a); max_var = std::max(max_var, std::abs(al[a])); }
        for (int p = 0; p < n_psi; ++p) { ps[p] = glp_get_col_prim(lp, off_p + p); max_var = std::max(max_var, std::abs(ps[p])); }

        // Separate ALL 3 constraint families!
        auto tsep0 = std::chrono::steady_clock::now();
        std::vector<std::pair<double, int>> vc_list, v67_list;
        double max_vc = -1e18, max_v67 = -1e18, max_v5w = -1e18;
        for (int ci = 0; ci < n_crowns; ++ci) {
            double s = 0.0;
            for (int k = 0; k < crowns[ci].na; ++k) s += al[crowns[ci].a[k]];
            for (int k = 0; k < crowns[ci].np; ++k) s += ps[crowns[ci].p[k]];
            double v = -s;
            if (v > max_vc) max_vc = v;
            if (v > 1e-6 && !in_lp_crown[ci]) vc_list.push_back({v, ci});
        }
        for (int di = 0; di < n_d67; ++di) {
            double s = (6.0 - d67s[di].d) - t_cur;
            for (int k = 0; k < d67s[di].d; ++k) s += ps[d67s[di].p[k]];
            if (s > max_v67) max_v67 = s;
            if (s > 1e-6 && !in_lp_d67[di]) v67_list.push_back({s, di});
        }
        std::vector<Viol5W> v5w_list;
        separate_5wheels(t_cur, al, 1e-6, max_v5w, v5w_list);
        double dt_sep = std::chrono::duration<double>(std::chrono::steady_clock::now() - tsep0).count();
        last_vc = max_vc; last_v67 = max_v67; last_v5w = max_v5w;

        if (it % 1 == 0) {
            std::cout << std::fixed << std::setprecision(8)
                      << "  [GLPK it=" << std::setw(3) << it << "] m=" << std::setw(6) << row_meta.size()
                      << " t*=" << t_cur << " (V>=" << std::setprecision(1) << (t_cur > 1e-9 ? 12.0 / t_cur : 0.0) << ")"
                      << std::scientific << std::setprecision(2)
                      << " vc=" << max_vc << "(" << vc_list.size() << ")"
                      << " v67=" << max_v67 << "(" << v67_list.size() << ")"
                      << " v5w=" << max_v5w << "(" << v5w_list.size() << ")"
                      << std::fixed << std::setprecision(2)
                      << " |x|=" << max_var << " lp=" << dt_lp << "s sep=" << dt_sep*1000.0 << "ms [" << elapsed() << "s]\n" << std::flush;
        }

        if (max_vc <= 1e-6 && max_v67 <= 1e-6 && max_v5w <= 1e-6) {
            if (max_var >= box - 1e-3 && box < 25.0) {
                box = 25.0;
                std::cout << "  >>> Widening box bounds to +/-" << box << " for unbounded optimality check...\n" << std::flush;
                for (int j = 2; j <= nvars; ++j) glp_set_col_bnds(lp, j, GLP_DB, -box, box);
                continue;
            }
            converged = true;
            std::cout << "\n*** CONVERGED! t*_5wheel = " << std::fixed << std::setprecision(10) << t_cur
                      << " (V >= " << std::setprecision(2) << (t_cur > 1e-9 ? 12.0/t_cur : 0.0) << ") ***\n" << std::flush;
            break;
        }

        if (elapsed() >= max_wall) {
            std::cout << "  [TIME CAP " << max_wall << "s reached]\n" << std::flush;
            break;
        }

        // Prune strictly inactive (GLP_BS, zero dual, slack > 1e-3) rows when m > 22,000!
        if (row_meta.size() > 22000) {
            std::vector<int> del_idx; del_idx.push_back(0); // 1-based dummy
            std::vector<RowMeta> keep_meta; keep_meta.reserve(row_meta.size());
            for (size_t i = 0; i < row_meta.size(); ++i) {
                int r = (int)i + 1;
                int st = glp_get_row_stat(lp, r);
                double dual = std::abs(glp_get_row_dual(lp, r));
                double slack = glp_get_row_ub(lp, r) - glp_get_row_prim(lp, r);
                if (st == GLP_BS && dual < 1e-12 && slack > 1e-3 && row_meta[i].age_slack >= 2) {
                    del_idx.push_back(r);
                    if (row_meta[i].kind == 0) in_lp_crown[row_meta[i].idx] = 0;
                    else if (row_meta[i].kind == 1) in_lp_d67[row_meta[i].idx] = 0;
                    else in_lp_5w.erase(hash_5w(row_meta[i].idx, row_meta[i].cyc));
                } else {
                    if (st == GLP_BS && slack > 1e-3) row_meta[i].age_slack++;
                    else row_meta[i].age_slack = 0;
                    keep_meta.push_back(row_meta[i]);
                }
            }
            if ((int)del_idx.size() > 1) {
                glp_del_rows(lp, (int)del_idx.size() - 1, del_idx.data());
                row_meta.swap(keep_meta);
            }
        } else {
            for (size_t i = 0; i < row_meta.size(); ++i) {
                int r = (int)i + 1;
                if (glp_get_row_stat(lp, r) == GLP_BS) row_meta[i].age_slack++;
                else row_meta[i].age_slack = 0;
            }
        }

        // Add top violated rows from each family!
        std::sort(vc_list.begin(), vc_list.end(), [](auto& a, auto& b) { return a.first > b.first; });
        std::sort(v67_list.begin(), v67_list.end(), [](auto& a, auto& b) { return a.first > b.first; });
        std::sort(v5w_list.begin(), v5w_list.end(), [](auto& a, auto& b) { return a.v > b.v; });

        int added = 0;
        for (size_t i = 0; i < std::min<size_t>(vc_list.size(), 600); ++i) { add_crown_row(vc_list[i].second); added++; }
        for (size_t i = 0; i < std::min<size_t>(v67_list.size(), 600); ++i) { add_d67_row(v67_list[i].second); added++; }
        for (size_t i = 0; i < std::min<size_t>(v5w_list.size(), 600); ++i) {
            if (add_5w_row(v5w_list[i].u_idx, v5w_list[i].cyc)) added++;
        }
        if (added == 0) {
            std::cout << "  [No new rows added, stopping]\n" << std::flush;
            break;
        }
    }

    // Export primal solution + active 5-wheel rows + dual support for independent Python highs-ipm verification!
    {
        std::ofstream fout(base + "/phase7_5wheel_glpk_out.txt");
        fout << std::setprecision(16);
        fout << "SUMMARY converged=" << (converged ? 1 : 0) << " t_star=" << final_t
             << " vc=" << last_vc << " v67=" << last_v67 << " v5w=" << last_v5w << "\n";
        for (size_t i = 0; i < row_meta.size(); ++i) {
            double dual = -glp_get_row_dual(lp, (int)i + 1);
            if (row_meta[i].kind == 2) {
                fout << "W5 " << row_meta[i].idx << " " << dual;
                for (int a : row_meta[i].cyc) fout << " " << a;
                fout << "\n";
            } else if (row_meta[i].kind == 1 && dual > 1e-10) {
                fout << "D67 " << row_meta[i].idx << " " << dual << "\n";
            } else if (row_meta[i].kind == 0 && dual > 1e-10) {
                fout << "CR " << row_meta[i].idx << " " << dual << "\n";
            }
        }
        fout << "PRIMAL_T " << final_t << "\n";
        fout << "PRIMAL_ALPHA";
        for (int a = 0; a < n_alpha; ++a) fout << " " << al[a];
        fout << "\nPRIMAL_PSI";
        for (int p = 0; p < n_psi; ++p) fout << " " << ps[p];
        fout << "\n";
    }
    glp_delete_prob(lp);
    std::cout << "Saved phase7_5wheel_glpk_out.txt [" << elapsed() << "s]\n";
    return 0;
}
