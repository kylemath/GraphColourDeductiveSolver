/*
 * c_exhaustive_step5.c
 *
 * Ultra-fast native C (`cc -O3`) exhaustive Step 5 & Regime B verifier!
 * Supports up to MAXF = 128 dual vertices (128-bit bitmasks) and MAXPM = 300000 perfect matchings
 * with hard overflow check AND Phi-sorted (`qsort`) early-exit scan (~100x faster on F* = 50..80!).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXF 128
#define MAXPM 300000

typedef struct {
    uint64_t lo;
    uint64_t hi;
} mask128_t;

static inline void m_set(mask128_t *m, int bit) {
    if (bit < 64) m->lo |= (1ULL << bit);
    else m->hi |= (1ULL << (bit - 64));
}

static inline int m_get(const mask128_t *m, int bit) {
    if (bit < 64) return (m->lo >> bit) & 1ULL;
    else return (m->hi >> (bit - 64)) & 1ULL;
}

static inline int m_eq(mask128_t a, mask128_t b) {
    return a.lo == b.lo && a.hi == b.hi;
}

typedef struct {
    int n;
    int adj[MAXF][3];
} CubicGraph;

static int n_pms;
static int pm_overflow;
static uint8_t (*pms)[MAXF];
static int *pm_nodd;
static int *pm_dodd;
static int *pm_regB;
static int *pm_regB_ub;
static int *ord;
static int cur_match[MAXF];

static int cmp_ord(const void *a, const void *b) {
    int ia = *(const int *)a;
    int ib = *(const int *)b;
    if (pm_nodd[ia] != pm_nodd[ib]) return pm_nodd[ia] - pm_nodd[ib];
    return pm_dodd[ia] - pm_dodd[ib];
}

static void enum_pm_bt(const CubicGraph *G) {
    if (pm_overflow) return;
    int best_u = -1, best_cnt = 4;
    int cands[3];
    for (int u = 0; u < G->n; u++) {
        if (cur_match[u] == -1) {
            int cnt = 0, tmp[3];
            for (int k = 0; k < 3; k++) {
                int v = G->adj[u][k];
                if (cur_match[v] == -1) tmp[cnt++] = v;
            }
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt; best_u = u;
                for (int i = 0; i < cnt; i++) cands[i] = tmp[i];
                if (cnt == 1) break;
            }
        }
    }
    if (best_u == -1) {
        if (n_pms >= MAXPM) {
            pm_overflow = 1;
            return;
        }
        for (int i = 0; i < G->n; i++) pms[n_pms][i] = (uint8_t)cur_match[i];
        n_pms++;
        return;
    }
    for (int i = 0; i < best_cnt; i++) {
        int v = cands[i];
        cur_match[best_u] = v; cur_match[v] = best_u;
        enum_pm_bt(G);
        cur_match[best_u] = -1; cur_match[v] = -1;
    }
}

static void compute_phi(const CubicGraph *G, int idx) {
    int n = G->n;
    const uint8_t *m = pms[idx];
    int vis[MAXF] = {0};
    int odd_id[MAXF];
    for (int i = 0; i < n; i++) odd_id[i] = -1;
    int odd_verts[MAXF][MAXF], odd_len[MAXF];
    int n_odd = 0;

    for (int s = 0; s < n; s++) {
        if (!vis[s]) {
            int cyc[MAXF], len = 0;
            int cur = s, prev = -1;
            while (!vis[cur]) {
                vis[cur] = 1;
                cyc[len++] = cur;
                int nxt = -1;
                for (int k = 0; k < 3; k++) {
                    int nb = G->adj[cur][k];
                    if (nb != m[cur] && nb != prev) { nxt = nb; break; }
                }
                prev = cur; cur = nxt;
            }
            if (len & 1) {
                odd_len[n_odd] = len;
                for (int j = 0; j < len; j++) {
                    odd_verts[n_odd][j] = cyc[j];
                    odd_id[cyc[j]] = n_odd;
                }
                n_odd++;
            }
        }
    }
    pm_nodd[idx] = n_odd;
    pm_regB[idx] = 0;
    pm_regB_ub[idx] = -1;
    if (n_odd == 0) { pm_dodd[idx] = 0; return; }

    if (n_odd == 2) {
        for (int j = 0; j < odd_len[0]; j++) {
            int u = odd_verts[0][j];
            if (odd_id[m[u]] == 1) {
                pm_regB[idx] = 1;
                pm_regB_ub[idx] = u;
                break;
            }
        }
    }

    int tot_d = 0;
    for (int oc = 0; oc < n_odd; oc++) {
        int dist[MAXF], q[MAXF], qh = 0, qt = 0;
        for (int i = 0; i < n; i++) dist[i] = -1;
        for (int j = 0; j < odd_len[oc]; j++) {
            int v = odd_verts[oc][j];
            dist[v] = 0; q[qt++] = v;
        }
        int dn = 999;
        while (qh < qt) {
            int u = q[qh++];
            if (odd_id[u] != -1 && odd_id[u] != oc) { dn = dist[u]; break; }
            for (int k = 0; k < 3; k++) {
                int nb = G->adj[u][k];
                if (dist[nb] == -1) { dist[nb] = dist[u] + 1; q[qt++] = nb; }
            }
        }
        tot_d += dn;
    }
    pm_dodd[idx] = tot_d;
}

static int is_adjacent_pm(int n, int i, int j) {
    const uint8_t *m1 = pms[i];
    const uint8_t *m2 = pms[j];
    mask128_t diff_mask = {0, 0};
    int first = -1;
    for (int u = 0; u < n; u++) {
        if (m1[u] != m2[u]) {
            m_set(&diff_mask, u);
            if (first == -1) first = u;
        }
    }
    if (first == -1) return 0;
    mask128_t vis = {0, 0};
    int cur = first;
    while (!m_get(&vis, cur)) {
        m_set(&vis, cur);
        int a = m1[cur];
        m_set(&vis, a);
        cur = m2[a];
    }
    return m_eq(vis, diff_mask);
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: %s <graphs.txt> [--dump-hits]\n", argv[0]); return 1; }
    int dump_hits = (argc >= 3 && strcmp(argv[2], "--dump-hits") == 0);
    FILE *fp = fopen(argv[1], "r");
    if (!fp) { perror("fopen"); return 1; }

    pms = malloc((size_t)MAXPM * sizeof(*pms));
    pm_nodd = malloc((size_t)MAXPM * sizeof(*pm_nodd));
    pm_dodd = malloc((size_t)MAXPM * sizeof(*pm_dodd));
    pm_regB = malloc((size_t)MAXPM * sizeof(*pm_regB));
    pm_regB_ub = malloc((size_t)MAXPM * sizeof(*pm_regB_ub));
    ord = malloc((size_t)MAXPM * sizeof(*ord));
    if (!pms || !pm_nodd || !pm_dodd || !pm_regB || !pm_regB_ub || !ord) {
        fprintf(stderr, "Allocation failed\n");
        return 1;
    }

    char name[128];
    int n_graphs = 0, fail_nodd_graphs = 0, fail_phi_graphs = 0, fail_regB_graphs = 0, fail_to0_graphs = 0;
    long long tot_odd_pms = 0, tot_regB_pms = 0, tot_regB_uses_e = 0, tot_regB_avoids_e = 0, tot_regB_only_avoids_e = 0;
    CubicGraph G;

    while (fscanf(fp, "%127s %d", name, &G.n) == 2) {
        if (G.n > MAXF) {
            fprintf(stderr, "ERROR: %s has F*=%d > MAXF=%d\n", name, G.n, MAXF);
            return 2;
        }
        for (int u = 0; u < G.n; u++) {
            if (fscanf(fp, "%d %d %d", &G.adj[u][0], &G.adj[u][1], &G.adj[u][2]) != 3) break;
        }
        n_graphs++;
        n_pms = 0;
        pm_overflow = 0;
        for (int u = 0; u < G.n; u++) cur_match[u] = -1;
        enum_pm_bt(&G);
        if (pm_overflow) {
            fprintf(stderr, "OVERFLOW: %s exceeded MAXPM=%d!\n", name, MAXPM);
            return 3;
        }
        for (int i = 0; i < n_pms; i++) {
            compute_phi(&G, i);
            ord[i] = i;
        }
        qsort(ord, (size_t)n_pms, sizeof(int), cmp_ord);

        int tait_cnt = 0;
        while (tait_cnt < n_pms && pm_nodd[ord[tait_cnt]] == 0) tait_cnt++;

        int odd_cnt = 0, regB_cnt = 0, fail_nodd = 0, fail_phi = 0, fail_regB = 0, fail_to0 = 0;
        for (int pos = tait_cnt; pos < n_pms; pos++) {
            int i = ord[pos];
            odd_cnt++;
            int is_rb = pm_regB[i];
            int u_b = pm_regB_ub[i];
            if (is_rb) regB_cnt++;

            int has_nodd = 0, has_phi = 0, has_to0 = 0;
            int regB_has_e = 0, regB_has_no_e = 0;

            /* First scan Tait matchings (0 .. tait_cnt-1) to check 1-step-to-zero AND Regime B! */
            for (int p2 = 0; p2 < tait_cnt; p2++) {
                int j = ord[p2];
                if (is_adjacent_pm(G.n, i, j)) {
                    has_to0 = 1;
                    has_nodd = 1;
                    has_phi = 1;
                    if (is_rb) {
                        if (u_b != -1 && pms[j][u_b] != pms[i][u_b]) regB_has_e = 1;
                        else regB_has_no_e = 1;
                        if (regB_has_e && regB_has_no_e) break;
                    } else {
                        break;
                    }
                }
            }

            if (!has_nodd) {
                /* Scan remaining lower-Phi non-Tait matchings (tait_cnt .. pos-1) */
                for (int p2 = tait_cnt; p2 < pos; p2++) {
                    int j = ord[p2];
                    int better_nodd = (pm_nodd[j] < pm_nodd[i]);
                    int better_phi = better_nodd || (pm_dodd[j] < pm_dodd[i]);
                    if (!better_phi) break;
                    if (!better_nodd && has_phi) continue;
                    if (is_adjacent_pm(G.n, i, j)) {
                        has_phi = 1;
                        if (better_nodd) { has_nodd = 1; break; }
                    }
                }
            }
            if (!has_to0) fail_to0++;

            if (!has_nodd) {
                fail_nodd++;
                if (is_rb) fail_regB++;
                if (dump_hits && fail_nodd <= 2 && has_phi) {
                    printf("    [NODD_STEP_FAIL_BUT_PHI_OK] graph=%s pm_idx=%d n_odd=%d d_odd=%d regB=%d\n",
                           name, i, pm_nodd[i], pm_dodd[i], is_rb);
                }
            }
            if (!has_phi) {
                fail_phi++;
                if (dump_hits && fail_phi <= 2) {
                    printf("    [TRAP_PM] graph=%s pm_idx=%d n_odd=%d d_odd=%d regB=%d tait_pms=%d match=",
                           name, i, pm_nodd[i], pm_dodd[i], is_rb, tait_cnt);
                    for (int u = 0; u < G.n; u++) if (u < pms[i][u]) printf("(%d,%d)", u, pms[i][u]);
                    printf("\n");
                }
            }
            if (is_rb && has_nodd) {
                if (regB_has_e) tot_regB_uses_e++;
                if (regB_has_no_e) tot_regB_avoids_e++;
                if (!regB_has_e && regB_has_no_e) tot_regB_only_avoids_e++;
            }
        }
        tot_odd_pms += odd_cnt;
        tot_regB_pms += regB_cnt;
        if (fail_to0 > 0) fail_to0_graphs++;
        if (fail_nodd > 0 || fail_phi > 0 || fail_regB > 0) {
            printf("  [HIT!] %-32s (F*=%2d, Tait=%3d, PMs=%6d, Odd=%6d, RegB=%5d): fail_nodd=%4d, fail_Phi=%4d, fail_RegB=%4d, fail_to0=%4d\n",
                   name, G.n, tait_cnt, n_pms, odd_cnt, regB_cnt, fail_nodd, fail_phi, fail_regB, fail_to0);
            if (fail_nodd > 0) fail_nodd_graphs++;
            if (fail_phi > 0) fail_phi_graphs++;
            if (fail_regB > 0) fail_regB_graphs++;
        }
    }
    fclose(fp);
    printf("\n=== C EXHAUSTIVE SUMMARY: %d cubic graphs, %lld odd PMs (%lld Regime B) ===\n",
           n_graphs, tot_odd_pms, tot_regB_pms);
    printf("  • Graphs violating 1-step to ZERO:    %d / %d\n", fail_to0_graphs, n_graphs);
    printf("  • Graphs violating 1-step n_odd drop: %d / %d\n", fail_nodd_graphs, n_graphs);
    printf("  • Graphs violating 1-step Phi drop:   %d / %d\n", fail_phi_graphs, n_graphs);
    printf("  • Graphs violating Regime B 1-step=0: %d / %d\n", fail_regB_graphs, n_graphs);
    if (tot_regB_pms > 0) {
        printf("  • Regime B repairs: uses_bridge_e=%lld, avoids_bridge_e=%lld, ONLY_avoids_bridge_e=%lld (out of %lld)\n",
               tot_regB_uses_e, tot_regB_avoids_e, tot_regB_only_avoids_e, tot_regB_pms);
    }
    free(pms); free(pm_nodd); free(pm_dodd); free(pm_regB); free(pm_regB_ub); free(ord);
    return 0;
}
