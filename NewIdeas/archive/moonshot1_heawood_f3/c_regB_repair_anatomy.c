/*
 * c_regB_repair_anatomy.c
 *
 * Tests UNIVERSAL ALL-BRIDGES PINNING (`\forall` bridge edges `e_k in M` between `C_1` and `C_2`,
 * NOT just the first bridge `e_0`!) across every Regime B state!
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXF 128
#define MAXPM 300000

typedef struct { uint64_t lo, hi; } mask128_t;
static inline void m_set(mask128_t *m, int b) { if (b < 64) m->lo |= (1ULL << b); else m->hi |= (1ULL << (b - 64)); }
static inline int m_get(const mask128_t *m, int b) { return (b < 64) ? ((m->lo >> b) & 1ULL) : ((m->hi >> (b - 64)) & 1ULL); }

typedef struct { int n; int adj[MAXF][3]; } CubicGraph;

static int n_pms, pm_overflow;
static uint8_t (*pms)[MAXF];
static int *pm_nodd, *pm_regB, *pm_nbridges;
static uint8_t (*pm_bridges)[MAXF];
static int cur_match[MAXF];

static void enum_pm_bt(const CubicGraph *G) {
    if (pm_overflow) return;
    int best_u = -1, best_cnt = 4, cands[3];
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
        if (n_pms >= MAXPM) { pm_overflow = 1; return; }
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

static void classify_pm(const CubicGraph *G, int idx) {
    int n = G->n;
    const uint8_t *m = pms[idx];
    int vis[MAXF] = {0}, oid[MAXF];
    for (int i = 0; i < n; i++) oid[i] = -1;
    int odd_verts[MAXF][MAXF], odd_len[MAXF], n_odd = 0;
    for (int s = 0; s < n; s++) {
        if (!vis[s]) {
            int cyc[MAXF], len = 0, cur = s, prev = -1;
            while (!vis[cur]) {
                vis[cur] = 1; cyc[len++] = cur;
                int nxt = -1;
                for (int k = 0; k < 3; k++) {
                    int nb = G->adj[cur][k];
                    if (nb != m[cur] && nb != prev) { nxt = nb; break; }
                }
                prev = cur; cur = nxt;
            }
            if (len & 1) {
                odd_len[n_odd] = len;
                for (int j = 0; j < len; j++) { odd_verts[n_odd][j] = cyc[j]; oid[cyc[j]] = n_odd; }
                n_odd++;
            }
        }
    }
    pm_nodd[idx] = n_odd;
    pm_regB[idx] = 0; pm_nbridges[idx] = 0;
    if (n_odd == 2) {
        int nb_cnt = 0;
        for (int j = 0; j < odd_len[0]; j++) {
            int u = odd_verts[0][j];
            if (oid[m[u]] == 1) pm_bridges[idx][nb_cnt++] = (uint8_t)u;
        }
        if (nb_cnt > 0) {
            pm_regB[idx] = 1;
            pm_nbridges[idx] = nb_cnt;
        }
    }
}

static int num_diff_cycles(int n, int i, int j) {
    const uint8_t *m1 = pms[i], *m2 = pms[j];
    mask128_t vis = {0, 0};
    int cycs = 0;
    for (int u = 0; u < n; u++) {
        if (m1[u] != m2[u] && !m_get(&vis, u)) {
            cycs++;
            int cur = u;
            while (!m_get(&vis, cur)) {
                m_set(&vis, cur);
                int a = m1[cur];
                m_set(&vis, a);
                cur = m2[a];
            }
        }
    }
    return cycs;
}

int main(int argc, char **argv) {
    if (argc < 2) return 1;
    FILE *fp = fopen(argv[1], "r");
    if (!fp) return 1;

    pms = malloc((size_t)MAXPM * sizeof(*pms));
    pm_nodd = malloc((size_t)MAXPM * sizeof(*pm_nodd));
    pm_regB = malloc((size_t)MAXPM * sizeof(*pm_regB));
    pm_nbridges = malloc((size_t)MAXPM * sizeof(*pm_nbridges));
    pm_bridges = malloc((size_t)MAXPM * sizeof(*pm_bridges));

    char name[128];
    CubicGraph G;
    int tait_idx[MAXPM], rep_idx[8192];
    long long tot_rb = 0, tot_bridge_inst = 0, zero_eb = 0, one_eb = 0, state_with_zero_eb = 0, state_with_no_eb = 0;
    int min_rtot = 999999, min_forall_eb = 999999, min_exists_eb = 999999;
    long long hist_eb[10] = {0}, hist_rtot[10] = {0};
    int printed_wit = 0;

    while (fscanf(fp, "%127s %d", name, &G.n) == 2) {
        for (int u = 0; u < G.n; u++)
            if (fscanf(fp, "%d %d %d", &G.adj[u][0], &G.adj[u][1], &G.adj[u][2]) != 3) break;
        n_pms = 0; pm_overflow = 0;
        for (int u = 0; u < G.n; u++) cur_match[u] = -1;
        enum_pm_bt(&G);
        if (pm_overflow) { fprintf(stderr, "Overflow on %s\n", name); return 2; }
        int n_tait = 0;
        for (int i = 0; i < n_pms; i++) {
            classify_pm(&G, i);
            if (pm_nodd[i] == 0) tait_idx[n_tait++] = i;
        }
        for (int i = 0; i < n_pms; i++) {
            if (!pm_regB[i]) continue;
            tot_rb++;
            int r_tot = 0;
            for (int t = 0; t < n_tait; t++) {
                int j = tait_idx[t];
                if (num_diff_cycles(G.n, i, j) == 1) {
                    if (r_tot < 8192) rep_idx[r_tot] = j;
                    r_tot++;
                }
            }
            if (r_tot < min_rtot) min_rtot = r_tot;
            if (r_tot < 10) hist_rtot[r_tot]++; else hist_rtot[9]++;

            int nb = pm_nbridges[i];
            int st_min_eb = 999999, st_max_eb = 0;
            for (int b = 0; b < nb; b++) {
                tot_bridge_inst++;
                int ub = pm_bridges[i][b];
                int reb = 0;
                for (int r = 0; r < r_tot && r < 8192; r++) {
                    int j = rep_idx[r];
                    if (pms[j][ub] != pms[i][ub]) reb++;
                }
                if (reb < st_min_eb) st_min_eb = reb;
                if (reb > st_max_eb) st_max_eb = reb;
                if (reb < min_forall_eb) min_forall_eb = reb;
                if (reb == 0) zero_eb++;
                if (reb == 1) one_eb++;
                if (reb < 10) hist_eb[reb]++; else hist_eb[9]++;
            }
            if (st_max_eb < min_exists_eb) min_exists_eb = st_max_eb;
            if (st_min_eb == 0) {
                state_with_zero_eb++;
                if (printed_wit < 4) {
                    printed_wit++;
                    printf("  [FORALL_EB=0 HIT!] graph=%s (F*=%d, Tait=%d, bridges=%d) r_tot=%d st_min_eb=%d st_max_eb=%d\n",
                           name, G.n, n_tait, nb, r_tot, st_min_eb, st_max_eb);
                }
            }
            if (st_max_eb == 0) state_with_no_eb++;
        }
    }
    fclose(fp);
    printf("SUMMARY (%lld RegB states, %lld bridge-instances):\n", tot_rb, tot_bridge_inst);
    printf("  • min_rtot = %d | min_FORALL_bridge(r_e) = %d | min_EXISTS_bridge(r_e) = %d\n",
           min_rtot, min_forall_eb, min_exists_eb);
    printf("  • bridges with r_e==0: %lld (in %lld states; NO-bridge states=%lld) | bridges with r_e==1: %lld\n",
           zero_eb, state_with_zero_eb, state_with_no_eb, one_eb);
    printf("  • hist(r_e over ALL bridges)[0..8,9+]: ");
    for (int k = 0; k < 10; k++) printf("%d:%lld ", k, hist_eb[k]);
    printf("\n  • hist(r_tot)[0..8,9+]:                ");
    for (int k = 0; k < 10; k++) printf("%d:%lld ", k, hist_rtot[k]);
    printf("\n");
    free(pms); free(pm_nodd); free(pm_regB); free(pm_nbridges); free(pm_bridges);
    return 0;
}
