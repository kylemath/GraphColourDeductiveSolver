/*
 * c_regB_dfs_large.c
 *
 * Fast native-C DFS verifier for Bridge-Pinned Regime B on LARGE planar cubic graphs
 * (`F* = 60 .. 200`, where total PMs are >> 10^8 so full PM enumeration is impossible!).
 *
 * Reads lines of:
 *   GRAPH <name> <n>
 *   <adj[0][0]> <adj[0][1]> <adj[0][2]> ...
 *   STATE <state_name> <u_b> <m[0]> <m[1]> ... <m[n-1]>
 *
 * Verifies in microseconds via pruned DFS over M-alternating cycles A passing through
 * the fixed bridge edge `e0 = (u_b, m[u_b])` whether there exists A with `n_odd(M ^ A) == 0`,
 * recording shortest repairing cycle length `|A_min|` and nodes explored!
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 256

static int N;
static int adj[MAXN][3];
static int mate[MAXN];
static int u_bridge, v_bridge;
static uint8_t on_path[MAXN];
static int path_v[MAXN];
static int path_len;
static long long dfs_nodes, dfs_closures;
static int found_repair, min_repair_len;

static int check_flipped_is_tait(void) {
    /* Temporary mate array m2: along path_v[0..path_len-1], path_v = [u_b, v_b, x1, m[x1], x2, m[x2], ..., xk]
     * Wait: let's store exact new partners `m2` directly! */
    int m2[MAXN];
    for (int i = 0; i < N; i++) m2[i] = mate[i];
    /* Path structure:
     *   path_v[0] = v_bridge, path_v[1] = u_bridge (matched in M: mate[v_bridge] = u_bridge)
     *   path_v[2] = f-neighbor of u_bridge, path_v[3] = mate[path_v[2]], ...
     *   path_v[2*r] = f-neighbor of path_v[2*r-1], path_v[2*r+1] = mate[path_v[2*r]]
     *   Closing F-edge connects path_v[path_len - 1] back to path_v[0] = v_bridge!
     * So in M ^ A, the new M'-edges on A are:
     *   (path_v[1], path_v[2]), (path_v[3], path_v[4]), ..., (path_v[path_len-1], path_v[0])!
     */
    for (int idx = 1; idx < path_len; idx += 2) {
        int a = path_v[idx];
        int b = path_v[(idx + 1) % path_len];
        m2[a] = b;
        m2[b] = a;
    }
    uint8_t vis[MAXN] = {0};
    for (int s = 0; s < N; s++) {
        if (!vis[s]) {
            int len = 0, cur = s, prev = -1;
            while (!vis[cur]) {
                vis[cur] = 1;
                len++;
                int nxt = -1;
                for (int k = 0; k < 3; k++) {
                    int nb = adj[cur][k];
                    if (nb != m2[cur] && nb != prev) { nxt = nb; break; }
                }
                prev = cur;
                cur = nxt;
            }
            if (len & 1) return 0;
        }
    }
    return 1;
}

static void dfs_alt(int cur, int max_len, long long max_nodes) {
    if (found_repair && path_len >= min_repair_len) return;
    if (path_len > max_len || dfs_nodes >= max_nodes) return;
    dfs_nodes++;

    /* From `cur` (entered via M-edge), try its two F-edges (neighbors != mate[cur]) */
    for (int k = 0; k < 3; k++) {
        int nxt = adj[cur][k];
        if (nxt == mate[cur]) continue;
        if (nxt == v_bridge && path_len >= 4) {
            /* Closed an M-alternating cycle through (v_bridge, u_bridge)! */
            dfs_closures++;
            if (check_flipped_is_tait()) {
                found_repair = 1;
                if (path_len < min_repair_len) min_repair_len = path_len;
                return;
            }
            continue;
        }
        if (on_path[nxt]) continue;
        int m_nxt = mate[nxt];
        if (on_path[m_nxt]) continue;

        on_path[nxt] = 1;
        on_path[m_nxt] = 1;
        path_v[path_len] = nxt;
        path_v[path_len + 1] = m_nxt;
        path_len += 2;

        dfs_alt(m_nxt, max_len, max_nodes);

        path_len -= 2;
        on_path[nxt] = 0;
        on_path[m_nxt] = 0;
    }
}

int main(int argc, char **argv) {
    char tok[128], gname[128] = "none", sname[128];
    int tot_states = 0, solved = 0, failed = 0, max_min_len = 0;

    while (scanf("%127s", tok) == 1) {
        if (strcmp(tok, "GRAPH") == 0) {
            if (scanf("%127s %d", gname, &N) != 2) break;
            for (int u = 0; u < N; u++) {
                if (scanf("%d %d %d", &adj[u][0], &adj[u][1], &adj[u][2]) != 3) break;
            }
        } else if (strcmp(tok, "STATE") == 0) {
            if (scanf("%127s %d", sname, &u_bridge) != 2) break;
            for (int u = 0; u < N; u++) {
                if (scanf("%d", &mate[u]) != 1) break;
            }
            tot_states++;
            v_bridge = mate[u_bridge];
            found_repair = 0;
            min_repair_len = 999999;
            dfs_nodes = 0;
            dfs_closures = 0;

            /* Iterative deepening on cycle length so we find short repairs fast AND don't get stuck in deep alleys! */
            int caps[5] = {16, 28, 48, 84, N};
            for (int ci = 0; ci < 5 && !found_repair; ci++) {
                memset(on_path, 0, sizeof(on_path));
                on_path[v_bridge] = 1;
                on_path[u_bridge] = 1;
                path_v[0] = v_bridge;
                path_v[1] = u_bridge;
                path_len = 2;
                dfs_alt(u_bridge, caps[ci], 2000000LL);
            }
            if (found_repair) {
                solved++;
                if (min_repair_len > max_min_len) max_min_len = min_repair_len;
            } else {
                failed++;
                printf("  [LARGE_REGB_FAIL_OR_CAP!] graph=%s (F*=%d) state=%s nodes=%lld closures=%lld\n",
                       gname, N, sname, dfs_nodes, dfs_closures);
            }
        }
    }
    printf("=== LARGE REGIME-B C-DFS SUMMARY: solved=%d / %d (failed_or_capped=%d), max(|A_min|)=%d ===\n",
           solved, tot_states, failed, max_min_len);
    return 0;
}
