/*
 * collab_zoo_cyc.c  --  exact edge connectivity and cyclic edge connectivity of a connected cubic graph
 *                        (N <= 256), by brute force over edge subsets + bridge finding.  Planarity is NOT used,
 *                        so this is an independent check of PCG.class_report() (which works in the dual
 *                        triangulation: separating triangles / chordless 4-cycles).
 *
 *   Facts used (cubic graph G, connected):
 *     - a minimum cyclic edge cut C is a bond: G - C has exactly two components, both connected and both
 *       containing a cycle;
 *     - a connected side S with |delta(S)| = k has (3|S| - k)/2 edges, hence contains a cycle iff |S| >= k;
 *     - C is a bond of size k  <=>  for R = C minus one edge, G - R is connected and the last edge is a bridge
 *       of G - R whose two sides are separated by every edge of R.
 *   So:  lambda_c = min k such that some (k-1)-subset R leaves G - R connected with a bridge b, all edges of R
 *        crossing the bridge sides, and both sides having >= k vertices.   lambda (plain edge connectivity) is
 *        the same search without the size condition (k <= 3).
 *
 *   Input :  text records "name n" + n lines "a b c"   (PCG.to_txt()).
 *   Output:  CYC name n=<n> lambda=<1|2|3> lambda_c=<k>      (lambda_c=0 means: no cyclic cut of size <= kmax)
 *
 * Build:  cc -O3 -mcpu=native -o _collab_zoo_build/zoo_cyc collab_zoo_cyc.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 256
#define MAXE 384
static int N, NE;
static int ADJ[MAXN][3], AEDGE[MAXN][3];
static int EU[MAXE], EV[MAXE];
static unsigned char REMOVED[MAXE];
static int DISC[MAXN], LOW[MAXN], SZ[MAXN], TIMER;
static int NBR, BR_CHILD[MAXN];

static void dfs(int u, int pe) {
    DISC[u] = LOW[u] = TIMER++;
    SZ[u] = 1;
    for (int i = 0; i < 3; i++) {
        int e = AEDGE[u][i];
        if (e == pe || REMOVED[e]) continue;
        int v = ADJ[u][i];
        if (DISC[v] < 0) {
            dfs(v, e);
            SZ[u] += SZ[v];
            if (LOW[v] < LOW[u]) LOW[u] = LOW[v];
            if (LOW[v] > DISC[u]) BR_CHILD[NBR++] = v;
        } else if (DISC[v] < LOW[u]) {
            LOW[u] = DISC[v];
        }
    }
}

/* returns 1 if G - R is connected; bridges are in BR_CHILD[0..NBR) (child endpoint = root of the subtree side) */
static int bridges(void) {
    for (int u = 0; u < N; u++) DISC[u] = -1;
    TIMER = 0;
    NBR = 0;
    dfs(0, -1);
    return TIMER == N;
}

static inline int in_sub(int c, int x) { return DISC[x] >= DISC[c] && DISC[x] < DISC[c] + SZ[c]; }

static int R[8];

/* is there a bond of size k (R of size k-1 + a bridge) with both sides >= minside vertices? */
static int search(int k, int minside, int depth, int start) {
    if (depth == k - 1) {
        if (!bridges()) return 0;
        for (int b = 0; b < NBR; b++) {
            int c = BR_CHILD[b], s = SZ[c], ok = 1;
            if (s < minside || N - s < minside) continue;
            for (int t = 0; t < k - 1 && ok; t++)
                if (in_sub(c, EU[R[t]]) == in_sub(c, EV[R[t]])) ok = 0;
            if (ok) return 1;
        }
        return 0;
    }
    for (int e = start; e < NE; e++) {
        R[depth] = e;
        REMOVED[e] = 1;
        int r = search(k, minside, depth + 1, e + 1);
        REMOVED[e] = 0;
        if (r) return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    int kmax = 5;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--kmax") && i + 1 < argc) kmax = atoi(argv[++i]);
        else { fprintf(stderr, "usage: zoo_cyc [--kmax K] < txt-graphs\n"); return 2; }
    }
    if (kmax > 7) kmax = 7;
    char name[128];
    int n;
    while (scanf("%127s %d", name, &n) == 2) {
        if (n > MAXN || n < 4) return 3;
        N = n;
        NE = 0;
        for (int u = 0; u < n; u++) {
            int a[3];
            if (scanf("%d %d %d", &a[0], &a[1], &a[2]) != 3) return 3;
            for (int i = 0; i < 3; i++) ADJ[u][i] = a[i];
        }
        for (int u = 0; u < n; u++)
            for (int i = 0; i < 3; i++) {
                int v = ADJ[u][i];
                if (v > u) {
                    EU[NE] = u;
                    EV[NE] = v;
                    AEDGE[u][i] = NE;
                    for (int j = 0; j < 3; j++)
                        if (ADJ[v][j] == u) AEDGE[v][j] = NE;
                    NE++;
                }
            }
        if (2 * NE != 3 * n) { fprintf(stderr, "%s: not a simple cubic graph\n", name); return 3; }
        memset(REMOVED, 0, sizeof(REMOVED));
        if (!bridges()) { fprintf(stderr, "%s: disconnected\n", name); return 3; }
        int lambda = 3;
        for (int k = 1; k <= 2; k++)
            if (search(k, 1, 0, 0)) { lambda = k; break; }
        int lc = 0;
        for (int k = 1; k <= kmax; k++)
            if (search(k, k, 0, 0)) { lc = k; break; }
        printf("CYC %s n=%d lambda=%d lambda_c=%d\n", name, n, lambda, lc);
        fflush(stdout);
    }
    return 0;
}
