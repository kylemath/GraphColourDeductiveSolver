/*
 * collab_zoo_cubicgen.c  --  ALL connected simple cubic graphs on n vertices (n <= 20 in practice n <= 18),
 *                             exactly one per isomorphism class.  Used for the "where does planarity matter"
 *                             control census of mission ZOO (no nauty/geng on this machine).
 *
 *   Method: a BFS labelling of a connected cubic graph = root gets label 0, vertices are processed in label
 *   order and the still unlabelled neighbours of the processed vertex get the next labels.  The BFS code is
 *   the list of sorted neighbour-label triples.  We generate every BFS-labelled graph exactly once (vertex u
 *   picks its missing neighbours among already discovered later vertices with a free stub and fresh
 *   vertices) and keep it iff its code is the lexicographic MINIMUM over all BFS labellings of the same
 *   graph (all roots, all child orders; early abort on the first differing row).
 *
 *   Self-check: the counts must be 1, 2, 5, 19, 85, 509, 4060, 41301 for n = 4, 6, ..., 18 (OEIS A002851).
 *
 *   Output: one line per graph: 3n adjacency bytes in hex (sorted neighbour lists);  last line "CUBICGEN n=.. graphs=.."
 * Build:  cc -O3 -mcpu=native -o _collab_zoo_build/zoo_cubicgen collab_zoo_cubicgen.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 24
static int N;
static int A[MAXN][3], DEG[MAXN];
static long long NGRAPH, NLEAF, AUTSUM;

/* ---- canonicity test --------------------------------------------------------------------------------- */
static int LAB[MAXN], INV[MAXN];
static long long NAUT;

/* -1: a strictly smaller code exists (candidate is not canonical); 0: none found in this branch */
static int canon_rec(int k, int next) {
    if (k == N) { NAUT++; return 0; }
    const int v = INV[k];
    int old[3], no = 0, nw[3], nn = 0;
    for (int i = 0; i < 3; i++) {
        int w = A[v][i];
        if (LAB[w] >= 0) old[no++] = LAB[w];
        else nw[nn++] = w;
    }
    for (int i = 1; i < no; i++) /* insertion sort */
        for (int j = i; j > 0 && old[j] < old[j - 1]; j--) { int t = old[j]; old[j] = old[j - 1]; old[j - 1] = t; }
    int row[3];
    for (int i = 0; i < no; i++) row[i] = old[i];
    for (int i = 0; i < nn; i++) row[no + i] = next + i;
    for (int i = 0; i < 3; i++) {
        if (row[i] < A[k][i]) return -1;
        if (row[i] > A[k][i]) return 0;
    }
    if (nn == 0) return canon_rec(k + 1, next);
    if (nn == 1) {
        LAB[nw[0]] = next; INV[next] = nw[0];
        int r = canon_rec(k + 1, next + 1);
        LAB[nw[0]] = -1;
        return r;
    }
    static const int P2[2][2] = {{0, 1}, {1, 0}};
    static const int P3[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
    const int np = (nn == 2) ? 2 : 6;
    for (int p = 0; p < np; p++) {
        for (int i = 0; i < nn; i++) {
            int w = nw[(nn == 2) ? P2[p][i] : P3[p][i]];
            LAB[w] = next + i;
            INV[next + i] = w;
        }
        int r = canon_rec(k + 1, next + nn);
        for (int i = 0; i < nn; i++) LAB[nw[i]] = -1;
        if (r < 0) return -1;
    }
    return 0;
}

static int is_canonical(void) {
    NAUT = 0;
    for (int r = 0; r < N; r++) {
        for (int u = 0; u < N; u++) LAB[u] = -1;
        LAB[r] = 0;
        INV[0] = r;
        if (canon_rec(0, 1) < 0) return 0;
    }
    return 1;
}

/* ---- generation ---------------------------------------------------------------------------------------- */
static void emit(void) {
    NGRAPH++;
    AUTSUM += NAUT;
    for (int u = 0; u < N; u++) printf("%02x%02x%02x", A[u][0], A[u][1], A[u][2]);
    printf("\n");
}

static void gen(int u, int next);

/* choose `need` more neighbours for u: first among discovered later vertices c >= from (free stub), then fresh ones */
static void choose(int u, int next, int from, int need) {
    if (need == 0) { gen(u + 1, next); return; }
    /* option: all remaining `need` neighbours are fresh vertices */
    if (next + need <= N) {
        for (int i = 0; i < need; i++) {
            int w = next + i;
            A[u][DEG[u]++] = w;
            A[w][DEG[w]++] = u;
        }
        gen(u + 1, next + need);
        for (int i = need - 1; i >= 0; i--) {
            int w = next + i;
            DEG[w]--;
            DEG[u]--;
        }
    }
    /* option: next neighbour is a discovered later vertex w >= from */
    for (int w = from; w < next; w++) {
        if (DEG[w] >= 3) continue;
        A[u][DEG[u]++] = w;
        A[w][DEG[w]++] = u;
        choose(u, next, w + 1, need - 1);
        DEG[w]--;
        DEG[u]--;
    }
}

static void gen(int u, int next) {
    if (u == N) {
        NLEAF++;
        if (is_canonical()) emit();
        return;
    }
    if (u >= next) return; /* frontier exhausted: would be disconnected */
    /* stub count feasibility: free stubs of discovered vertices > u must not exceed what can still be matched */
    choose(u, next, u + 1, 3 - DEG[u]);
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: zoo_cubicgen n\n"); return 2; }
    N = atoi(argv[1]);
    if (N < 4 || N > MAXN || (N & 1)) { fprintf(stderr, "n must be even, 4..%d\n", MAXN); return 2; }
    memset(DEG, 0, sizeof(DEG));
    gen(0, 1);
    printf("CUBICGEN n=%d graphs=%lld leaves=%lld aut_labelings_sum=%lld\n", N, NGRAPH, NLEAF, AUTSUM);
    return 0;
}
