/*
 * collab_zoo_ham.c  --  bitboard Hamiltonicity filter for cubic graphs on N <= 64 vertices (mission ZOO).
 *
 *   One machine word per vertex set: neighbourhoods, "free"/"unvisited" sets and frontiers are uint64_t,
 *   vertex selection is ctz, degree tests are popcount.  No heap, no hashing, no recursion on anything
 *   but the search itself.
 *
 *   Two INDEPENDENT exact methods:
 *     A  (matching side)  enumerate perfect matchings M; G is Hamiltonian iff some E \ M is a single cycle.
 *                         Early exit on the first Hamiltonian 2-factor (or count them all with --count).
 *     B  (path side)      Hamiltonian path a -> b in G - s for the three choices of the unused edge at s = 0,
 *                         depth-first with bitboard pruning (every unvisited vertex keeps >= 2 usable
 *                         neighbours, the target keeps >= 1, the unvisited set stays connected to the head).
 *   A decides every graph.  B is run on every graph that A calls non-Hamiltonian (and on all graphs with
 *   --b-all), so that every NONHAM line is certified by two different algorithms.
 *
 *   Input :  planar_code on stdin (plantri -d ...), or with --txt the text format "name n" + n lines "a b c".
 *   Output:  NONHAM g=<index> n=<n> adj=<hex, 3 bytes per vertex, input rotation order> pms=<#PM> b=<0|1|-1> bnodes=<k>
 *            ZOOHAM tag=.. graphs=.. nonham=.. ...     (summary; "b_disagree" must be 0)
 *
 * Build (no make):  cc -O3 -mcpu=native -o _collab_build/zoo_ham collab_zoo_ham.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t u64;
typedef uint8_t u8;
typedef long long i64;
#define MAXN 64

static int N;
static u8 ADJ[MAXN][3];
static u64 NB[MAXN];
static u64 ALL;

static int set_graph(int n, const u8 *adj) {
    if (n < 4 || n > MAXN || (n & 1)) return -1;
    N = n;
    ALL = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    for (int u = 0; u < n; u++) {
        NB[u] = 0;
        for (int i = 0; i < 3; i++) {
            int v = adj[3 * u + i];
            if (v >= n || v == u) return -2;
            ADJ[u][i] = (u8)v;
            if (NB[u] >> v & 1) return -4; /* multi-edge */
            NB[u] |= 1ULL << v;
        }
    }
    for (int u = 0; u < n; u++)
        for (int i = 0; i < 3; i++)
            if (!(NB[ADJ[u][i]] >> u & 1)) return -3; /* asymmetric */
    /* connectivity */
    u64 comp = 1, fr = 1;
    while (fr) {
        u64 nx = 0;
        while (fr) { int x = __builtin_ctzll(fr); fr &= fr - 1; nx |= NB[x]; }
        nx &= ~comp;
        comp |= nx;
        fr = nx;
    }
    if (comp != ALL) return -5;
    return 0;
}

/* ------------------------------------------------------------------ method A: perfect matchings */
static u8 MT[MAXN];
static i64 A_PMS, A_HAM;
static int A_COUNT_ALL;

static inline int a_is_ham(void) {
    int prev = 0, cur = (ADJ[0][0] != MT[0]) ? ADJ[0][0] : ADJ[0][1], len = 1;
    while (cur != 0) {
        const int a = ADJ[cur][0], b = ADJ[cur][1], m = MT[cur];
        int nx;
        if (a != m && a != prev) nx = a;
        else if (b != m && b != prev) nx = b;
        else nx = ADJ[cur][2];
        prev = cur;
        cur = nx;
        len++;
    }
    return len == N;
}

static int a_rec(u64 fre) {
    if (!fre) {
        A_PMS++;
        if (a_is_ham()) {
            A_HAM++;
            if (!A_COUNT_ALL) return 1;
        }
        return 0;
    }
    const int u = __builtin_ctzll(fre);
    const u64 f1 = fre & (fre - 1);
    u64 cand = NB[u] & f1;
    while (cand) {
        const int v = __builtin_ctzll(cand);
        cand &= cand - 1;
        const u64 f2 = f1 & ~(1ULL << v);
        u64 chk = (NB[u] | NB[v]) & f2;
        int ok = 1;
        while (chk) {
            const int w = __builtin_ctzll(chk);
            chk &= chk - 1;
            if (!(NB[w] & f2)) { ok = 0; break; }
        }
        if (!ok) continue;
        MT[u] = (u8)v;
        MT[v] = (u8)u;
        if (a_rec(f2)) return 1;
    }
    return 0;
}

/* ------------------------------------------------------------------ method B: path DFS */
static i64 B_NODES, B_LIMIT;
static int B_TARGET;

static inline int b_connected(int v, u64 U) { /* is U + {v} connected (U does not contain v)? */
    u64 rest = U, fr = 1ULL << v;
    while (fr) {
        u64 nx = 0;
        while (fr) { const int x = __builtin_ctzll(fr); fr &= fr - 1; nx |= NB[x]; }
        nx &= rest;
        rest &= ~nx;
        fr = nx;
    }
    return rest == 0;
}

static int b_dfs(int cur, u64 U) { /* U = unvisited vertices (contains the target); 1 found, 0 none, -1 budget */
    if (++B_NODES > B_LIMIT) return -1;
    const u64 tb = 1ULL << B_TARGET;
    if (U == tb) return (NB[cur] & tb) ? 1 : 0;
    u64 cand = NB[cur] & U & ~tb;
    while (cand) {
        const int v = __builtin_ctzll(cand);
        cand &= cand - 1;
        const u64 U2 = U & ~(1ULL << v);
        u64 chk = NB[cur] & U2; /* the other unvisited neighbours of cur just lost cur */
        int ok = 1;
        while (chk) {
            const int w = __builtin_ctzll(chk);
            chk &= chk - 1;
            const int av = __builtin_popcountll(NB[w] & U); /* usable = unvisited or the new head v (both in U) */
            if (av < ((w == B_TARGET) ? 1 : 2)) { ok = 0; break; }
        }
        if (!ok) continue;
        if (!b_connected(v, U2)) continue;
        const int r = b_dfs(v, U2);
        if (r) return r;
    }
    return 0;
}

static int b_run(i64 limit) { /* 1 Hamiltonian, 0 non-Hamiltonian (exhaustive), -1 budget */
    B_NODES = 0;
    B_LIMIT = limit;
    for (int ex = 0; ex < 3; ex++) { /* the edge at vertex 0 that the cycle does NOT use */
        const int a = ADJ[0][(ex + 1) % 3], b = ADJ[0][(ex + 2) % 3];
        const u64 U = ALL & ~1ULL & ~(1ULL << a);
        B_TARGET = b;
        u64 chk = U;
        int ok = 1;
        while (chk) {
            const int w = __builtin_ctzll(chk);
            chk &= chk - 1;
            const int av = __builtin_popcountll(NB[w] & (U | (1ULL << a)));
            if (av < ((w == b) ? 1 : 2)) { ok = 0; break; }
        }
        if (!ok) continue;
        const int r = b_dfs(a, U);
        if (r) return r;
    }
    return 0;
}

/* ------------------------------------------------------------------ I/O */
static int read_pc(FILE *f, u8 *adj) {
    int c = fgetc(f);
    if (c == EOF) return 0;
    if (c == '>') {
        int d;
        while ((d = fgetc(f)) != EOF && d != '<') { }
        d = fgetc(f);
        c = fgetc(f);
        if (c == EOF) return 0;
    }
    int n = c;
    if (n == 0) return -1;
    for (int u = 0; u < n; u++) {
        int k = 0, x;
        while ((x = fgetc(f)) != EOF && x != 0) {
            if (k >= 3 || u >= MAXN) return -1;
            adj[3 * u + k++] = (u8)(x - 1);
        }
        if (k != 3) return -1;
    }
    return n;
}

static int read_txt(FILE *f, u8 *adj, char *name) {
    int n;
    if (fscanf(f, "%127s %d", name, &n) != 2) return 0;
    if (n > MAXN || n < 4) return -1;
    for (int u = 0; u < n; u++) {
        int a, b, c;
        if (fscanf(f, "%d %d %d", &a, &b, &c) != 3) return -1;
        adj[3 * u] = (u8)a;
        adj[3 * u + 1] = (u8)b;
        adj[3 * u + 2] = (u8)c;
    }
    return n;
}

int main(int argc, char **argv) {
    int fmt_txt = 0, b_all = 0, no_b = 0, verbose = 0;
    i64 blimit = 4000000000LL, progress = 0;
    const char *tag = "";
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--txt")) fmt_txt = 1;
        else if (!strcmp(argv[i], "--count")) A_COUNT_ALL = 1;
        else if (!strcmp(argv[i], "--b-all")) b_all = 1;
        else if (!strcmp(argv[i], "--no-b")) no_b = 1;
        else if (!strcmp(argv[i], "--verbose")) verbose = 1;
        else if (!strcmp(argv[i], "--blimit") && i + 1 < argc) blimit = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--progress") && i + 1 < argc) progress = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--tag") && i + 1 < argc) tag = argv[++i];
        else {
            fprintf(stderr, "usage: zoo_ham [--txt] [--count] [--b-all] [--no-b] [--verbose] [--blimit K] [--progress K] [--tag S] < graphs\n");
            return 2;
        }
    }
    static u8 adj[3 * 256];
    char name[128] = "";
    i64 g = 0, bad = 0, nonham = 0, pms_total = 0, b_runs = 0, b_disagree = 0, b_budget = 0, b_nodes_total = 0, b_nodes_max = 0;
    i64 ham_cycles_total = 0;
    int nmin = 1 << 30, nmax = 0;
    clock_t t0 = clock();
    for (;;) {
        int n = fmt_txt ? read_txt(stdin, adj, name) : read_pc(stdin, adj);
        if (n == 0) break;
        if (n < 0) {
            fprintf(stderr, "input error after graph %lld\n", g);
            return 3;
        }
        g++;
        int rc = set_graph(n, adj);
        if (rc) {
            bad++;
            fprintf(stderr, "graph %lld rejected (code %d)\n", g, rc);
            continue;
        }
        if (n < nmin) nmin = n;
        if (n > nmax) nmax = n;
        A_PMS = A_HAM = 0;
        a_rec(ALL);
        pms_total += A_PMS;
        ham_cycles_total += A_HAM;
        int a_ham = A_HAM > 0, bres = -2;
        if (!no_b && (b_all || !a_ham)) {
            bres = b_run(blimit);
            b_runs++;
            b_nodes_total += B_NODES;
            if (B_NODES > b_nodes_max) b_nodes_max = B_NODES;
            if (bres < 0) b_budget++;
            else if (bres != a_ham) b_disagree++;
        }
        if (!a_ham) {
            nonham++;
            printf("NONHAM g=%lld n=%d adj=", g, n);
            for (int i = 0; i < 3 * n; i++) printf("%02x", adj[i]);
            printf(" pms=%lld b=%d bnodes=%lld%s%s\n", A_PMS, bres, bres == -2 ? 0 : B_NODES, fmt_txt ? " name=" : "", fmt_txt ? name : "");
        }
        if (verbose)
            printf("GRAPH g=%lld %s n=%d ham=%d %s=%lld pms=%lld b=%d bnodes=%lld\n", g, fmt_txt ? name : tag, n, a_ham,
                   A_COUNT_ALL ? "n_ham" : "first_ham_found", A_HAM, A_PMS, bres, bres == -2 ? 0 : B_NODES);
        if (progress && g % progress == 0) {
            fprintf(stderr, "[%s] graphs=%lld nonham=%lld t=%.1fs\n", tag, g, nonham, (double)(clock() - t0) / CLOCKS_PER_SEC);
            fflush(stdout);
        }
    }
    printf("ZOOHAM tag=%s graphs=%lld rejected=%lld n=[%d,%d] nonham=%lld pms_enumerated=%lld%s b_runs=%lld b_disagree=%lld "
           "b_budget=%lld b_nodes=%lld b_maxnodes=%lld secs=%.2f\n",
           tag, g, bad, g ? nmin : 0, nmax, nonham, pms_total, A_COUNT_ALL ? " (count mode)" : "", b_runs, b_disagree, b_budget,
           b_nodes_total, b_nodes_max, (double)(clock() - t0) / CLOCKS_PER_SEC);
    if (A_COUNT_ALL) printf("HAMCYCLES tag=%s total=%lld\n", tag, ham_cycles_total);
    return (b_disagree || bad) ? 4 : 0;
}
