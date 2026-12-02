/*
 * collab_sat_kernel.c -- native byte/bit-level kernel of the SAT lane ("sat" prefix) for Step 5.
 *
 * It shares NO code with collab_s5engine.c.  Its job is to make the exact SAT procedure of
 * collab_sat_step5.py usable at volume: almost every state of a large graph is a YES instance, and a YES
 * instance only needs a WITNESS (one alternating cycle A with n_odd(M^A) <= target), which can be found by
 * much cheaper means than a SAT call and then checked independently.  Only what falls through this funnel
 * (and every NO answer) goes to the SAT solver.
 *
 *   tier 0  "probe"   : a pool of Tait matchings T (n_odd(T) = 0, produced by SAT + native Kempe walk).
 *                       D = M xor T is decomposed into alternating cycles; each component is evaluated by a
 *                       local re-trace of the 2-factor.  ~1 microsecond per pool entry.
 *   tier 1  "iddfs"   : iterative-deepening DFS over alternating cycles, shortest first, with a
 *                       distance-to-start length bound (the shared engine has none) -> shortest witness.
 *   verify            : sk_verify_cycle() re-checks a witness from scratch with its own local arrays
 *                       (simple, alternating, full re-trace of the new 2-factor).  Every YES of the funnel
 *                       passes through it.
 *   batch             : random walk on the perfect-matching polytope + tight filter + 64-bit state hashing
 *                       (distinct states) + funnel, all inside one C call (no Python in the loop).
 *
 * Conventions: graph = N <= 256 vertices, 3 neighbour bytes each; matching = 1 byte per vertex (mate);
 * a cycle is the vertex list [s, M(s), x, M(x), ...] (same as collab_s5.flip).
 *
 * Build (no make):  cc -O3 -mcpu=native -fPIC -shared -o libsatk.dylib collab_sat_kernel.c
 */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 256
#define MAXPOOL 512
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef long long i64;

/* ------------------------------------------------------------------ graph */
static int N;
static u8 ADJ[MAXN][4];
static u8 REV[MAXN][4];
static u8 DIST[MAXN][MAXN];

static u8 POOL[MAXPOOL][MAXN]; /* matched slot per vertex */
static int POOLN, POOL_ROT;

static u64 *HT;
static u64 HT_MASK, HT_COUNT, GRAPH_H;

int sk_set_graph(int n, const u8 *adj) {
    if (n < 4 || n > MAXN || (n & 1)) return -1;
    N = n;
    for (int u = 0; u < n; u++)
        for (int i = 0; i < 3; i++) ADJ[u][i] = adj[3 * u + i];
    for (int u = 0; u < n; u++)
        for (int i = 0; i < 3; i++) {
            int v = ADJ[u][i];
            if (v >= n || v == u) return -2;
            for (int k = 0; k < i; k++)
                if (ADJ[u][k] == v) return -4;
            int j = -1;
            for (int k = 0; k < 3; k++)
                if (ADJ[v][k] == u) j = k;
            if (j < 0) return -3;
            REV[u][i] = (u8)j;
        }
    static u8 q[MAXN];
    for (int s = 0; s < n; s++) {
        u8 *d = DIST[s];
        memset(d, 255, (size_t)n);
        int qh = 0, qt = 0;
        d[s] = 0;
        q[qt++] = (u8)s;
        while (qh < qt) {
            int u = q[qh++];
            for (int i = 0; i < 3; i++) {
                int v = ADJ[u][i];
                if (d[v] == 255) {
                    d[v] = (u8)(d[u] + 1);
                    q[qt++] = (u8)v;
                }
            }
        }
        if (qt != n) return -5;
    }
    POOLN = 0;
    POOL_ROT = 0;
    GRAPH_H = 0xCBF29CE484222325ULL ^ (u64)n; /* states of different graphs never collide on purpose */
    for (int u = 0; u < n; u++)
        for (int i = 0; i < 3; i++) GRAPH_H = (GRAPH_H ^ ADJ[u][i]) * 0x100000001B3ULL;
    return 0;
}

/* ------------------------------------------------------------------ state */
static u8 MS[MAXN], MATE[MAXN], MSW[MAXN], CID[MAXN], ISODD[MAXN];
static u16 CLEN[MAXN];
static int NC, NODD;

static inline int other1(int m) { return m == 2 ? 0 : m + 1; }
static inline int other2(int m) { return m == 0 ? 2 : m - 1; }

/* cycles of the 2-factor E \ M (M given by matched slots) */
static int trace(const u8 *ms, u8 *cid, u16 *clen, int *nodd_out) {
    int nc = 0, nodd = 0;
    memset(cid, 0xFF, (size_t)N);
    for (int s = 0; s < N; s++) {
        if (cid[s] != 0xFF) continue;
        int len = 1, prev = s, cur = ADJ[s][other1(ms[s])];
        cid[s] = (u8)nc;
        while (cur != s) {
            cid[cur] = (u8)nc;
            len++;
            int a = ADJ[cur][other1(ms[cur])];
            int nx = (a == prev) ? ADJ[cur][other2(ms[cur])] : a;
            prev = cur;
            cur = nx;
        }
        clen[nc] = (u16)len;
        nodd += len & 1;
        nc++;
    }
    *nodd_out = nodd;
    return nc;
}

static void refresh(void) {
    NC = trace(MS, CID, CLEN, &NODD);
    for (int u = 0; u < N; u++) {
        MATE[u] = ADJ[u][MS[u]];
        ISODD[u] = (u8)(CLEN[CID[u]] & 1);
    }
    memcpy(MSW, MS, (size_t)N);
}

static int mate_to_slots(const u8 *mate, u8 *ms) {
    for (int u = 0; u < N; u++) {
        int v = mate[u], i = -1;
        if (v >= N) return -1;
        for (int k = 0; k < 3; k++)
            if (ADJ[u][k] == v) i = k;
        if (i < 0 || mate[v] != u) return -1;
        ms[u] = (u8)i;
    }
    return 0;
}

int sk_load(const u8 *mate) {
    if (mate_to_slots(mate, MS)) return -1;
    refresh();
    return 0;
}

/* tight <=> every odd cycle is joined to ANOTHER odd cycle by a (necessarily matched) edge  <=> d_odd == n_odd */
static int is_tight(void) {
    static u8 ok[MAXN];
    if (!NODD) return 0;
    memset(ok, 0, (size_t)NC);
    for (int u = 0; u < N; u++)
        if (ISODD[u]) {
            int v = MATE[u];
            if (ISODD[v] && CID[v] != CID[u]) ok[CID[u]] = 1;
        }
    for (int c = 0; c < NC; c++)
        if ((CLEN[c] & 1) && !ok[c]) return 0;
    return 1;
}

/* d_odd = sum over odd cycles of the distance to the nearest other odd cycle (multi-source BFS per odd cycle) */
static int d_odd(void) {
    static u8 dist[MAXN], q[MAXN];
    int total = 0;
    for (int c = 0; c < NC; c++) {
        if (!(CLEN[c] & 1)) continue;
        memset(dist, 255, (size_t)N);
        int qh = 0, qt = 0, best = -1;
        for (int u = 0; u < N; u++)
            if (CID[u] == c) {
                dist[u] = 0;
                q[qt++] = (u8)u;
            }
        while (qh < qt && best < 0) {
            int u = q[qh++];
            for (int i = 0; i < 3; i++) {
                int v = ADJ[u][i];
                if (dist[v] != 255) continue;
                dist[v] = (u8)(dist[u] + 1);
                if (ISODD[v]) { /* v lies on another odd cycle (own cycle has dist 0) */
                    best = dist[v];
                    break;
                }
                q[qt++] = (u8)v;
            }
        }
        if (best < 0) return -1; /* single odd cycle: impossible (n_odd is even) */
        total += best;
    }
    return total;
}

/* (n_odd, d_odd, n_cyc, tight) */
int sk_potential(const u8 *mate, int *out4) {
    if (sk_load(mate)) return -1;
    out4[0] = NODD;
    out4[1] = NODD ? d_odd() : 0;
    out4[2] = NC;
    out4[3] = is_tight();
    return 0;
}

/* ------------------------------------------------------------------ independent witness checker
   returns n_odd(M ^ A) >= 0, or -1 if mate is not a perfect matching / cyc is not a simple M-alternating cycle.
   Uses only local arrays and the graph tables. */
int sk_verify_cycle(const u8 *mate, const u8 *cyc, int len) {
    u8 m2[MAXN], seen[MAXN];
    if (len < 4 || (len & 1) || len > N) return -1;
    for (int u = 0; u < N; u++) {
        int v = mate[u], ok = 0;
        if (v >= N || mate[v] != u) return -1;
        for (int k = 0; k < 3; k++) ok |= (ADJ[u][k] == v);
        if (!ok) return -1;
    }
    memset(seen, 0, (size_t)N);
    for (int t = 0; t < len; t++) {
        int a = cyc[t], b = cyc[(t + 1 == len) ? 0 : t + 1], adjacent = 0;
        if (a >= N || seen[a]) return -1;
        seen[a] = 1;
        for (int k = 0; k < 3; k++) adjacent |= (ADJ[a][k] == b);
        if (!adjacent) return -1;
        if ((t & 1) == 0) {
            if (mate[a] != b) return -1; /* even position: matched edge */
        } else {
            if (mate[a] == b) return -1; /* odd position: unmatched edge */
        }
    }
    memcpy(m2, mate, (size_t)N);
    for (int t = 1; t < len; t += 2) {
        int a = cyc[t], b = cyc[(t + 1 == len) ? 0 : t + 1];
        m2[a] = (u8)b;
        m2[b] = (u8)a;
    }
    for (int u = 0; u < N; u++)
        if (m2[m2[u]] != u) return -1;
    memset(seen, 0, (size_t)N);
    int nodd = 0;
    for (int s = 0; s < N; s++) {
        if (seen[s]) continue;
        int l = 0, prev = -1, cur = s;
        while (!seen[cur]) {
            seen[cur] = 1;
            l++;
            int nx = -1;
            for (int k = 0; k < 3; k++) {
                int w = ADJ[cur][k];
                if (w != m2[cur] && w != prev) {
                    nx = w;
                    break;
                }
            }
            if (nx < 0) { /* both non-matching neighbours equal prev is impossible in a simple graph */
                return -1;
            }
            prev = cur;
            cur = nx;
        }
        if (cur != s) return -1;
        nodd += l & 1;
    }
    return nodd;
}

/* ------------------------------------------------------------------ evaluation of one flip by local re-trace */
static u32 VSTAMP[MAXN], VSTAMP_CUR, CSTAMP[MAXN], CSTAMP_CUR;

/* MSW already holds the flipped slots on the vertices of cyc; returns n_odd(M ^ A) */
static inline int eval_flipped(const u8 *cyc, int len) {
    int odd_touched = 0, on = 0;
    CSTAMP_CUR++;
    for (int p = 0; p < len; p++) {
        int c = CID[cyc[p]];
        if (CSTAMP[c] != CSTAMP_CUR) {
            CSTAMP[c] = CSTAMP_CUR;
            odd_touched += CLEN[c] & 1;
        }
    }
    VSTAMP_CUR++;
    for (int p = 0; p < len; p++) {
        int s = cyc[p];
        if (VSTAMP[s] == VSTAMP_CUR) continue;
        int l = 1, prev = s, c = ADJ[s][other1(MSW[s])];
        VSTAMP[s] = VSTAMP_CUR;
        while (c != s) {
            VSTAMP[c] = VSTAMP_CUR;
            l++;
            int a = ADJ[c][other1(MSW[c])];
            int nx = (a == prev) ? ADJ[c][other2(MSW[c])] : a;
            prev = c;
            c = nx;
        }
        on += l & 1;
    }
    return NODD - odd_touched + on;
}

/* ------------------------------------------------------------------ tier 0: pool probe */
int sk_pool_clear(void) {
    POOLN = 0;
    return 0;
}
int sk_pool_size(void) { return POOLN; }
int sk_pool_add(const u8 *mate) {
    if (POOLN >= MAXPOOL) return -2;
    if (mate_to_slots(mate, POOL[POOLN])) return -1;
    POOLN++;
    return POOLN;
}
int sk_pool_get(int idx, u8 *mate_out) {
    if (idx < 0 || idx >= POOLN) return -1;
    for (int u = 0; u < N; u++) mate_out[u] = ADJ[u][POOL[idx][u]];
    return 0;
}

static u64 RNG = 88172645463325252ULL;
static inline u64 rnd(void) {
    RNG ^= RNG >> 12;
    RNG ^= RNG << 25;
    RNG ^= RNG >> 27;
    return RNG * 2685821657736338717ULL;
}
void sk_seed(u64 seed) {
    RNG = seed * 0x9E3779B97F4A7C15ULL + 0x1234567ULL;
    if (!RNG) RNG = 88172645463325252ULL;
    for (int k = 0; k < 8; k++) rnd();
}

/* Kempe walk on Tait matchings: T has only even cycles; 2-colour every cycle of E \ T with a random phase;
   the colour class containing the "a" edges is again a Tait matching (its complement = T + other class, all
   bicoloured cycles are even).  Adds `count` matchings derived from pool[base]; returns the new pool size. */
int sk_pool_kempe(int base, int count) {
    static u8 cur[MAXN], nxt[MAXN], cid[MAXN];
    static u16 clen[MAXN];
    if (base < 0 || base >= POOLN) return -1;
    memcpy(cur, POOL[base], (size_t)N);
    for (int it = 0; it < count && POOLN < MAXPOOL; it++) {
        int nodd, nc = trace(cur, cid, clen, &nodd);
        (void)nc;
        if (nodd) return -3;
        static u8 done[MAXN];
        memset(done, 0, (size_t)N);
        for (int s = 0; s < N; s++) {
            if (done[s]) continue;
            /* walk the cycle through s; its edges alternately get colour a (-> matched in nxt) and b */
            int prev = s, pslot = other1(cur[s]), c = ADJ[s][pslot];
            int take = (int)(rnd() & 1);
            done[s] = 1;
            for (;;) { /* current edge: prev -> c through slot pslot of prev */
                if (take) {
                    nxt[prev] = (u8)pslot;
                    nxt[c] = REV[prev][pslot];
                }
                take ^= 1;
                if (c == s) break;
                done[c] = 1;
                int sl = other1(cur[c]);
                if (ADJ[c][sl] == prev) sl = other2(cur[c]);
                prev = c;
                pslot = sl;
                c = ADJ[c][sl];
            }
        }
        /* nxt is a perfect matching (each vertex gets exactly one a-edge on its even cycle) */
        int nodd2;
        trace(nxt, cid, clen, &nodd2);
        if (nodd2) return -4;
        memcpy(POOL[POOLN++], nxt, (size_t)N);
        memcpy(cur, nxt, (size_t)N);
    }
    return POOLN;
}

static u32 PSEEN[MAXN], PSEEN_CUR;
static i64 PROBE_TRIES;

/* state must be loaded.  returns 1 and the witness if some component of M xor T (T in pool) reaches the target */
static int probe(int target, u8 *wit, int *witlen, int *wit_nodd) {
    static u8 comp[MAXN];
    for (int pi = 0; pi < POOLN; pi++) {
        int p = pi + POOL_ROT;
        if (p >= POOLN) p -= POOLN;
        const u8 *T = POOL[p];
        PSEEN_CUR++;
        PROBE_TRIES++;
        for (int s = 0; s < N; s++) {
            if (T[s] == MS[s] || PSEEN[s] == PSEEN_CUR) continue;
            int len = 0, cur = s;
            do {
                int x = MATE[cur];
                comp[len++] = (u8)cur;
                comp[len++] = (u8)x;
                PSEEN[cur] = PSEEN[x] = PSEEN_CUR;
                MSW[cur] = T[cur];
                MSW[x] = T[x];
                cur = ADJ[x][T[x]];
            } while (cur != s);
            int k2 = eval_flipped(comp, len);
            for (int t = 0; t < len; t++) MSW[comp[t]] = MS[comp[t]];
            if (k2 <= target) {
                memcpy(wit, comp, (size_t)len);
                *witlen = len;
                *wit_nodd = k2;
                POOL_ROT = p; /* a pool entry that just worked is tried first next time */
                return 1;
            }
        }
    }
    return 0;
}

int sk_probe(const u8 *mate, int target, u8 *wit, int *witlen, int *wit_nodd) {
    if (sk_load(mate)) return -1;
    return probe(target, wit, witlen, wit_nodd);
}

/* ------------------------------------------------------------------ tier 1: iterative-deepening DFS */
static u8 USED[MAXN], ALLOWED[MAXN], PATH[MAXN], TOUCH[MAXN];
static int PLEN, MAXLEN, START, ODD_TOUCHED, NEED_TOUCH, TARGET, COUNT_MODE;
static i64 NODES, NODE_LIMIT, COUNT;
static int STOP, UNDEC, FOUND;
static u8 WIT[MAXN];
static int WITLEN, WIT_NODD;

static void closure(int cur, int slot) {
    u8 sv_cur = MSW[cur], sv_st = MSW[START];
    MSW[cur] = (u8)slot;
    MSW[START] = REV[cur][slot];
    int k2 = eval_flipped(PATH, PLEN);
    MSW[cur] = sv_cur;
    MSW[START] = sv_st;
    if (k2 <= TARGET) {
        if (COUNT_MODE) {
            COUNT++;
        } else {
            FOUND = 1;
            WITLEN = PLEN;
            WIT_NODD = k2;
            memcpy(WIT, PATH, (size_t)PLEN);
            STOP = 1;
        }
    }
}

static void dfs(int cur) {
    if (++NODES > NODE_LIMIT) {
        STOP = 1;
        UNDEC = 1;
        return;
    }
    const int m = MS[cur];
    for (int t = 0; t < 2; t++) {
        const int i = t ? other2(m) : other1(m);
        const int nb = ADJ[cur][i];
        if (nb == START) {
            if (PLEN >= 4 && ODD_TOUCHED >= NEED_TOUCH) {
                closure(cur, i);
                if (STOP) return;
            }
            continue;
        }
        if (USED[nb] || !ALLOWED[nb]) continue;
        const int mm = MATE[nb];
        if (USED[mm] || !ALLOWED[mm]) continue;
        /* from mm the cycle returns to START along an odd number r >= dist(mm, START) of edges, adding r - 1
           vertices: total length >= PLEN + 2 + (r_min - 1) */
        const int rmin = DIST[mm][START] | 1;
        if (PLEN + 1 + rmin > MAXLEN) continue;
        USED[nb] = USED[mm] = 1;
        PATH[PLEN++] = (u8)nb;
        PATH[PLEN++] = (u8)mm;
        MSW[cur] = (u8)i;
        MSW[nb] = REV[cur][i];
        const int c1 = CID[nb], c2 = CID[mm];
        int dodd = 0;
        if (TOUCH[c1]++ == 0) dodd += CLEN[c1] & 1;
        if (TOUCH[c2]++ == 0) dodd += CLEN[c2] & 1;
        ODD_TOUCHED += dodd;
        dfs(mm);
        ODD_TOUCHED -= dodd;
        TOUCH[c1]--;
        TOUCH[c2]--;
        MSW[cur] = MS[cur];
        MSW[nb] = MS[nb];
        PLEN -= 2;
        USED[nb] = USED[mm] = 0;
        if (STOP) return;
    }
}

/* all alternating cycles of length <= MAXLEN whose lowest-ranked odd-cycle vertex is the start, each once */
static void run_all_starts(void) {
    memset(ALLOWED, 1, (size_t)N);
    memset(USED, 0, (size_t)N);
    memset(TOUCH, 0, (size_t)N);
    for (int s = 0; s < N && !STOP; s++) {
        if (!ISODD[s]) continue;
        const int ms = MATE[s];
        if (ALLOWED[ms]) {
            START = s;
            USED[s] = USED[ms] = 1;
            PATH[0] = (u8)s;
            PATH[1] = (u8)ms;
            PLEN = 2;
            const int c1 = CID[s], c2 = CID[ms];
            TOUCH[c1]++;
            TOUCH[c2]++;
            ODD_TOUCHED = (CLEN[c1] & 1) + ((c2 != c1) ? (CLEN[c2] & 1) : 0);
            dfs(ms);
            TOUCH[c1]--;
            TOUCH[c2]--;
            USED[s] = USED[ms] = 0;
        }
        ALLOWED[s] = 0;
    }
}

/* shortest witness by iterative deepening.  returns its length (>= 4), 0 if NO alternating cycle of length
   <= max_len reaches the target (exhaustive up to max_len), -1 if the node budget ran out.
   Only meaningful for target < n_odd (the cycle must then touch >= n_odd - target odd cycles). */
static int iddfs(int target, int max_len, i64 budget, i64 *nodes_out) {
    i64 tot = 0;
    TARGET = target;
    NEED_TOUCH = NODD - target;
    if (NEED_TOUCH < 1) NEED_TOUCH = 1;
    COUNT_MODE = 0;
    if (max_len <= 0 || max_len > N) max_len = N;
    for (int L = 4; L <= max_len; L += 2) {
        NODES = 0;
        NODE_LIMIT = budget - tot;
        STOP = UNDEC = FOUND = 0;
        MAXLEN = L;
        run_all_starts();
        tot += NODES;
        if (FOUND || UNDEC) break;
    }
    if (nodes_out) *nodes_out = tot;
    if (FOUND) return WITLEN;
    return UNDEC ? -1 : 0;
}

int sk_iddfs(const u8 *mate, int target, int max_len, i64 budget, u8 *wit, int *wit_nodd, i64 *nodes_out) {
    if (sk_load(mate)) return -2;
    int r = iddfs(target, max_len, budget, nodes_out);
    if (r > 0) {
        memcpy(wit, WIT, (size_t)WITLEN);
        *wit_nodd = WIT_NODD;
    }
    return r;
}

/* number of alternating cycles of length <= max_len (touching an odd cycle) with n_odd(M^A) <= target;
   -1 if the budget ran out, -2 bad input */
i64 sk_count(const u8 *mate, int target, int max_len, i64 budget, i64 *nodes_out) {
    if (sk_load(mate)) return -2;
    TARGET = target;
    NEED_TOUCH = NODD - target;
    if (NEED_TOUCH < 1) NEED_TOUCH = 1;
    COUNT_MODE = 1;
    COUNT = 0;
    NODES = 0;
    NODE_LIMIT = budget;
    STOP = UNDEC = FOUND = 0;
    MAXLEN = (max_len <= 0 || max_len > N) ? N : max_len;
    run_all_starts();
    COUNT_MODE = 0;
    if (nodes_out) *nodes_out = NODES;
    return UNDEC ? -1 : COUNT;
}

/* ------------------------------------------------------------------ random walk on the matching polytope */
static u8 RW_USED[MAXN], RW_PATH[MAXN];
static int RW_LEN, RW_MAX, RW_START;
static i64 RW_BUDGET;

static int rw_dfs(int cur) {
    if (--RW_BUDGET < 0) return 0;
    const int m = MS[cur];
    const int first = (int)(rnd() & 1);
    for (int t = 0; t < 2; t++) {
        const int i = (t ^ first) ? other2(m) : other1(m);
        const int nb = ADJ[cur][i];
        if (nb == RW_START) {
            if (RW_LEN >= 4) return 1;
            continue;
        }
        if (RW_USED[nb]) continue;
        const int mm = ADJ[nb][MS[nb]];
        if (RW_USED[mm]) continue;
        const int rmin = DIST[mm][RW_START] | 1;
        if (RW_LEN + 1 + rmin > RW_MAX) continue;
        RW_USED[nb] = RW_USED[mm] = 1;
        RW_PATH[RW_LEN++] = (u8)nb;
        RW_PATH[RW_LEN++] = (u8)mm;
        if (rw_dfs(mm)) return 1;
        RW_LEN -= 2;
        RW_USED[nb] = RW_USED[mm] = 0;
    }
    return 0;
}

/* one random flip on MS (cycle length <= max_len); returns 1 if a flip happened.  MATE/CID are NOT refreshed. */
static int walk_step(int max_len) {
    const int s = (int)(rnd() % (u64)N);
    memset(RW_USED, 0, (size_t)N);
    RW_START = s;
    RW_MAX = max_len;
    RW_BUDGET = 20000;
    const int ms = ADJ[s][MS[s]];
    RW_USED[s] = RW_USED[ms] = 1;
    RW_PATH[0] = (u8)s;
    RW_PATH[1] = (u8)ms;
    RW_LEN = 2;
    if (!rw_dfs(ms)) return 0;
    for (int t = 1; t < RW_LEN; t += 2) {
        const int a = RW_PATH[t], b = RW_PATH[(t + 1 == RW_LEN) ? 0 : t + 1];
        for (int k = 0; k < 3; k++) {
            if (ADJ[a][k] == b) MS[a] = (u8)k;
            if (ADJ[b][k] == a) MS[b] = (u8)k;
        }
    }
    return 1;
}

int sk_walk(u8 *mate, int steps, int max_len, u64 seed) {
    if (sk_load(mate)) return -1;
    sk_seed(seed);
    if (max_len < 4 || max_len > N) max_len = N;
    int done = 0;
    for (int st = 0; st < steps; st++) done += walk_step(max_len);
    for (int u = 0; u < N; u++) mate[u] = ADJ[u][MS[u]];
    return done;
}

/* ------------------------------------------------------------------ distinct-state hashing */
int sk_hash_init(int bits) {
    if (bits < 8 || bits > 28) return -1;
    free(HT);
    HT_MASK = (1ULL << bits) - 1;
    HT = (u64 *)calloc((size_t)(HT_MASK + 1), sizeof(u64));
    HT_COUNT = 0;
    return HT ? 0 : -2;
}
i64 sk_hash_count(void) { return (i64)HT_COUNT; }
static i64 HT_FULL;

static inline u64 state_hash(void) {
    u64 h = 0x9E3779B97F4A7C15ULL ^ GRAPH_H;
    for (int u = 0; u < N; u += 8) {
        u64 w = 0;
        int lim = (u + 8 <= N) ? 8 : N - u;
        for (int k = 0; k < lim; k++) w |= (u64)MS[u + k] << (8 * k);
        h ^= w;
        h *= 0xFF51AFD7ED558CCDULL;
        h ^= h >> 29;
    }
    h *= 0xC4CEB9FE1A85EC53ULL;
    h ^= h >> 32;
    return h ? h : 1;
}

/* returns 1 if the state is new (and inserts it), 0 if seen before; a missing/half-full table counts the state
   as new and bumps HT_FULL (reported, so "distinct" is never silently overstated) */
static inline int hash_insert(u64 h) {
    if (!HT || HT_COUNT * 2 > HT_MASK) {
        HT_FULL++;
        return 1;
    }
    u64 i = h & HT_MASK;
    while (HT[i]) {
        if (HT[i] == h) return 0;
        i = (i + 1) & HT_MASK;
    }
    HT[i] = h;
    HT_COUNT++;
    return 1;
}

/* ------------------------------------------------------------------ batch: walk + filter + funnel */
typedef struct {
    i64 steps, flips, n_tait, n_odd_states, n_tight, n_nontight, n_dup;
    i64 t_new, t_probe, t_dfs, t_unres;       /* distinct tight states and how they were certified */
    i64 x_new, x_probe, x_dfs, x_unres;       /* distinct non-tight states (only if requested) */
    i64 verify_fail;                          /* must stay 0 */
    i64 dfs_nodes, probe_tries, unres_stored;
    i64 hist_nodd_tight[16], hist_nodd_non[16];
    i64 hist_dfslen[32];                      /* shortest-witness length / 2 (tier 1, tight states) */
    i64 hist_witlen[32];                      /* witness length / 8 (tier 0, all) */
    i64 dfs_exhausted;                        /* tight states with NO witness of length <= dfs_maxlen (exhaustive) */
    i64 hash_full;                            /* states counted as new because the hash table was missing/full */
} SkBatch;

int sk_sizeof_batch(void) { return (int)sizeof(SkBatch); }

/* flags: 1 = handle tight states, 2 = handle non-tight states, 4 = use probe tier, 8 = use iddfs tier,
          16 = dedup through the hash table, 32 = iddfs first (then probe)
   unres: records of N+1 bytes (first byte 1 = tight, 0 = non-tight, then the mate array) */
int sk_batch(u8 *mate_io, i64 steps, int walk_lo, int walk_hi, u64 seed, int flags, int dfs_maxlen, i64 dfs_budget,
             int thin, SkBatch *out, u8 *unres, int unres_cap) {
    static u8 wit[MAXN], matebuf[MAXN];
    if (sk_load(mate_io)) return -1;
    memset(out, 0, sizeof(*out));
    sk_seed(seed);
    if (walk_lo < 4) walk_lo = 4;
    if (walk_hi > N || walk_hi < walk_lo) walk_hi = N;
    if (thin < 1) thin = 1;
    PROBE_TRIES = 0;
    HT_FULL = 0;
    for (i64 st = 0; st < steps; st++) {
        int ml = walk_lo + 2 * (int)(rnd() % (u64)((walk_hi - walk_lo) / 2 + 1));
        out->flips += walk_step(ml);
        out->steps++;
        if ((st + 1) % thin) continue;
        refresh();
        if (!NODD) {
            out->n_tait++;
            continue;
        }
        out->n_odd_states++;
        const int tight = is_tight();
        if (tight) out->n_tight++;
        else out->n_nontight++;
        if (!(flags & (tight ? 1 : 2))) continue;
        if ((flags & 16) && !hash_insert(state_hash() ^ (tight ? 0 : 0x5555555555555555ULL))) {
            out->n_dup++;
            continue;
        }
        const int target = NODD - 2;
        const int hb = (NODD / 2) < 15 ? NODD / 2 : 15;
        if (tight) {
            out->t_new++;
            out->hist_nodd_tight[hb]++;
        } else {
            out->x_new++;
            out->hist_nodd_non[hb]++;
        }
        int wl = 0, wn = -1, how = 0;
        for (int pass = 0; pass < 2 && !how; pass++) {
            const int use_dfs = ((flags & 32) ? (pass == 0) : (pass == 1));
            if (use_dfs) {
                if (!(flags & 8)) continue;
                i64 nd = 0;
                int r = iddfs(target, dfs_maxlen, dfs_budget, &nd);
                out->dfs_nodes += nd;
                if (r > 0) {
                    wl = WITLEN;
                    wn = WIT_NODD;
                    memcpy(wit, WIT, (size_t)wl);
                    how = 2;
                } else if (r == 0 && tight) {
                    out->dfs_exhausted++;
                }
            } else {
                if (!(flags & 4)) continue;
                if (probe(target, wit, &wl, &wn)) how = 1;
            }
        }
        if (how) {
            for (int u = 0; u < N; u++) matebuf[u] = MATE[u];
            int chk = sk_verify_cycle(matebuf, wit, wl);
            if (chk != wn || chk > target) {
                out->verify_fail++;
                how = 0;
            }
        }
        if (how == 1) {
            if (tight) out->t_probe++;
            else out->x_probe++;
            out->hist_witlen[(wl / 8) < 31 ? wl / 8 : 31]++;
        } else if (how == 2) {
            if (tight) {
                out->t_dfs++;
                out->hist_dfslen[(wl / 2) < 31 ? wl / 2 : 31]++;
            } else {
                out->x_dfs++;
            }
        } else {
            if (tight) out->t_unres++;
            else out->x_unres++;
            if (unres && out->unres_stored < unres_cap) {
                u8 *dst = unres + (size_t)out->unres_stored * (size_t)(N + 1);
                dst[0] = (u8)tight;
                for (int u = 0; u < N; u++) dst[1 + u] = MATE[u];
                out->unres_stored++;
            }
        }
    }
    out->probe_tries = PROBE_TRIES;
    out->hash_full = HT_FULL;
    for (int u = 0; u < N; u++) mate_io[u] = ADJ[u][MS[u]];
    return 0;
}
