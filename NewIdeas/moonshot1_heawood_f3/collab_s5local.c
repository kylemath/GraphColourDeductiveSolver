/* collab_s5local.c -- variant of collab_s5engine.c with a LOCALITY probe (--locality):
   for every Regime B state, the least number K of even cycles that a one-cycle repair must touch.
   Generated from collab_s5engine.c; kept separate so the shared engine stays byte-identical during the agent runs. */
/*
 * collab_s5engine.c  --  byte/bit-level exact engine for Step 5 of the Heawood-Petersen spine.
 *
 *   Object:  a simple connected cubic graph G on N <= 256 vertices (N bytes x 3 adjacency, rotation
 *            order kept but not needed here), a perfect matching M stored as ONE BYTE PER VERTEX
 *            (the matched slot 0..2), the 2-factor F = E \ M.
 *   Move:    a single simple M-alternating cycle A (an edge of the perfect matching polytope).
 *   Question per state M with n_odd(M) > 0:
 *            cls 1 : some A has n_odd(M^A) <  n_odd(M)                      ("Conjecture 5.1" holds here)
 *            cls 2 : no n_odd drop, but some A has Phi(M^A) < Phi(M)        (d_odd is doing real work)
 *            cls 3 : NO A lowers Phi  (Phi local minimum)  but some A lowers Psi
 *            cls 4 : NO A lowers Phi and NO A lowers Psi   (Psi local minimum)
 *            cls 5 : undecided (node budget hit before a Phi verdict)
 *            cls 6 : Phi local minimum certified, Psi undecided (node budget)
 *            Phi = (n_odd, d_odd),  Psi = (n_odd, d_odd, #cycles),  d_odd = sum over odd cycles of the
 *            graph distance to the nearest other odd cycle  (same definition as slp.lex_potential).
 *
 *   Method:  depth-first enumeration of simple alternating cycles, each cycle produced exactly once
 *            (canonical start = lowest-ranked odd-cycle vertex on A, first step along the matched edge),
 *            early exit on the first success, exhaustive when there is none.  No heap allocation and no
 *            hashing in the hot loop; the new 2-factor is re-traced only through the vertices of A.
 *
 *   Soundness facts used for pruning (proved in collab_step5_notes.md):
 *     (i)  an untouched cycle of F is unchanged, so A must touch >= 2 odd cycles to lower n_odd and
 *          >= 1 odd cycle to change (n_odd, d_odd);
 *     (ii) A closes only through one of the two F-neighbours of its start vertex.
 *
 * Build (no make, no lake):
 *   cc -O3 -mcpu=native -fPIC -shared -o libs5.dylib collab_s5engine.c
 *   cc -O3 -mcpu=native -DS5_MAIN -o s5engine collab_s5engine.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 256
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef long long i64;

/* ------------------------------------------------------------------ graph */
static int N;
static u8 ADJ[MAXN][4];
static u8 REV[MAXN][4];
static u8 DIST[MAXN][MAXN];
static const u8 NX1[3] = {1, 2, 0};
static const u8 NX2[3] = {2, 0, 1};

int s5_set_graph(int n, const u8 *adj) {
    if (n < 4 || n > MAXN || (n & 1)) return -1;
    N = n;
    for (int u = 0; u < n; u++)
        for (int i = 0; i < 3; i++) ADJ[u][i] = adj[3 * u + i];
    for (int u = 0; u < n; u++) {
        for (int i = 0; i < 3; i++) {
            int v = ADJ[u][i];
            if (v >= n || v == u) return -2;
            for (int k = 0; k < i; k++)
                if (ADJ[u][k] == v) return -4; /* multi-edge */
            int j = -1;
            for (int k = 0; k < 3; k++)
                if (ADJ[v][k] == u) j = k;
            if (j < 0) return -3;
            REV[u][i] = (u8)j;
        }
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
        if (qt != n) return -5; /* disconnected */
    }
    return 0;
}

/* ------------------------------------------------------------------ 2-factor tracing */
static int trace_cycles(const u8 *ms, u8 *cid, u16 *clen, int *nodd_out) {
    int nc = 0, nodd = 0;
    memset(cid, 0xFF, (size_t)N);
    for (int s = 0; s < N; s++) {
        if (cid[s] != 0xFF) continue;
        int len = 1, prev = s, cur = ADJ[s][NX1[ms[s]]];
        cid[s] = (u8)nc;
        while (cur != s) {
            cid[cur] = (u8)nc;
            len++;
            int a = ADJ[cur][NX1[ms[cur]]];
            int nx = (a == prev) ? ADJ[cur][NX2[ms[cur]]] : a;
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

static int dodd_of(const u8 *cid, const u16 *clen, int nc) {
    static u8 ov[MAXN];
    static int best[MAXN];
    int k = 0;
    for (int u = 0; u < N; u++)
        if (clen[cid[u]] & 1) ov[k++] = (u8)u;
    if (!k) return 0;
    for (int c = 0; c < nc; c++) best[c] = 1 << 20;
    for (int a = 0; a < k; a++) {
        int ua = ov[a], ca = cid[ua], b0 = best[ca];
        const u8 *row = DIST[ua];
        for (int b = 0; b < k; b++) {
            int ub = ov[b];
            if (cid[ub] != ca) {
                int d = row[ub];
                if (d < b0) b0 = d;
            }
        }
        best[ca] = b0;
    }
    int s = 0;
    for (int c = 0; c < nc; c++)
        if (clen[c] & 1) s += best[c];
    return s;
}

/* ------------------------------------------------------------------ current state */
static u8 MS[MAXN], MSW[MAXN], MATE[MAXN];
static u8 CID[MAXN];
static u16 CLEN[MAXN];
static int NC, NODD, DODD;
static u8 ISODD[MAXN];
static u16 ORANK[MAXN];
static u8 ODDV[MAXN];
static int NODDV;

static void finish_state(void) {
    NC = trace_cycles(MS, CID, CLEN, &NODD);
    NODDV = 0;
    for (int u = 0; u < N; u++) {
        MATE[u] = ADJ[u][MS[u]];
        ISODD[u] = (u8)(CLEN[CID[u]] & 1);
        if (ISODD[u]) {
            ORANK[u] = (u16)NODDV;
            ODDV[NODDV++] = (u8)u;
        }
    }
    memcpy(MSW, MS, (size_t)N);
    DODD = -1;
}

static int load_state(const u8 *mate) {
    for (int u = 0; u < N; u++) {
        int v = mate[u], i = -1;
        if (v >= N) return -1;
        for (int k = 0; k < 3; k++)
            if (ADJ[u][k] == v) i = k;
        if (i < 0 || mate[v] != u) return -1;
        MS[u] = (u8)i;
    }
    finish_state();
    return 0;
}

/* ------------------------------------------------------------------ alternating-cycle DFS */
enum { MODE_DROP = 0, MODE_PHI = 1, MODE_PSI_EVEN = 2, MODE_PROFILE = 3, MODE_MINLEN = 4 };

static u8 USED[MAXN], ALLOWED[MAXN], PATH[MAXN], TOUCH[MAXN];
static u32 STAMP[MAXN], STAMP_CUR;
static int PLEN, MAXPLEN, START, X1, X2, CF, ODD_TOUCHED, TOUCHED_CNT, MODE;
static int MAX_EVEN = 1 << 20; /* locality cap: max number of even cycles A may touch */
static i64 NODES, NODE_LIMIT;
static int STOP, UNDEC, FOUND_DROP, FOUND_PHI, FOUND_PSI;
static u8 WIT[MAXN];
static int WITLEN, WIT_NODD;
/* profile accumulators */
static i64 PF_CYC, PF_DROP, PF_SAME, PF_UP, PF_PHI, PF_PSI;
static int PF_MINDROP, PF_MINPHI, PF_BESTNODD;
static int PF_WANT_PHI;
static u8 TC_CID[MAXN];
static u16 TC_CLEN[MAXN];

static inline void local_trace(int *odd_new, int *cnt_new) {
    int on = 0, cn = 0;
    STAMP_CUR++;
    for (int p = 0; p < PLEN; p++) {
        int s = PATH[p];
        if (STAMP[s] == STAMP_CUR) continue;
        int len = 1, prev = s, c = ADJ[s][NX1[MSW[s]]];
        STAMP[s] = STAMP_CUR;
        while (c != s) {
            STAMP[c] = STAMP_CUR;
            len++;
            int a = ADJ[c][NX1[MSW[c]]];
            int nx = (a == prev) ? ADJ[c][NX2[MSW[c]]] : a;
            prev = c;
            c = nx;
        }
        on += len & 1;
        cn++;
    }
    *odd_new = on;
    *cnt_new = cn;
}

static void closure(int cur, int slot) {
    if (PLEN < 4) return;
    if (MODE == MODE_DROP || MODE == MODE_MINLEN) {
        if (ODD_TOUCHED < 2) return;
    }
    u8 sv_cur = MSW[cur], sv_st = MSW[START];
    MSW[cur] = (u8)slot;
    MSW[START] = REV[cur][slot];
    int on, cn;
    local_trace(&on, &cn);
    int nodd2 = NODD - ODD_TOUCHED + on;
    switch (MODE) {
    case MODE_DROP:
    case MODE_MINLEN:
        if (nodd2 < NODD) {
            FOUND_DROP = 1;
            WITLEN = PLEN;
            WIT_NODD = nodd2;
            memcpy(WIT, PATH, (size_t)PLEN);
            STOP = 1;
        }
        break;
    case MODE_PHI:
        if (nodd2 < NODD) {
            FOUND_DROP = 1;
            STOP = 1;
        } else if (nodd2 == NODD) {
            int no2, nc2 = trace_cycles(MSW, TC_CID, TC_CLEN, &no2);
            int d2 = dodd_of(TC_CID, TC_CLEN, nc2);
            if (d2 < DODD) {
                FOUND_PHI = 1;
                WITLEN = PLEN;
                memcpy(WIT, PATH, (size_t)PLEN);
                STOP = 1;
            } else if (d2 == DODD && nc2 < NC) {
                FOUND_PSI = 1;
            }
        }
        break;
    case MODE_PSI_EVEN:
        if (NC - TOUCHED_CNT + cn < NC) {
            FOUND_PSI = 1;
            WITLEN = PLEN;
            memcpy(WIT, PATH, (size_t)PLEN);
            STOP = 1;
        }
        break;
    case MODE_PROFILE:
        PF_CYC++;
        if (nodd2 < PF_BESTNODD) PF_BESTNODD = nodd2;
        if (nodd2 < NODD) {
            PF_DROP++;
            if (!PF_MINDROP || PLEN < PF_MINDROP) PF_MINDROP = PLEN;
        } else if (nodd2 > NODD) {
            PF_UP++;
        } else {
            PF_SAME++;
            if (PF_WANT_PHI) {
                int no2, nc2 = trace_cycles(MSW, TC_CID, TC_CLEN, &no2);
                int d2 = dodd_of(TC_CID, TC_CLEN, nc2);
                if (d2 < DODD) {
                    PF_PHI++;
                    if (!PF_MINPHI || PLEN < PF_MINPHI) PF_MINPHI = PLEN;
                } else if (d2 == DODD && nc2 < NC) {
                    PF_PSI++;
                }
            }
        }
        break;
    }
    MSW[cur] = sv_cur;
    MSW[START] = sv_st;
}

static void dfs(int cur) {
    if (++NODES > NODE_LIMIT) {
        STOP = 1;
        UNDEC = 1;
        return;
    }
    const int m = MS[cur];
    for (int t = 0; t < 2; t++) {
        const int i = t ? NX2[m] : NX1[m];
        const int nb = ADJ[cur][i];
        if (nb == START) {
            closure(cur, i);
            if (STOP) return;
            continue;
        }
        if (USED[nb] || !ALLOWED[nb]) continue;
        const int mm = MATE[nb];
        if (USED[mm] || !ALLOWED[mm]) continue;
        if (PLEN + 2 > MAXPLEN) continue;
        {
            const int e1 = CID[nb], e2 = CID[mm];
            int add = (TOUCH[e1] == 0 && !(CLEN[e1] & 1)) + (e2 != e1 && TOUCH[e2] == 0 && !(CLEN[e2] & 1));
            if (TOUCHED_CNT - ODD_TOUCHED + add > MAX_EVEN) continue;
        }
        int dec = (nb == X1) + (nb == X2) + (mm == X1) + (mm == X2);
        int at_closer = (mm == X1) || (mm == X2);
        if (CF - dec <= 0 && !at_closer) continue; /* no way left to close */
        USED[nb] = USED[mm] = 1;
        PATH[PLEN++] = (u8)nb;
        PATH[PLEN++] = (u8)mm;
        MSW[cur] = (u8)i;
        MSW[nb] = REV[cur][i];
        const int c1 = CID[nb], c2 = CID[mm];
        int dodd = 0, dcnt = 0;
        if (TOUCH[c1]++ == 0) { dcnt++; dodd += CLEN[c1] & 1; }
        if (TOUCH[c2]++ == 0) { dcnt++; dodd += CLEN[c2] & 1; }
        ODD_TOUCHED += dodd;
        TOUCHED_CNT += dcnt;
        CF -= dec;
        dfs(mm);
        CF += dec;
        ODD_TOUCHED -= dodd;
        TOUCHED_CNT -= dcnt;
        TOUCH[c1]--;
        TOUCH[c2]--;
        MSW[cur] = MS[cur];
        MSW[nb] = MS[nb];
        PLEN -= 2;
        USED[nb] = USED[mm] = 0;
        if (STOP) return;
    }
}

static inline int usable_closer(int x) { return ALLOWED[x] && ALLOWED[MATE[x]]; }

static void run_from(int s) {
    const int ms = MATE[s];
    if (!ALLOWED[s] || !ALLOWED[ms]) return;
    START = s;
    X1 = ADJ[s][NX1[MS[s]]];
    X2 = ADJ[s][NX2[MS[s]]];
    CF = usable_closer(X1) + usable_closer(X2);
    if (!CF) return;
    USED[s] = USED[ms] = 1;
    PATH[0] = (u8)s;
    PATH[1] = (u8)ms;
    PLEN = 2;
    const int c1 = CID[s], c2 = CID[ms];
    TOUCH[c1]++;
    TOUCH[c2]++;
    ODD_TOUCHED = (CLEN[c1] & 1) + ((c2 != c1) ? (CLEN[c2] & 1) : 0);
    TOUCHED_CNT = 1 + (c2 != c1);
    if (TOUCHED_CNT - ODD_TOUCHED <= MAX_EVEN) dfs(ms);
    TOUCH[c1]--;
    TOUCH[c2]--;
    USED[s] = USED[ms] = 0;
}

/* every alternating cycle that touches an odd cycle, exactly once */
static void run_odd_starts(void) {
    memset(ALLOWED, 1, (size_t)N);
    for (int r = 0; r < NODDV && !STOP; r++) {
        run_from(ODDV[r]);
        ALLOWED[ODDV[r]] = 0;
    }
}

/* every alternating cycle that avoids all odd cycles, exactly once */
static void run_even_starts(void) {
    for (int u = 0; u < N; u++) ALLOWED[u] = (u8)!ISODD[u];
    for (int s = 0; s < N && !STOP; s++) {
        if (!ALLOWED[s]) continue;
        run_from(s);
        ALLOWED[s] = 0;
    }
}

static void reset_search(int mode, i64 limit) {
    MODE = mode;
    NODES = 0;
    NODE_LIMIT = limit;
    STOP = UNDEC = 0;
    FOUND_DROP = FOUND_PHI = FOUND_PSI = 0;
    MAXPLEN = N;
}

static i64 LAST_NODES;

/* classification of the loaded state; see header for the codes */
static int classify(i64 limit) {
    if (NODD == 0) return 0;
    reset_search(MODE_DROP, limit);
    run_odd_starts();
    LAST_NODES = NODES;
    if (FOUND_DROP) return 1;
    if (UNDEC) return 5;
    DODD = dodd_of(CID, CLEN, NC);
    reset_search(MODE_PHI, limit);
    run_odd_starts();
    LAST_NODES += NODES;
    if (FOUND_DROP) return 1; /* cannot happen after phase 1; kept as a tripwire */
    if (FOUND_PHI) return 2;
    if (UNDEC) return 5;
    if (FOUND_PSI) return 3;
    reset_search(MODE_PSI_EVEN, limit);
    run_even_starts();
    LAST_NODES += NODES;
    if (FOUND_PSI) return 3;
    if (UNDEC) return 6;
    return 4;
}

/* ------------------------------------------------------------------ public single-state API */
typedef struct {
    int cls, n_odd, d_odd, n_cyc;
    int wit_len, wit_nodd;
    i64 nodes;
    u8 wit[MAXN];
} S5Result;

int s5_analyze(const u8 *mate, i64 node_limit, S5Result *r) {
    if (load_state(mate)) return -1;
    WITLEN = 0;
    WIT_NODD = -1;
    LAST_NODES = 0;
    int cls = classify(node_limit);
    r->cls = cls;
    r->n_odd = NODD;
    r->d_odd = (NODD ? (DODD >= 0 ? DODD : dodd_of(CID, CLEN, NC)) : 0);
    r->n_cyc = NC;
    r->wit_len = WITLEN;
    r->wit_nodd = WIT_NODD;
    r->nodes = LAST_NODES;
    memcpy(r->wit, WIT, (size_t)(WITLEN > 0 ? WITLEN : 0));
    return 0;
}

typedef struct {
    int n_odd, d_odd, n_cyc, complete;
    i64 n_cycles, n_drop, n_same, n_up, n_phi, n_psi, nodes;
    int min_len_drop, min_len_phi, best_nodd;
} S5Profile;

/* exhaustive tally of every alternating cycle touching an odd cycle (no early exit) */
int s5_profile(const u8 *mate, i64 node_limit, int want_phi, int max_len, S5Profile *p) {
    if (load_state(mate)) return -1;
    memset(p, 0, sizeof(*p));
    p->n_odd = NODD;
    p->n_cyc = NC;
    p->complete = 1;
    if (!NODD) return 0;
    DODD = dodd_of(CID, CLEN, NC);
    p->d_odd = DODD;
    reset_search(MODE_PROFILE, node_limit);
    if (max_len > 0 && max_len < N) MAXPLEN = max_len;
    PF_CYC = PF_DROP = PF_SAME = PF_UP = PF_PHI = PF_PSI = 0;
    PF_MINDROP = PF_MINPHI = 0;
    PF_BESTNODD = NODD;
    PF_WANT_PHI = want_phi;
    run_odd_starts();
    p->complete = !UNDEC;
    p->n_cycles = PF_CYC;
    p->n_drop = PF_DROP;
    p->n_same = PF_SAME;
    p->n_up = PF_UP;
    p->n_phi = PF_PHI;
    p->n_psi = PF_PSI;
    p->nodes = NODES;
    p->min_len_drop = PF_MINDROP;
    p->min_len_phi = PF_MINPHI;
    p->best_nodd = PF_BESTNODD;
    return 0;
}

/* shortest n_odd-dropping alternating cycle, by iterative deepening on its length.
   returns the length, 0 if none with length <= max_len, -1 on budget, -2 bad input */
int s5_min_drop_len(const u8 *mate, int max_len, i64 node_limit, i64 *nodes_out) {
    if (load_state(mate)) return -2;
    if (!NODD) return 0;
    i64 tot = 0;
    if (max_len <= 0 || max_len > N) max_len = N;
    for (int L = 4; L <= max_len; L += 2) {
        reset_search(MODE_MINLEN, node_limit - tot);
        MAXPLEN = L;
        run_odd_starts();
        tot += NODES;
        if (FOUND_DROP) {
            if (nodes_out) *nodes_out = tot;
            return WITLEN;
        }
        if (UNDEC) {
            if (nodes_out) *nodes_out = tot;
            return -1;
        }
    }
    if (nodes_out) *nodes_out = tot;
    return 0;
}

/* (n_odd, d_odd, n_cyc) of a matching */
int s5_potential(const u8 *mate, int *out3) {
    if (load_state(mate)) return -1;
    out3[0] = NODD;
    out3[1] = NODD ? dodd_of(CID, CLEN, NC) : 0;
    out3[2] = NC;
    return 0;
}

/* ------------------------------------------------------------------ exhaustive census over ALL perfect matchings */
typedef struct {
    i64 n_pm, n_tait, n_odd_pm;
    i64 cls[8];
    i64 nodd_hist[16];
    i64 n_regB;      /* (n_odd, d_odd) == (2, 2): two odd cycles joined by a matched edge */
    i64 n_tight;     /* d_odd == n_odd: every odd cycle adjacent to another one */
    i64 nodes_total, nodes_max, pm_nodes;
    i64 n_hits;      /* states with cls >= 2 */
    i64 n_ham;       /* perfect matchings whose 2-factor is ONE cycle (= number of Hamiltonian cycles) */
    i64 fail_slack[16]; /* states with NO n_odd-lowering move, by slack = d_odd - n_odd (0 <=> Phi local minimum) */
    i64 fail_nodd[8];   /* the same states by n_odd/2 */
    i64 rep_hist[16];   /* flags&2: tight states (d_odd == n_odd) by their number of n_odd-lowering cycles (15 = >=15) */
    i64 rep_min;        /* flags&2: minimum of that number over tight states (-1 if none seen) */
    i64 rep_states;     /* flags&2: tight states profiled */
    i64 loc_hist[8];    /* flags&4: Regime B states by least number K of even cycles a repair must touch (7 = >6/none) */
    i64 loc_states;
    /* flags&8 (bridge-pinned probe): for every Regime B state and EVERY bridge e0 between its two odd cycles,
       r_e0 = number of single-cycle repairs (n_odd -> 0) that pass through e0 */
    i64 pin_states, pin_pairs, pin_zero_pairs, pin_none_states, pin_some_zero_states;
    i64 pin_hist[16];   /* (state, bridge) pairs by r_e0, 15 = >= 15 */
    i64 pin_min;        /* min r_e0 over all pairs, -1 if none */
    i64 pin_bridges_hist[8]; /* states by number of bridges (7 = >= 7) */
    i64 rb_tot_min;     /* min over Regime B states of the TOTAL number of repairs */
    i64 rb_tot_hist[16];
    int truncated;   /* pm_cap reached */
} S5Census;

static S5Census CS;
static u8 FREE_[MAXN], PMS[MAXN];
static i64 CS_LIMIT, CS_PMCAP;
static int CS_FLAGS;          /* bit0: collect d_odd statistics (slower) */
static u8 *CS_HITBUF;         /* hit_cap records of (N+1) bytes: cls, mate[N] */
static int CS_HITCAP;
static u8 CS_HARD[MAXN];      /* state with the largest phase-1 node count */
static u8 *CS_PMBUF;
static i64 CS_PMBUFCAP;
static u8 CS_MINREP[MAXN];    /* tight state with the fewest n_odd-lowering cycles */
static int CS_LOCMAX = -1;
static u8 CS_LOCSTATE[MAXN];
static u8 CS_PINSTATE[MAXN];
static int CS_PINU = -1;

static void census_visit(void) {
    if (CS_PMBUF) {
        if (CS.n_pm < CS_PMBUFCAP) {
            u8 *dst = CS_PMBUF + (size_t)CS.n_pm * (size_t)N;
            for (int u = 0; u < N; u++) dst[u] = ADJ[u][PMS[u]];
        }
        CS.n_pm++;
        return;
    }
    CS.n_pm++;
    memcpy(MS, PMS, (size_t)N);
    finish_state();
    if (!NODD) {
        CS.n_tait++;
        CS.nodd_hist[0]++;
        if (NC == 1) CS.n_ham++;
        return;
    }
    CS.n_odd_pm++;
    CS.nodd_hist[(NODD / 2) < 15 ? NODD / 2 : 15]++;
    if (CS_FLAGS & 3) {
        int d = dodd_of(CID, CLEN, NC);
        if (d == NODD) CS.n_tight++;
        if (NODD == 2 && d == 2) CS.n_regB++;
        if ((CS_FLAGS & 2) && d == NODD) {
            /* exhaustive tally of n_odd-lowering alternating cycles at this tight state */
            reset_search(MODE_PROFILE, CS_LIMIT);
            PF_CYC = PF_DROP = PF_SAME = PF_UP = PF_PHI = PF_PSI = 0;
            PF_MINDROP = PF_MINPHI = 0;
            PF_BESTNODD = NODD;
            PF_WANT_PHI = 0;
            DODD = d;
            run_odd_starts();
            if (!UNDEC) {
                CS.rep_states++;
                CS.rep_hist[PF_DROP < 15 ? PF_DROP : 15]++;
                if (CS.rep_min < 0 || PF_DROP < CS.rep_min) {
                    CS.rep_min = PF_DROP;
                    memcpy(CS_MINREP, MATE, (size_t)N);
                }
            }
            DODD = -1;
        }
    }
    if ((CS_FLAGS & 4) && NODD == 2) {
        int d = dodd_of(CID, CLEN, NC);
        if (d == 2) {
            int k;
            for (k = 0; k <= 6; k++) {
                reset_search(MODE_DROP, CS_LIMIT);
                MAX_EVEN = k;
                run_odd_starts();
                if (FOUND_DROP) break;
            }
            MAX_EVEN = 1 << 20;
            CS.loc_hist[k]++;
            CS.loc_states++;
            if (k > CS_LOCMAX) { CS_LOCMAX = k; memcpy(CS_LOCSTATE, MATE, (size_t)N); }
        }
    }
    if ((CS_FLAGS & 8) && NODD == 2 && dodd_of(CID, CLEN, NC) == 2) {
        /* the two odd cycles */
        int oc1 = CID[ODDV[0]];
        int nb = 0, zero_here = 0, best_here = -1;
        CS.pin_states++;
        for (int t = 0; t < NODDV; t++) {
            int u = ODDV[t];
            if (CID[u] != oc1 || CID[MATE[u]] == oc1 || !ISODD[MATE[u]]) continue;
            /* (u, MATE[u]) is a bridge: count repairs through it */
            nb++;
            reset_search(MODE_PROFILE, CS_LIMIT);
            PF_CYC = PF_DROP = PF_SAME = PF_UP = PF_PHI = PF_PSI = 0;
            PF_MINDROP = PF_MINPHI = 0;
            PF_BESTNODD = NODD;
            PF_WANT_PHI = 0;
            memset(ALLOWED, 1, (size_t)N);
            run_from(u);
            i64 r = PF_DROP;
            CS.pin_pairs++;
            CS.pin_hist[r < 15 ? r : 15]++;
            if (r == 0) { CS.pin_zero_pairs++; zero_here++; }
            if (CS.pin_min < 0 || r < CS.pin_min) { CS.pin_min = r; memcpy(CS_PINSTATE, MATE, (size_t)N); CS_PINU = u; }
            if (r > best_here) best_here = (int)r;
        }
        CS.pin_bridges_hist[nb < 7 ? nb : 7]++;
        if (zero_here) CS.pin_some_zero_states++;
        if (best_here <= 0) CS.pin_none_states++;
        /* total number of repairs of this state */
        reset_search(MODE_PROFILE, CS_LIMIT);
        PF_CYC = PF_DROP = PF_SAME = PF_UP = PF_PHI = PF_PSI = 0;
        PF_MINDROP = PF_MINPHI = 0;
        PF_BESTNODD = NODD;
        PF_WANT_PHI = 0;
        run_odd_starts();
        CS.rb_tot_hist[PF_DROP < 15 ? PF_DROP : 15]++;
        if (CS.rb_tot_min < 0 || PF_DROP < CS.rb_tot_min) CS.rb_tot_min = PF_DROP;
    }
    LAST_NODES = 0;
    int cls = classify(CS_LIMIT);
    CS.cls[cls]++;
    CS.nodes_total += LAST_NODES;
    if (LAST_NODES > CS.nodes_max) {
        CS.nodes_max = LAST_NODES;
        memcpy(CS_HARD, MATE, (size_t)N);
    }
    if (cls >= 2 && cls != 5) {
        int sl = DODD - NODD;
        CS.fail_slack[sl < 0 ? 0 : sl > 15 ? 15 : sl]++;
        CS.fail_nodd[(NODD / 2) < 7 ? NODD / 2 : 7]++;
    }
    if (cls >= 2) {
        if (CS_HITBUF && CS.n_hits < CS_HITCAP) {
            u8 *dst = CS_HITBUF + (size_t)CS.n_hits * (size_t)(N + 1);
            dst[0] = (u8)cls;
            memcpy(dst + 1, MATE, (size_t)N);
        }
        CS.n_hits++;
    }
}

static void pm_rec(int u) {
    if (CS.truncated) return;
    while (u < N && !FREE_[u]) u++;
    if (u == N) {
        if (CS_PMCAP > 0 && CS.n_pm >= CS_PMCAP) {
            CS.truncated = 1;
            return;
        }
        census_visit();
        return;
    }
    CS.pm_nodes++;
    FREE_[u] = 0;
    for (int i = 0; i < 3; i++) {
        int v = ADJ[u][i];
        if (!FREE_[v]) continue;
        FREE_[v] = 0;
        PMS[u] = (u8)i;
        PMS[v] = REV[u][i];
        int ok = 1;
        for (int k = 0; k < 3 && ok; k++) {
            int w = ADJ[u][k];
            if (FREE_[w] && !(FREE_[ADJ[w][0]] | FREE_[ADJ[w][1]] | FREE_[ADJ[w][2]])) ok = 0;
        }
        for (int k = 0; k < 3 && ok; k++) {
            int w = ADJ[v][k];
            if (FREE_[w] && !(FREE_[ADJ[w][0]] | FREE_[ADJ[w][1]] | FREE_[ADJ[w][2]])) ok = 0;
        }
        if (ok) pm_rec(u + 1);
        FREE_[v] = 1;
    }
    FREE_[u] = 1;
}

int s5_census(i64 node_limit, i64 pm_cap, int flags, S5Census *out, u8 *hit_buf, int hit_cap, u8 *hard_out) {
    memset(&CS, 0, sizeof(CS));
    CS.rep_min = -1;
    CS.pin_min = -1;
    CS.rb_tot_min = -1;
    memset(CS_MINREP, 0, sizeof(CS_MINREP));
    CS_LIMIT = node_limit;
    CS_PMCAP = pm_cap;
    CS_FLAGS = flags;
    CS_HITBUF = hit_buf;
    CS_HITCAP = hit_cap;
    CS_PMBUF = NULL;
    memset(FREE_, 1, (size_t)N);
    memset(CS_HARD, 0, sizeof(CS_HARD));
    pm_rec(0);
    *out = CS;
    if (hard_out) memcpy(hard_out, CS_HARD, (size_t)N);
    return 0;
}

/* the tight state with the fewest n_odd-lowering cycles found by the last census run with flags&2 */
void s5_last_minrep(u8 *out) { memcpy(out, CS_MINREP, (size_t)N); }

/* dump all perfect matchings (as mate arrays) into buf; returns the count (may exceed cap) */
i64 s5_enum_pms(u8 *buf, i64 cap) {
    memset(&CS, 0, sizeof(CS));
    CS_PMCAP = 0;
    CS_PMBUF = buf;
    CS_PMBUFCAP = cap;
    memset(FREE_, 1, (size_t)N);
    pm_rec(0);
    CS_PMBUF = NULL;
    return CS.n_pm;
}

/* ---- random walk on the 1-skeleton of the perfect matching polytope --------------------------------
   mate is updated in place: `steps` times, pick a random start vertex and a random simple alternating
   cycle of length <= max_len through it (randomised DFS, first one found) and flip it.
   Returns the number of flips actually performed. xorshift64* generator, fully deterministic in `seed`. */
static unsigned long long RW_S;
static inline unsigned long long rw_next(void) {
    RW_S ^= RW_S >> 12; RW_S ^= RW_S << 25; RW_S ^= RW_S >> 27;
    return RW_S * 2685821657736338717ULL;
}
static u8 RW_USED[MAXN], RW_PATH[MAXN];
static int RW_LEN, RW_MAX, RW_START;
static i64 RW_BUDGET;
static int rw_dfs(int cur) {
    if (--RW_BUDGET < 0) return 0;
    int m = MS[cur];
    int first = (int)(rw_next() & 1);
    for (int t = 0; t < 2; t++) {
        int i = (t ^ first) ? NX2[m] : NX1[m];
        int nb = ADJ[cur][i];
        if (nb == RW_START) { if (RW_LEN >= 4) return 1; continue; }
        if (RW_USED[nb]) continue;
        int mm = ADJ[nb][MS[nb]];
        if (RW_USED[mm] || RW_LEN + 2 > RW_MAX) continue;
        RW_USED[nb] = RW_USED[mm] = 1;
        RW_PATH[RW_LEN++] = (u8)nb; RW_PATH[RW_LEN++] = (u8)mm;
        if (rw_dfs(mm)) return 1;
        RW_LEN -= 2;
        RW_USED[nb] = RW_USED[mm] = 0;
    }
    return 0;
}
int s5_random_walk(u8 *mate, int steps, int max_len, unsigned long long seed) {
    if (load_state(mate)) return -1;
    RW_S = seed * 0x9E3779B97F4A7C15ULL + 0x1234567ULL;
    if (!RW_S) RW_S = 88172645463325252ULL;
    for (int k = 0; k < 8; k++) rw_next();
    int done = 0;
    if (max_len < 4 || max_len > N) max_len = N;
    for (int st = 0; st < steps; st++) {
        int s = (int)(rw_next() % (unsigned long long)N);
        memset(RW_USED, 0, (size_t)N);
        RW_START = s; RW_MAX = max_len; RW_BUDGET = 20000;
        int ms = ADJ[s][MS[s]];
        RW_USED[s] = RW_USED[ms] = 1;
        RW_PATH[0] = (u8)s; RW_PATH[1] = (u8)ms; RW_LEN = 2;
        if (!rw_dfs(ms)) continue;
        for (int t = 1; t < RW_LEN; t += 2) {
            int a = RW_PATH[t], b = RW_PATH[(t + 1) % RW_LEN];
            for (int k = 0; k < 3; k++) {
                if (ADJ[a][k] == b) MS[a] = (u8)k;
                if (ADJ[b][k] == a) MS[b] = (u8)k;
            }
        }
        done++;
    }
    for (int u = 0; u < N; u++) mate[u] = ADJ[u][MS[u]];
    return done;
}

int s5_sizeof_result(void) { return (int)sizeof(S5Result); }
int s5_sizeof_profile(void) { return (int)sizeof(S5Profile); }
int s5_sizeof_census(void) { return (int)sizeof(S5Census); }

/* ------------------------------------------------------------------ CLI */
#ifdef S5_MAIN
#include <time.h>

static void hexout(const u8 *b, int len) {
    for (int i = 0; i < len; i++) printf("%02x", b[i]);
}

/* read one cubic graph in planar_code; returns n, 0 at EOF, -1 on error */
static int read_pc(FILE *f, u8 *adj) {
    int c = fgetc(f);
    if (c == EOF) return 0;
    if (c == '>') { /* header >>planar_code<< (optionally with " le"/" be") */
        int d;
        while ((d = fgetc(f)) != EOF && d != '<') { }
        d = fgetc(f); /* second '<' */
        c = fgetc(f);
        if (c == EOF) return 0;
    }
    int n = c;
    if (n == 0) return -1; /* 2-byte format not supported */
    for (int u = 0; u < n; u++) {
        int k = 0, x;
        while ((x = fgetc(f)) != EOF && x != 0) {
            if (k >= 3) return -1;
            adj[3 * u + k++] = (u8)(x - 1);
        }
        if (k != 3) return -1;
    }
    return n;
}

/* text format of the other session's tool:  name n  then n lines "a b c" */
static int read_txt(FILE *f, u8 *adj, char *name) {
    int n;
    if (fscanf(f, "%127s %d", name, &n) != 2) return 0;
    if (n > MAXN) return -1;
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
    int fmt_txt = 0, flags = 0, verbose = 0, dump = 1, hit_cls = 2;
    i64 limit = 2000000000LL, pm_cap = 0, max_graphs = 0, skip = 0, progress = 0;
    i64 max_dump = 200, max_glines = 200, n_dumped = 0, n_glines = 0;
    const char *tag = "";
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--txt")) fmt_txt = 1;
        else if (!strcmp(argv[i], "--stats")) flags |= 1;
        else if (!strcmp(argv[i], "--minrep")) flags |= 3;
        else if (!strcmp(argv[i], "--locality")) flags |= 4;
        else if (!strcmp(argv[i], "--pinned")) flags |= 8;
        else if (!strcmp(argv[i], "--verbose")) verbose = 1;
        else if (!strcmp(argv[i], "--no-dump")) dump = 0;
        else if (!strcmp(argv[i], "--limit") && i + 1 < argc) limit = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--pm-cap") && i + 1 < argc) pm_cap = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--max-graphs") && i + 1 < argc) max_graphs = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--skip") && i + 1 < argc) skip = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--progress") && i + 1 < argc) progress = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--tag") && i + 1 < argc) tag = argv[++i];
        else if (!strcmp(argv[i], "--hit-cls") && i + 1 < argc) hit_cls = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--max-dump") && i + 1 < argc) max_dump = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--max-glines") && i + 1 < argc) max_glines = atoll(argv[++i]);
        else {
            fprintf(stderr, "usage: s5engine [--txt] [--stats] [--verbose] [--no-dump] [--limit NODES] [--pm-cap K]\n"
                            "                [--max-graphs K] [--skip K] [--progress K] [--tag S]\n"
                            "                [--hit-cls C] [--max-dump K] [--max-glines K]  < graphs\n");
            return 2;
        }
    }
    static u8 adj[3 * MAXN];
    static u8 hits[64 * (MAXN + 1)];
    static u8 hard[MAXN];
    char name[128] = "";
    S5Census tot, c;
    memset(&tot, 0, sizeof(tot));
    i64 g = 0, done = 0, bad = 0, graphs_with_hits = 0, graphs_trunc = 0, graphs_nonham = 0, min_tait = -1;
    tot.rep_min = -1;
    tot.pin_min = -1;
    tot.rb_tot_min = -1;
    static u8 mrep[MAXN];
    int nmin = 1 << 30, nmax = 0;
    clock_t t0 = clock();
    for (;;) {
        int n = fmt_txt ? read_txt(stdin, adj, name) : read_pc(stdin, adj);
        if (n == 0) break;
        if (n < 0) {
            fprintf(stderr, "input error at graph %lld\n", g);
            return 3;
        }
        g++;
        if (g <= skip) continue;
        if (max_graphs && done >= max_graphs) break;
        int rc = s5_set_graph(n, adj);
        if (rc) {
            bad++;
            fprintf(stderr, "graph %lld rejected (code %d)\n", g, rc);
            continue;
        }
        s5_census(limit, pm_cap, flags, &c, hits, 64, hard);
        done++;
        if (n < nmin) nmin = n;
        if (n > nmax) nmax = n;
        tot.n_pm += c.n_pm;
        tot.n_tait += c.n_tait;
        tot.n_odd_pm += c.n_odd_pm;
        for (int k = 0; k < 8; k++) tot.cls[k] += c.cls[k];
        for (int k = 0; k < 16; k++) tot.nodd_hist[k] += c.nodd_hist[k];
        tot.n_regB += c.n_regB;
        tot.n_tight += c.n_tight;
        tot.nodes_total += c.nodes_total;
        tot.pm_nodes += c.pm_nodes;
        if (c.nodes_max > tot.nodes_max) tot.nodes_max = c.nodes_max;
        tot.n_hits += c.n_hits;
        tot.n_ham += c.n_ham;
        for (int k = 0; k < 16; k++) tot.fail_slack[k] += c.fail_slack[k];
        for (int k = 0; k < 8; k++) tot.fail_nodd[k] += c.fail_nodd[k];
        for (int k = 0; k < 16; k++) tot.rep_hist[k] += c.rep_hist[k];
        for (int k = 0; k < 8; k++) tot.loc_hist[k] += c.loc_hist[k];
        tot.pin_states += c.pin_states; tot.pin_pairs += c.pin_pairs; tot.pin_zero_pairs += c.pin_zero_pairs;
        tot.pin_none_states += c.pin_none_states; tot.pin_some_zero_states += c.pin_some_zero_states;
        for (int k = 0; k < 16; k++) { tot.pin_hist[k] += c.pin_hist[k]; tot.rb_tot_hist[k] += c.rb_tot_hist[k]; }
        for (int k = 0; k < 8; k++) tot.pin_bridges_hist[k] += c.pin_bridges_hist[k];
        if (c.rb_tot_min >= 0 && (tot.rb_tot_min < 0 || c.rb_tot_min < tot.rb_tot_min)) tot.rb_tot_min = c.rb_tot_min;
        if (c.pin_min >= 0 && (tot.pin_min < 0 || c.pin_min < tot.pin_min)) {
            tot.pin_min = c.pin_min;
            printf("PINSTATE g=%lld n=%d r_e0=%lld u=%d adj=", g, n, c.pin_min, CS_PINU); hexout(adj, 3 * n);
            printf(" mate="); hexout(CS_PINSTATE, n); printf("\n");
        }
        tot.loc_states += c.loc_states;
        { static int seen_loc = -1;
          if (CS_LOCMAX > seen_loc) { seen_loc = CS_LOCMAX;
            printf("LOCSTATE g=%lld n=%d K=%d adj=", g, n, CS_LOCMAX); hexout(adj, 3 * n);
            printf(" mate="); hexout(CS_LOCSTATE, n); printf("\n"); } }
        tot.rep_states += c.rep_states;
        if (c.rep_min >= 0 && (tot.rep_min < 0 || c.rep_min < tot.rep_min)) {
            tot.rep_min = c.rep_min;
            s5_last_minrep(mrep);
            printf("MINREPSTATE g=%lld n=%d reps=%lld adj=", g, n, c.rep_min);
            hexout(adj, 3 * n);
            printf(" mate=");
            hexout(mrep, n);
            printf("\n");
        }
        if (!c.truncated && c.n_ham == 0) graphs_nonham++;
        if (!c.truncated && (min_tait < 0 || c.n_tait < min_tait)) min_tait = c.n_tait;
        if (c.truncated) graphs_trunc++;
        if (c.n_hits) graphs_with_hits++;
        i64 rel = 0;
        for (int k = hit_cls; k < 7; k++) rel += c.cls[k];
        if (verbose || c.truncated || (rel && n_glines < max_glines)) {
            n_glines++;
            printf("G %lld %s n=%d pm=%lld tait=%lld odd=%lld drop=%lld phionly=%lld PHIMIN_psi=%lld PSIMIN=%lld undec=%lld/%lld maxnodes=%lld%s\n",
                   g, fmt_txt ? name : tag, n, c.n_pm, c.n_tait, c.n_odd_pm, c.cls[1], c.cls[2], c.cls[3], c.cls[4],
                   c.cls[5], c.cls[6], c.nodes_max, c.truncated ? " TRUNCATED" : "");
        }
        if (dump && rel) {
            int k = (int)(c.n_hits < 64 ? c.n_hits : 64);
            for (int h = 0; h < k && n_dumped < max_dump; h++) {
                if (hits[h * (n + 1)] < hit_cls) continue;
                n_dumped++;
                printf("HIT g=%lld n=%d cls=%d adj=", g, n, hits[h * (n + 1)]);
                hexout(adj, 3 * n);
                printf(" mate=");
                hexout(hits + h * (n + 1) + 1, n);
                printf("\n");
            }
        }
        if (progress && done % progress == 0) {
            fprintf(stderr, "[%s] graphs=%lld odd_pm=%lld hits=%lld undec=%lld t=%.0fs\n", tag, done, tot.n_odd_pm,
                    tot.n_hits, tot.cls[5] + tot.cls[6], (double)(clock() - t0) / CLOCKS_PER_SEC);
            fflush(stdout);
        }
    }
    double secs = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("SUMMARY tag=%s graphs=%lld rejected=%lld n=[%d,%d] pm=%lld tait=%lld odd=%lld "
           "cls1_drop=%lld cls2_phionly=%lld cls3_PHIMIN=%lld cls4_PSIMIN=%lld cls5_undec=%lld cls6_undec=%lld "
           "hits=%lld graphs_with_hits=%lld truncated_graphs=%lld regB=%lld tight=%lld nonham_graphs=%lld min_tait=%lld "
           "nodes=%lld maxnodes=%lld secs=%.2f\n",
           tag, done, bad, done ? nmin : 0, nmax, tot.n_pm, tot.n_tait, tot.n_odd_pm, tot.cls[1], tot.cls[2], tot.cls[3],
           tot.cls[4], tot.cls[5], tot.cls[6], tot.n_hits, graphs_with_hits, graphs_trunc, tot.n_regB, tot.n_tight,
           graphs_nonham, min_tait, tot.nodes_total, tot.nodes_max, secs);
    printf("NODDHIST tag=%s", tag);
    for (int k = 0; k < 16; k++) printf(" %d:%lld", 2 * k, tot.nodd_hist[k]);
    printf("\n");
    printf("FAILSLACK tag=%s (states with no n_odd-lowering move, by d_odd-n_odd; slack 0 = Phi local minimum)", tag);
    for (int k = 0; k < 16; k++) printf(" %d:%lld", k, tot.fail_slack[k]);
    printf("\nFAILNODD tag=%s", tag);
    for (int k = 0; k < 8; k++) printf(" %d:%lld", 2 * k, tot.fail_nodd[k]);
    printf("\n");
    if (flags & 8) {
        printf("PINNED tag=%s regimeB_states=%lld bridge_pairs=%lld min_r_e0=%lld pairs_with_zero_pinned_repairs=%lld "
               "states_where_some_bridge_has_none=%lld states_with_NO_pinned_repair_at_all=%lld min_total_repairs=%lld\n",
               tag, tot.pin_states, tot.pin_pairs, tot.pin_min, tot.pin_zero_pairs, tot.pin_some_zero_states,
               tot.pin_none_states, tot.rb_tot_min);
        printf("PINHIST tag=%s r_e0:", tag);
        for (int k = 0; k < 16; k++) printf(" %d:%lld", k, tot.pin_hist[k]);
        printf("\nBRIDGEHIST tag=%s #bridges:", tag);
        for (int k = 0; k < 8; k++) printf(" %d:%lld", k, tot.pin_bridges_hist[k]);
        printf("\nRBTOTHIST tag=%s total repairs:", tag);
        for (int k = 0; k < 16; k++) printf(" %d:%lld", k, tot.rb_tot_hist[k]);
        printf("\n");
    }
    if (flags & 4) {
        printf("LOCALITY tag=%s regimeB_states=%lld least #even cycles a repair must touch:", tag, tot.loc_states);
        for (int k = 0; k < 8; k++) printf(" %d:%lld", k, tot.loc_hist[k]);
        printf("\n");
    }
    if (flags & 2) {
        printf("MINREP tag=%s tight_states=%lld min_repairs=%lld hist(#n_odd-lowering cycles per tight state)", tag,
               tot.rep_states, tot.rep_min);
        for (int k = 0; k < 16; k++) printf(" %d:%lld", k, tot.rep_hist[k]);
        printf("\n");
    }
    return 0;
}
#endif
