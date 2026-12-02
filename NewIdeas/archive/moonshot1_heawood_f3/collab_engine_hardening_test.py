#!/usr/bin/env python3
"""
collab_engine_hardening_test.py -- memory-safety and input-robustness audit of collab_s5engine.c.

What it does (single-threaded, a few seconds):
  1. compiles the engine CLI and an API test driver with  -Wall -Wextra -Wpedantic -fsanitize=address,undefined
     and requires ZERO compiler warnings;
  2. runs the sanitized CLI and the optimised CLI on the same inputs (plantri planar code and the text format;
     class graphs, all small triangulation duals, and non-planar graphs where Phi/Psi local minima exist, so
     all three search phases execute) and requires byte-identical results and no sanitizer report;
  3. runs every public library entry point (set_graph, enum_pms, potential, analyze, profile, min_drop_len,
     random_walk, census with all flags) under the sanitizers through a small C driver, and compares its checksum
     with the unsanitized build;
  4. feeds malformed inputs (truncated record, odd / zero / oversized n, out-of-range and negative ids, ids that
     would alias after narrowing to a byte, self-loop, parallel edge, asymmetric adjacency, disconnected graph,
     broken planar code) and requires a clean rejection: never a crash, never a sanitizer report, never a
     SUMMARY that silently includes the bad graph.
Exit code 0 iff everything passes.
"""
from __future__ import annotations

import os
import random
import subprocess
import sys

import collab_s5 as s5

HERE = os.path.dirname(os.path.abspath(__file__))
B = s5.BUILD
SRC = s5.SRC
ASAN_CLI = os.path.join(B, "s5engine_asan")
API_SRC = os.path.join(B, "s5_apitest.c")
API_ASAN = os.path.join(B, "s5_apitest_asan")
API_OPT = os.path.join(B, "s5_apitest_opt")
SAN = ["-fsanitize=address,undefined", "-fno-omit-frame-pointer", "-g", "-O1"]
WARN = ["-Wall", "-Wextra", "-Wpedantic"]

API_DRIVER = r'''
#include "%s"
#include <stdio.h>
/* API test driver: text graphs on stdin; exercises every library entry point; prints one checksum line per graph */
int main(void) {
    static u8 adj[3 * MAXN];
    static u8 *pms;
    char name[128];
    pms = malloc((size_t)400000 * MAXN);
    if (!pms) return 9;
    for (;;) {
        int n;
        if (scanf("%%127s %%d", name, &n) != 2) break;
        if (n < 4 || n > MAXN || (n & 1)) return 3;
        for (int u = 0; u < n; u++) {
            int a, b, c;
            if (scanf("%%d %%d %%d", &a, &b, &c) != 3) return 3;
            if (a < 0 || b < 0 || c < 0 || a >= n || b >= n || c >= n) return 3;
            adj[3 * u] = (u8)a; adj[3 * u + 1] = (u8)b; adj[3 * u + 2] = (u8)c;
        }
        int rc = s5_set_graph(n, adj);
        if (rc) { printf("%%s rejected %%d\n", name, rc); continue; }
        i64 k = s5_enum_pms(pms, 400000);
        if (k > 400000) { printf("%%s too_many\n", name); continue; }
        unsigned long long h = 1469598103934665603ULL;
        i64 ncls[8] = {0};
        for (i64 i = 0; i < k; i++) {
            const u8 *m = pms + (size_t)i * (size_t)n;
            int pot[3];
            S5Result r;
            S5Profile p;
            i64 nodes = 0;
            if (s5_potential(m, pot)) return 4;
            if (s5_analyze(m, 2000000000LL, &r)) return 4;
            if (s5_profile(m, 2000000000LL, 1, 0, &p)) return 4;
            int L = s5_min_drop_len(m, 0, 2000000000LL, &nodes);
            ncls[r.cls]++;
            /* internal consistency of the three entry points */
            if (r.n_odd != pot[0] || p.n_odd != pot[0] || r.n_cyc != pot[2]) return 5;
            if ((r.cls == 1) != (p.n_drop > 0)) return 5;
            if ((r.cls == 1) != (L > 0)) return 5;
            if (r.cls == 1 && L != p.min_len_drop) return 5;
            if (r.cls == 2 && p.n_phi == 0) return 5;
            if ((r.cls == 3 || r.cls == 4) && p.n_phi != 0) return 5;
            h = (h ^ (unsigned long long)(r.cls * 131 + pot[0] * 17 + pot[1] * 7 + pot[2] + p.n_cycles * 1009 + p.n_drop * 31 + p.n_phi * 3 + L)) * 1099511628211ULL;
        }
        /* random walk must return perfect matchings */
        if (k > 0) {
            static u8 w[MAXN];
            memcpy(w, pms, (size_t)n);
            for (int rep = 0; rep < 5; rep++) {
                int pot[3];
                int done = s5_random_walk(w, 50, 0, 12345ULL + (unsigned long long)rep);
                if (done < 0 || s5_potential(w, pot)) return 6;
                h = (h ^ (unsigned long long)(done * 7 + pot[0])) * 1099511628211ULL;
            }
        }
        S5Census c;
        static u8 hits[64 * (MAXN + 1)], hard[MAXN];
        s5_census(2000000000LL, 0, 3, &c, hits, 64, hard);
        if (c.n_pm != k) return 7;
        for (int q = 1; q <= 4; q++) if (c.cls[q] != ncls[q]) return 7;
        printf("%%s n=%%d pm=%%lld cls=%%lld/%%lld/%%lld/%%lld/%%lld regB=%%lld repmin=%%lld hash=%%llx\n", name, n, k,
               ncls[0], ncls[1], ncls[2], ncls[3], ncls[4], c.n_regB, c.rep_min, h);
    }
    free(pms);
    return 0;
}
'''


def cc(args, out):
    r = subprocess.run(["cc", *args, "-o", out], capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).strip()


def run(binary, data, args=(), text=False):
    env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0:abort_on_error=0", UBSAN_OPTIONS="print_stacktrace=1")
    r = subprocess.run(["nice", "-n", "10", binary, *args], input=data, capture_output=True, env=env,
                       text=text, timeout=600)
    return r.returncode, r.stdout, r.stderr


def strip_secs(out: bytes) -> bytes:
    return b"\n".join(ln.split(b" secs=")[0] for ln in out.splitlines())


def sanitizer_clean(err) -> bool:
    e = err if isinstance(err, str) else err.decode("utf8", "replace")
    return ("AddressSanitizer" not in e) and ("runtime error" not in e) and ("UndefinedBehaviorSanitizer" not in e)


def gp(m, k):
    adj = [[] for _ in range(2 * m)]
    for i in range(m):
        adj[i] = [(i - 1) % m, (i + 1) % m, m + i]
        adj[m + i] = [i, m + (i + k) % m, m + (i - k) % m]
    return s5.PCG(adj, "GP_%d_%d" % (m, k))


def rand_cubic(n, seed):
    rng = random.Random(seed)
    while True:
        pts = [v for v in range(n) for _ in range(3)]
        rng.shuffle(pts)
        adj = [set() for _ in range(n)]
        ok = True
        for i in range(0, len(pts), 2):
            a, b = pts[i], pts[i + 1]
            if a == b or b in adj[a]:
                ok = False
                break
            adj[a].add(b)
            adj[b].add(a)
        if not ok:
            continue
        try:
            G = s5.PCG([sorted(a) for a in adj], "rand%d_%d" % (n, seed))
            G.load()
        except ValueError:
            continue
        return G


def main() -> int:
    s5.build()
    ok = True

    def check(cond, msg):
        nonlocal ok
        print("  [%s] %s" % ("ok" if cond else "FAIL", msg))
        ok &= bool(cond)

    print("1. sanitizer builds (-Wall -Wextra -Wpedantic -fsanitize=address,undefined)")
    rc, msg = cc(WARN + SAN + ["-DS5_MAIN", SRC], ASAN_CLI)
    check(rc == 0 and msg == "", "CLI builds with zero warnings" + ("" if not msg else ":\n" + msg))
    open(API_SRC, "w").write(API_DRIVER % SRC)
    rc, msg = cc(WARN + SAN + [API_SRC], API_ASAN)
    check(rc == 0 and msg == "", "API driver builds with zero warnings" + ("" if not msg else ":\n" + msg))
    rc2, msg2 = cc(["-O3", API_SRC], API_OPT)
    check(rc2 == 0, "API driver builds optimised")

    print("2. sanitized CLI == optimised CLI on real inputs")
    jobs = []
    if os.path.exists(s5.PLANTRI):
        for opts, orders in ((["-m5", "-c4"], (12, 14, 15, 16, 17, 18, 19, 20)), ([], (4, 5, 6, 7, 8, 9, 10)),
                             (["-c4"], (6, 8, 10, 12))):
            for nv in orders:
                data = subprocess.run([s5.PLANTRI, *opts, "-d", str(nv)], capture_output=True).stdout
                jobs.append(("plantri %s %d" % (" ".join(opts), nv), data, ["--minrep"]))
    nonplanar = [gp(5, 2), gp(7, 2), gp(9, 2), gp(8, 3)] + [rand_cubic(n, sd) for n in (12, 14, 16, 18, 20) for sd in range(6)]
    txt = "".join(G.to_txt() for G in nonplanar).encode()
    jobs.append(("non-planar text input (Phi/Psi minima present)", txt, ["--txt", "--minrep", "--verbose"]))
    saw_minima = False
    for name, data, args in jobs:
        ra, oa, ea = run(ASAN_CLI, data, args)
        rb, ob, eb = run(s5.CLI, data, args)
        same = strip_secs(oa) == strip_secs(ob) and ra == 0 and rb == 0
        if b"PSIMIN=" in oa and any(int(x.split(b"=")[1]) > 0 for ln in oa.splitlines() if ln.startswith(b"G ")
                                     for x in ln.split() if x.startswith(b"PSIMIN=")):
            saw_minima = True
        check(same and sanitizer_clean(ea), "%-48s identical, sanitizers silent" % name)
    check(saw_minima, "inputs exercised the Phi/Psi local-minimum branches (non-planar controls)")

    print("3. every library entry point under the sanitizers")
    api_graphs = [s5.dual_of_triangulation(s5.icosahedron_faces(), "dodecahedron"),
                  s5.dual_of_triangulation(s5.barrel_faces(3), "barrel3")] + nonplanar[:10]
    if os.path.exists(s5.PLANTRI):
        api_graphs += list(s5.plantri_duals(16)) + list(s5.plantri_duals(9, opts=()))[:20]
    data = "".join(G.to_txt() for G in api_graphs)
    ra, oa, ea = run(API_ASAN, data, text=True)
    rb, ob, eb = run(API_OPT, data, text=True)
    check(ra == 0 and rb == 0, "API driver exit codes 0 (internal cross-consistency of analyze / profile / min_drop_len / census)"
          + ("" if ra == 0 and rb == 0 else " -> %d / %d" % (ra, rb)))
    check(oa == ob and len(oa.splitlines()) == len(api_graphs), "sanitized and optimised API checksums identical on %d graphs" % len(api_graphs))
    check(sanitizer_clean(ea), "sanitizers silent")

    print("4. malformed inputs are rejected cleanly")
    k4 = "k4 4\n1 2 3\n0 2 3\n0 1 3\n0 1 2\n"
    bad_txt = {
        "truncated record": "t 4\n1 2 3\n0 2 3\n0 1",
        "odd n": "o 5\n1 2 3\n0 2 3\n0 1 3\n0 1 2\n0 1 2\n",
        "n = 0": "z 0\n",
        "n too large": "big 300\n",
        "id == n": "r 4\n1 2 4\n0 2 3\n0 1 3\n0 1 2\n",
        "negative id": "neg 4\n1 2 -1\n0 2 3\n0 1 3\n0 1 2\n",
        "id aliasing after byte narrowing (259 -> 3)": "al 4\n1 2 259\n0 2 3\n0 1 3\n0 1 2\n",
        "self-loop": "sl 4\n0 2 3\n0 2 3\n0 1 3\n0 1 2\n",
        "parallel edge": "pe 4\n1 1 2\n0 0 3\n0 3 3\n1 2 2\n",
        "asymmetric adjacency": "as 6\n1 2 3\n0 2 3\n0 1 4\n0 1 5\n2 5 3\n3 4 2\n",
        "disconnected (two K4)": "dc 8\n1 2 3\n0 2 3\n0 1 3\n0 1 2\n5 6 7\n4 6 7\n4 5 7\n4 5 6\n",
    }
    for name, body in bad_txt.items():
        for binary in (ASAN_CLI, s5.CLI):
            rc, out, err = run(binary, k4 + body, ["--txt"], text=True)
            graphs_counted = [ln for ln in out.splitlines() if ln.startswith("SUMMARY")]
            counted = int(graphs_counted[0].split("graphs=")[1].split()[0]) if graphs_counted else 0
            clean = sanitizer_clean(err) and rc in (0, 3) and counted <= 1 and ("rejected" in err or "input error" in err)
            if not clean:
                break
        check(clean, "%-45s -> rejected (exit %d), K4 before it still counted: %s" % (name, rc, counted == 1 or rc == 3))
    bad_pc = {"planar code: vertex with 2 neighbours": bytes([4, 2, 3, 0, 1, 3, 4, 0, 1, 2, 4, 0, 1, 2, 3, 0]),
              "planar code: truncated": bytes([4, 2, 3, 4, 0, 1, 3]),
              "planar code: 2-byte format marker": bytes([0, 1, 0])}
    for name, body in bad_pc.items():
        rc, out, err = run(ASAN_CLI, b">>planar_code<<" + body)
        check(rc == 3 and sanitizer_clean(err) and b"SUMMARY" not in out, "%-45s -> exit 3, no summary" % name)
    try:
        s5.PCG([[1, 1, 2], [0, 0, 3], [0, 3, 3], [1, 2, 2]])
        check(False, "python PCG constructor rejects parallel edges")
    except ValueError:
        check(True, "python PCG constructor rejects parallel edges")

    print("RESULT:", "ALL HARDENING CHECKS PASSED" if ok else "FAILURES ABOVE")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
