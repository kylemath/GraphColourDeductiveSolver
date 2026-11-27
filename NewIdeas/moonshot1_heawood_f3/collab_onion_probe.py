#!/usr/bin/env python3
"""
collab_onion_probe.py -- "onion" adversaries: nested monochromatic rings of alternating parity.

T = pole, ring_0, ring_1, ..., ring_{L-1}, pole, every ring a cycle of T, consecutive rings joined by a
triangulated annulus, and the 2-colouring that makes every ring monochromatic (colours alternate ring to ring).
The 2-factor cycle between ring_r and ring_{r+1} has length |ring_r| + |ring_{r+1}|, so choosing ring sizes of
alternating parity makes EVERY 2-factor cycle odd and every odd cycle adjacent to the next one: a tight state
with n_odd = #cycles, the most "odd" state a tube can carry.  Step 5 predicts a single alternating cycle
lowering n_odd.  This script builds such graphs (checking class membership), and asks the exact engine.
"""
from __future__ import annotations

import itertools
import random
import sys

import collab_s5 as s5


def annulus_word(a: int, b: int, rng=None, min_a=1, min_b=1):
    """Cyclic word with a letters 'A' and b letters 'B'. Start edge is a_0-b_0; 'A' advances on ring A
    (triangle a_i a_{i+1} b_j), 'B' advances on ring B (triangle a_i b_j b_{j+1}).  Balanced unless rng given."""
    if rng is None:
        word, ea = [], 0
        for k in range(a + b):  # Bresenham-style balanced interleaving
            if (ea + a) * 1.0 / (a + b) >= 0.5 and word.count("A") < a and (k * a) // (a + b) < ((k + 1) * a) // (a + b):
                word.append("A")
            else:
                word.append("B")
        if word.count("A") != a:
            word = ["A" if (k * a) // (a + b) < ((k + 1) * a) // (a + b) else "B" for k in range(a + b)]
        return word
    w = ["A"] * a + ["B"] * b
    rng.shuffle(w)
    return w


def onion_faces(sizes, words=None, pole_top=True, pole_bot=True):
    """Triangles of the onion with ring sizes `sizes`; words[r] is the annulus word between ring r and r+1."""
    L = len(sizes)
    base, rings = 2, []
    for s in sizes:
        rings.append(list(range(base, base + s)))
        base += s
    faces = []
    for i in range(sizes[0]):
        faces.append((0, rings[0][i], rings[0][(i + 1) % sizes[0]]))
    for i in range(sizes[-1]):
        faces.append((1, rings[-1][i], rings[-1][(i + 1) % sizes[-1]]))
    for r in range(L - 1):
        A, B = rings[r], rings[r + 1]
        a, b = len(A), len(B)
        w = words[r] if words else annulus_word(a, b)
        assert w.count("A") == a and w.count("B") == b
        i = j = 0
        for ch in w:
            if ch == "A":
                faces.append((A[i % a], A[(i + 1) % a], B[j % b]))
                i += 1
            else:
                faces.append((A[i % a], B[j % b], B[(j + 1) % b]))
                j += 1
    return faces, rings


def onion_state(sizes, words=None):
    faces, rings = onion_faces(sizes, words)
    try:
        G = s5.dual_of_triangulation(faces, "onion_" + "-".join(map(str, sizes)))
    except (AssertionError, ValueError):
        return None
    col = {0: 0, 1: (len(sizes) + 1) & 1}
    for r, ring in enumerate(rings):
        for v in ring:
            col[v] = (r + 1) & 1
    try:
        mate = G.code_to_pm(s5.code_from_vertex_colouring(G, col))
    except ValueError:
        return None
    return G, mate


def main() -> int:
    rng = random.Random(7)
    patterns = []
    for L in (3, 5, 7, 9, 11, 13, 15, 17):
        patterns.append([5 if r % 2 == 0 else 6 for r in range(L)])
        patterns.append([6 if r % 2 == 0 else 7 for r in range(L)])
        patterns.append([7 if r % 2 == 0 else 8 for r in range(L)])
        patterns.append([5 if r % 2 == 0 else 8 for r in range(L)])
    for half in (3, 4, 5, 6):  # diamonds 5,6,7,...,k,...,7,6,5
        up = list(range(5, 5 + half))
        patterns.append(up + up[-2::-1])
    seen_cls = {}
    total = in_class = n_tight = n_allodd = max_nodd = 0
    worst = None
    print("%-44s %4s %5s %-14s %-22s %s" % ("ring sizes", "n", "class", "(n_odd,d_odd,#cyc)", "verdict", "witness |A| -> n_odd"))
    for sizes in patterns:
        tries = [None] + [[annulus_word(sizes[r], sizes[r + 1], rng) for r in range(len(sizes) - 1)] for _ in range(60)]
        shown = False
        for words in tries:
            st = onion_state(sizes, words)
            if st is None:
                continue
            G, mate = st
            if G.n > 256:
                continue
            rep = G.class_report()
            total += 1
            if not rep.get("in_class"):
                continue
            in_class += 1
            r = G.analyze(mate, node_limit=300_000_000)
            if r["n_odd"] == 0:
                continue
            n_tight += (r["d_odd"] == r["n_odd"])
            n_allodd += (r["n_odd"] == r["n_cyc"])
            max_nodd = max(max_nodd, r["n_odd"])
            seen_cls[r["cls"]] = seen_cls.get(r["cls"], 0) + 1
            if r["cls"] != 1:
                print("  !!! NOT cls 1:", sizes, r["cls"], G.to_hex(), bytes(mate).hex())
                worst = (sizes, r["cls"])
            if not shown:
                shown = True
                print("%-44s %4d %5s %-14s %-22s %d -> %d   (nodes %d)" % (
                    "-".join(map(str, sizes)), G.n, "c5" if rep["cyclic_edge_conn_ge5"] else "c4",
                    (r["n_odd"], r["d_odd"], r["n_cyc"]), s5.CLS_NAME[r["cls"]], len(r["wit"]), r["wit_nodd"], r["nodes"]))
    print("\nonion states built: %d, in the Step 5 class: %d (tight: %d, every cycle odd: %d, largest n_odd: %d), "
          "verdicts by class: %s" % (total, in_class, n_tight, n_allodd, max_nodd, seen_cls))
    print("RESULT:", "every in-class onion state has a single cycle lowering n_odd" if set(seen_cls) <= {1} else "see !!! lines")
    return 0


if __name__ == "__main__":
    sys.exit(main())
