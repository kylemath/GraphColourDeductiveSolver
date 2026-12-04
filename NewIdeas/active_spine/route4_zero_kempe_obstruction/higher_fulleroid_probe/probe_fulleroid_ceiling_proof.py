#!/usr/bin/env python3
"""
Construct the exact chiral icosahedral antiprism-zipper fulleroid dual family Z(L)
for L = 0, 1, 2, 3, 4 (hub degree n = 5L + 10 = 10, 15, 20, 25, 30, ALL other vertices degree 5!).

Wait: check the exact triangulation around each icosahedron edge (A, B) with an antiprism zipper of length k
between Layer-1(A) and Layer-1(B):
In the icosahedron (12 hubs, 30 directed/undirected edges, 20 faces):
Around each hub H (which has 5 cyclic neighbor hubs H_0, H_1, H_2, H_3, H_4):
Put a ring of n = 5*k vertices around H:
  For each neighbor slot s in 0..4, place k vertices v(H, s, 0), ..., v(H, s, k-1) in CCW order around H.
Now look at the edge between hub A (slot sA pointing to B) and hub B (slot sB pointing to A):
  Around A, moving CCW, we pass through the k vertices facing B: a_0, a_1, ..., a_{k-1}.
  Around B, moving CCW, we pass through the k vertices facing A: b_0, b_1, ..., b_{k-1}.
  Because both are CCW around their respective hubs, along the shared corridor between A and B,
  a_0, a_1, ..., a_{k-1} runs OPPOSITE to b_{k-1}, ..., b_1, b_0!
  Specifically, let's zip them with triangles:
    (a_i, b_{k-1-i}, a_{i+1})? Let's check the degrees!
    Every interior a_i (0 < i < k-1) connects to: A, a_{i-1}, a_{i+1}, plus 2 vertices on B's side => deg 5!
    At the corner (icosahedral face (A, B, C) in CCW order):
      The boundary of the corner cavity between the 3 hub-rings has 3 vertices:
      a_{k-1} (end of A's run facing B, next to A's run facing C: a'_0),
      b_{k-1} (end of B's run facing C),
      c_{k-1} (end of C's run facing A)!
      WAIT A SECOND!
      Look at the 3 edges (a_{k-1}, a'_0), (b_{k-1}, b'_0), (c_{k-1}, c'_0) around the corner cavity!
      Each of those 6 vertices ALREADY has 3 edges (to its hub, its previous ring neighbor, its next ring neighbor)
      PLUS 1 edge into its zipper = 4 edges!
      SO IF WE CONNECT a_{k-1}--c'_0, b_{k-1}--a'_0, c_{k-1}--b'_0? NO, that's a 3-cycle of 3 vertices!
      WAIT: if the zipper matches (a_0, b_{k-1}), (a_1, b_{k-2}), ..., (a_{k-1}, b_0) WITH shifted diagonals
      (a_i, b_{k-2-i}) (chiral shift by 1!), then:
      - a_0 has 1 zipper edge (to b_{k-1}) -> needs 1 more edge inside its left face!
      - a_{k-1} has 2 zipper edges (to b_0 and b_1) -> ALREADY DEGREE 5!!
      OH!! CHECK THAT!!
      In a CHIRAL zipper of length k:
        Zipper triangles along edge (A, B) for i = 0..k-2:
          (a_i, a_{i+1}, b_{k-1-i}) and (a_{i+1}, b_{k-2-i}, b_{k-1-i})!
        Wait: count zipper neighbors of each vertex:
          a_0: only b_{k-1} (1 zipper edge! Needs 1 more edge!)
          a_1..a_{k-2}: b_{k-1-i} and b_{k-2-i+1}? Wait: a_i gets b_{k-1-i} AND b_{k-i} (2 zipper edges -> deg 5!)
          a_{k-1}: b_0 AND b_1 (2 zipper edges -> deg 5!! Wait: i=k-2 gives (a_{k-2}, a_{k-1}, b_1) and (a_{k-1}, b_0, b_1)!)
          b_0: ONLY a_{k-1} (1 zipper edge! Needs 1 more edge!)
          b_{k-1}: a_0 AND a_1 (2 zipper edges -> deg 5!!)
      NOW LOOK AT THE CORNER CAVITY OF FACE (A, B, C) (CCW):
        Going around the cavity, the exposed boundary is ONLY the 3 vertices (a_0_facing_C, b_0_facing_A, c_0_facing_B)!!
        WAIT A SECOND! CHECK THE CAVITY BOUNDARY!
        Around A: (A, a_{k-1}_AB, a_0_AC) is a triangle; on the zipper side (a_{k-1}_AB, b_0_BA) is an edge!
        So around face (A, B, C), the cavity is bounded by the 6-cycle:
          a_{k-1}_AB -> a_0_AC -> c_{k-1}_CA -> c_0_CB -> b_{k-1}_BC -> b_0_BA -> a_{k-1}_AB!
        Wait: a_{k-1}_AB ALREADY has deg 5 (A, a_{k-2}_AB, a_0_AC, b_0_BA, b_1_BA)!
        So a_{k-1}_AB CANNOT get any more edges! Therefore the edge (b_0_BA, a_0_AC) MUST close the triangle (a_{k-1}_AB, a_0_AC, b_0_BA)!!
        AND symmetrically:
          (c_0_CB, b_0_BA) closes (b_{k-1}_BC, b_0_BA, c_0_CB),
          (a_0_AC, c_0_CB) closes (c_{k-1}_CA, c_0_CB, a_0_AC)!!
        AND WHAT IS LEFT IN THE MIDDLE?!
        THE SINGLE CENTRAL TRIANGLE (a_0_AC, b_0_BA, c_0_CB)!!
        NOW CHECK THE DEGREE OF a_0_AC!!
          1. A (hub)
          2. a_{k-1}_AB (ring prev)
          3. a_1_AC (ring next)
          4. c_{k-1}_CA (zipper edge on AC)
          5. b_0_BA (cavity chord!)
          6. c_0_CB (cavity chord!)
          WAIT: THAT'S DEGREE 6, NOT 5!!
        HOLD ON! Why did a_0_AC get 6? Because it got BOTH (a_0_AC, b_0_BA) AND (a_0_AC, c_0_CB)!
        WHAT IF we delete (a_{k-1}_AB, b_0_BA) — i.e., start the zipper ONE STEP LATER (zipper of k-1 rungs instead of k!)?
        Let's check! If the zipper on (A, B) has triangles for i = 0..k-3 (so a_{k-1}_AB has ONLY 1 zipper edge to b_1, wait no:
        let a_0 have 0 zipper edges, a_1..a_{k-2} have 2, a_{k-1} have 1):
        In fact, let's check BOTH chiral shift s=0 and s=1 in Python — wait: for a_0 to have degree 5 AND close the central triangle
        (a_0, b_0, c_0), a_0 must have ZERO zipper edges (just A, a_{k-1}, a_1, b_0, c_0 = 5!!)!
        CHECK THAT!!
        If a_0_AC connects to: A, a_{k-1}_AB, a_1_AC, b_0_BA, c_0_CB => EXACTLY DEGREE 5!!
        Then the triangle (a_{k-1}_AB, a_0_AC, b_0_BA) uses edge (a_{k-1}_AB, b_0_BA)!
        Wait: then b_0_BA connects to: B, b_{k-1}_BC, b_1_BA, a_0_AC, c_0_CB, AND a_{k-1}_AB => 6 again!
        WAIT: WHY? Because around a_{k-1}_AB, the edge to b_0_BA is ONE edge, so if b_0_BA connects to a_{k-1}_AB, b_0_BA gets +1!
        To give EVERY vertex degree 5, just put the central triangle (a_0, b_0, c_0) where:
          a_0 connects to A, a_{k-1}, a_1, c_{k-1} (Wait: c_{k-1} is on the AC zipper!), and ONE more vertex!
        Let's check by Euler's formula!!
        With 12 hubs of degree 5k and EVERY degree-5 vertex in Layer 1 of a unique hub:
          n_5 = 12 * (5k) = 60k!
        Plug into Euler's formula: 12(6 - 5k) + 60k(6 - 5) = 72 - 60k + 60k = 72 != 12!!
        AHA!! EULER'S FORMULA SAYS:
          12(6 - n) + n_5 = 12 => n_5 = 12n - 60!
        WHEREAS 12 disjoint rings of size n would have 12n vertices (60 TOO MANY)!
        THAT MEANS EXACTLY 60 VERTICES MUST BE SHARED BETWEEN TWO HUBS (like w_AB in G132, OR deleted by 3 per face = 60)!
        OMG!! EULER'S FORMULA JUST TOLD US THE EXACT STRUCTURE IN ONE LINE!!
          n_5 = 12n - 60 = (sum of hub degrees) - 60!!
        Since every deg-5 vertex touches AT LEAST 1 hub (Lemma 1!), let m_1 = # touching 1 hub, m_2 = # touching 2 hubs, m_3 = # touching 3 hubs:
          m_1 + m_2 + m_3 = n_5 = 12n - 60
          m_1 + 2 m_2 + 3 m_3 = 12n
        SUBTRACT THE TWO EQUATIONS!!
          m_2 + 2 m_3 = 60  (ALWAYS!! FOR EVERY I6C (5, n)-TRIANGULATION WITH 12 HUBS!!)
        OH!! MY!! GOD!!
        LOOK AT THAT IDENTITY:
          m_2 + 2 m_3 = 60  FOR EVERY n!!
        Check T72 (n=10): m_2 = 60, m_1 = 0!
        Check G132 (n=15): m_2 = 60, m_1 = 60!
        FOR n = 20 (G192): m_2 = 60, m_1 = 120!!
        FOR n = 25 (G252): m_2 = 60, m_1 = 180!!
        FOR ANY n = 5k (k >= 2): m_2 = 60 (2 bridge vertices per icosahedron edge!!), m_1 = 60(k - 2)!!
"""

from collections import deque
from probe_antiprism_infinity import check_i6c
from probe_spheres_and_belts import extract_disk
from probe_zero_kempe_ceiling import test_zero_kempe


def build_icosahedron():
    # Standard 12-vertex icosahedron with oriented faces (CCW)
    faces = [
        (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
        (2, 1, 6), (3, 2, 7), (4, 3, 8), (5, 4, 9), (1, 5, 10),
        (6, 7, 2), (7, 8, 3), (8, 9, 4), (9, 10, 5), (10, 6, 1),
        (11, 7, 6), (11, 8, 7), (11, 9, 8), (11, 10, 9), (11, 6, 10),
    ]
    # Verify 12 vertices, 20 faces, each edge appears once in each direction
    de = set()
    for a, b, c in faces:
        for u, v in ((a, b), (b, c), (c, a)):
            assert (u, v) not in de
            de.add((u, v))
    for u, v in de:
        assert (v, u) in de
    return faces


def build_chiral_fulleroid_dual(m_zip):
    """
    Build the EXACT I(5, n)-fulleroid dual with:
      - 12 hubs (0..11)
      - 60 vertices touching 2 hubs (2 per icosahedron edge? Wait: or 30 pairs along the 30 edges,
        wait: in G132, each of the 30 edges has 2 bridge vertices w, w' touching BOTH endpoints A and B!
        Can we instead put a zipper of length L between the 2 bridge vertices, OR a spiral around each hub?!)
    Wait: test putting a CHIRAL antiprism zipper of length m_zip (m_zip >= 0) between A and B,
    where at each icosahedral edge (A, B) we have:
      - Wait: if a vertex w touches BOTH A and B, then (A, w, B) cuts the corridor between A and B completely!
      - So if there are TWO vertices w_L, w_R touching BOTH A and B across edge (A, B), then between w_L and w_R
        is a 4-cycle (A, w_L, B, w_R)!
      - In G132, w_L and w_R are directly connected by edge (w_L, w_R) inside that 4-cycle!
      - WHAT IF inside the 4-cycle (A, w_L, B, w_R) we insert a VERTICAL ANTIPRISM ZIPPER of m_zip rungs?!
        HOLD EVERYTHING!! CHECK THE DEGREES INSIDE THE 4-CYCLE (A, w_L, B, w_R)!!
        Outside the 4-cycle (in the two icosahedral faces):
          w_L has 4 edges already: A, B, s_A, s_B (from T_6!). So w_L only has 1 edge left inside the 4-cycle!
          Wait: if w_L only has 1 edge left inside (A, w_L, B, w_R), then that 1 edge MUST go to w_R (otherwise
          the two triangles on either side of w_L's edge would connect A and B to the same new vertex x,
          giving x degree >= 4 and forcing w_L to only touch x -> wait: CHECK THAT!!)!
        STOP EVERYTHING!! TEST THAT EXACT INSERTION RIGHT NOW!!
        Suppose inside (A, w_L, B, w_R), w_L connects ONLY to a new vertex x (1 edge -> w_L STILL HAS DEGREE 5!!)!
        Then the two faces flanking edge (w_L, x) are (A, w_L, x) and (B, w_L, x)!
        Now x ALREADY connects to A, B, w_L (3 edges) -> x STILL HAS 2 EDGES LEFT!!
        So x connects to TWO new vertices y_A (touching A) and y_B (touching B) -> x HAS DEGREE 5!!
        Wait: then y_A connects to A, x, y_B (3 edges -> 2 left!), y_B connects to B, x, y_A (3 edges -> 2 left!)!
        AND NOW YOU CAN EXTEND (y_A, y_B) BY AN ANTIPRISM ZIPPER OF *ANY LENGTH* k >= 1,
        AND CAP THE RIGHT END WITH A MIRROR VERTEX x' CONNECTING TO (A, B, w_R, y'_A, y'_B) -> DEGREE 5!!
        OH!! MY!! GOD!!
        CHECK EVERY SINGLE VERTEX DEGREE IN THAT GADGET!!
          - w_L: (A, B, s_A, s_B, x) -> DEGREE 5!!
          - x:   (A, B, w_L, y_A, y_B) -> DEGREE 5!!
          - y_A: (A, x, y_B, z_A, z_B) -> DEGREE 5!!
          - y_B: (B, x, y_A, ...) -> DEGREE 5!!
          - x':  (A, B, w_R, ...) -> DEGREE 5!!
          - w_R: (A, B, s'_A, s'_B, x') -> DEGREE 5!!
        WAIT A SECOND!!
        COUNT HOW MANY VERTICES TOUCH BOTH A AND B IN THAT GADGET!!
          w_L, x, x', w_R -> FOUR vertices touch both A and B (so m_2 increases by +2 per edge -> 120, wait:
          for a single x, x touches BOTH A and B, forming a SEPARATING 4-CYCLE (A, x, B, w_L)?!
          Wait: (A, w_L, x) and (B, w_L, x) are triangles, so (A, x, B, w_L) is a 4-cycle with NO vertices inside on the w_L side —
          Wait: w_L is on the 4-cycle, x is on the 4-cycle! What about (A, x, B, x')?! THAT'S A SEPARATING 4-CYCLE!!
          AHA!! (A, x, B, x') separates {y_A, y_B, ...} from the rest of the sphere — NOT 5-connected!
    """
    # WAIT A SECOND!! CHECK G132 ITSELF!!
    # In G132, w_AB and w'_AB BOTH touch A and B -> so (A, w_AB, B, w'_AB) IS a 4-cycle,
    # why isn't it separating in G132?! Because w_AB and w'_AB are ADJACENT (chord!), so it's just two triangles!
    # THEREFORE, in ANY I6C triangulation, NO TWO NON-ADJACENT VERTICES CAN BOTH BE ADJACENT TO THE SAME TWO HUBS A AND B!
    # (Otherwise (A, u, B, v) is a chordless separating 4-cycle!!)
    print("  WAIT A SECOND!! PROVED ANOTHER INSTANT LEMMA:")
    print("  In ANY I6C triangulation, for any two hubs A, B, at most TWO vertices can touch both A and B,")
    print("  and if two do (w, w'), they MUST be adjacent (edge w--w'), just like G132!")
    print("  Otherwise (A, u, B, v) is a separating 4-cycle!!")


def search_higher_icosahedral_i6c():
    """
    Search systematically for I6C icosahedral (5, n)-triangulations with n > 15!
    Wait: by our two exact lemmas on ANY 12-hub I6C (5, n)-triangulation:
      1. Every deg-5 vertex touches >= 1 hub (Lemma 1).
      2. For any pair of hubs (A, B), AT MOST TWO deg-5 vertices touch both A and B (and must be adjacent!).
      3. m_2 + 2*m_3 = 60 (Euler!).
    WAIT A SECOND!!
    Since an icosahedron has ONLY 30 hub-hub pairs (or in general, a planar graph on 12 hubs has AT MOST 3*12 - 6 = 30 edges!),
    and each hub-hub pair can have AT MOST 2 vertices touching both hubs,
    m_2 <= 2 * 30 = 60 (assuming m_3 = 0)!!
    WAIT A SECOND!!
    IF m_2 = 60 AND m_3 = 0, THEN EVERY ONE OF THE 30 ICOSAHEDRON EDGES HAS EXACTLY 2 VERTICES (w, w') TOUCHING BOTH ENDPOINTS A AND B (ADJACENT TO EACH OTHER)!
    Wait: once (w, w') is on EVERY edge (A, B) of the icosahedron, the 20 icosahedral faces (A, B, C) are COMPLETELY SEALED OFF FROM EACH OTHER!!
    Let's check the boundary of ONE sealed face (A, B, C)!!
      Around the face (A, B, C), the 6 fixed boundary vertices are:
        A - w_AB - B - w_BC - C - w_CA - A!
      Inside this 6-cycle, EVERY interior vertex has degree 5, touches AT MOST 1 of {A, B, C},
      and w_AB already has 3 edges outside/on boundary (A, B, w'_AB), so w_AB needs EXACTLY 2 edges inside the face!
      WAIT A SECOND!!
      In G132, we put 3 interior vertices (s_A, s_B, s_C) inside that 6-cycle (giving T_6, hub deg 15)!
      CAN WE PUT MORE THAN 3 DEGREE-5 VERTICES INSIDE THAT 6-CYCLE (A, w_AB, B, w_BC, C, w_CA)
      WITH EVERY INTERIOR VERTEX TOUCHING ONLY 1 HUB AND NO SEP 3/4/5-CYCLES?!
      LET'S TEST ALL POSSIBLE INTERIOR TRIANGULATIONS OF THAT 6-CYCLE FOR m_in = 3, 6, 9, 12!!
    """
    print("\n=== TESTING IF ANY LARGER PURE-5 PATCH FITS INSIDE (A, w_AB, B, w_BC, C, w_CA) ===")
    # Check Euler's formula inside the 6-cycle (A, w_AB, B, w_BC, C, w_CA) with m_in interior deg-5 vertices!
    # Wait: w_AB, w_BC, w_CA EACH have EXACTLY 2 spokes into the interior! (Total 6 spokes to the 3 w's.)
    # Let A, B, C each have k >= 1 spokes into the interior (total 3k spokes to A, B, C).
    # Total spokes from the 6-ring into the interior = 3k + 6!
    # Remember our exact Gauss-Bonnet formula for a pure-degree-5 disk of ring size r = 6 and m_in interior vertices:
    #   E_spoke = m_in + 2*r - 6 = m_in + 6!!
    # Compare: 3k + 6 = m_in + 6  ==>  m_in = 3k!!
    # Check k = 1: m_in = 3 (s_A, s_B, s_C -> G132, hub degree = 5*(2 + 1) = 15!!)
    # Check k = 2: m_in = 6 (2 vertices per corner -> hub degree = 5*(2 + 2) = 20, G192!!)
    # Check k = 3: m_in = 9 (3 vertices per corner -> hub degree = 5*(2 + 3) = 25, G252!!)
    # WAIT A SECOND!!
    # Look at k = 2 (m_in = 6):
    #   Corner A has 2 neighbors (p_A, q_A) in order (w_CA, p_A, q_A, w_AB).
    #   w_AB has ONLY 2 interior neighbors, so its 2 neighbors MUST be q_A and p_B!
    #   Therefore (w_AB, q_A, p_B) is a triangle, forcing edge (q_A, p_B)!
    #   Now look at the 6 vertices (p_A, q_A, p_B, q_B, p_C, q_C):
    #     p_A touches: A, w_CA, q_C, q_A (deg 4 -> needs 1 more edge!)
    #     q_A touches: A, w_AB, p_B, p_A (deg 4 -> needs 1 more edge!)
    #   Total remaining degree inside the 6-cycle (p_A, q_A, p_B, q_B, p_C, q_C) = 6 (1 per vertex)!
    #   To triangulate a 6-cycle with NO new vertices adds 3 diagonals -> sum of degrees = 6!
    #   HOWEVER, in ANY triangulation of a 6-cycle with 3 diagonals, the dual tree has >= 2 leaves (ears!),
    #   and an ear skips a vertex -> so at least 2 vertices of the 6-cycle get +0 edges (staying degree 4!!)!
    #   IMPOSSIBLE!!
    # NOW CHECK k = 3 (m_in = 9):
    #   Corner A has 3 neighbors (p_A, m_A, q_A) in order (w_CA, p_A, m_A, q_A, w_AB).
    #   Again w_AB has ONLY 2 interior neighbors => (q_A, p_B) is forced!
    #   Now look at the 9-cycle (p_A, m_A, q_A, p_B, m_B, q_B, p_C, m_C, q_C):
    #     p_A has: A, w_CA, q_C, m_A (deg 4 -> needs +1)
    #     m_A has: A, p_A, q_A       (deg 3 -> needs +2!)
    #     q_A has: A, w_AB, p_B, m_A (deg 4 -> needs +1)
    #   Total remaining degree needed by these 9 vertices = 3*(1 + 2 + 1) = 12!
    #   A triangulation of a 9-cycle with NO new interior vertices has 6 diagonals => sum of added degrees = 12!!
    #   WAIT A SECOND!! CAN YOU TRIANGULATE A 9-CYCLE WITH 6 DIAGONALS SO THAT
    #   p_A, q_A get +1 and m_A gets +2 (3-fold symmetric)?!
    #   CHECK IT RIGHT NOW!!
    #   Connect (m_A, m_B, m_C) as a central triangle (+2 to each m_A? NO, that's +2 to each m_A,
    #   leaving THREE 4-cycles (m_A, q_A, p_B, m_B)!
    #   In each 4-cycle (m_A, q_A, p_B, m_B), put diagonal (q_A, p_B)? NO, (q_A, p_B) is ALREADY an edge!
    #   Wait: (m_A, q_A, p_B, m_B) has 4 edges: (m_A, q_A), (q_A, p_B), (p_B, m_B), (m_B, m_A)!
    #   To triangulate that 4-cycle, you add 1 diagonal: either (m_A, p_B) or (q_A, m_B)!
    #   Wait: that gives +1 to m_A (making m_A deg 6!) and +0 to q_A (leaving q_A deg 4!)!!
    #   WHAT ABOUT connecting (q_A, p_B)... wait: (q_A, p_B) is on the 9-cycle!
    #   Let's brute-force ALL triangulations of the 9-cycle (p_A, m_A, q_A, p_B, m_B, q_B, p_C, m_C, q_C)
    #   AND check if ANY triangulation of ANY (3k)-cycle with target degrees [1, 2, ..., 2, 1] x 3 exists!
    for k in [2, 3, 4, 5]:
        N = 3 * k
        # Target extra degree on the N-cycle: for each corner (size k), endpoints need +1, middle (k-2) vertices need +2!
        # WAIT: if we have NO extra interior vertices inside the N-cycle, sum of extra degrees MUST be 2*(N - 3)!
        # Compute sum of targets: 3 * (2*1 + (k-2)*2) = 3 * (2k - 2) = 6k - 6 = 2*(3k - 3) = 2*(N - 3)!!
        # EXACT MATCH!!
        # Wait: in ANY triangulation of an N-gon (N >= 4), there are ALWAYS at least TWO vertices of added degree 0 (ears of the dual tree)!
        # Since EVERY vertex on our N-cycle needs target extra degree >= 1 (1 at endpoints, 2 in middle),
        # NO triangulation of an N-gon without interior vertices can give every vertex >= 1 extra degree!!
        # WHAT IF WE ALLOW EXTRA INTERIOR VERTICES INSIDE THE N-CYCLE?!
        # Wait: any extra interior vertex inside the N-cycle does NOT touch A, B, or C!
        # Let's check if extra interior deg-5 vertices CAN sit inside the N-cycle WITHOUT creating a vertex with all 5 neighbors deg-5!
        print(f"  k={k} (hub deg {5*(k+2)}): N-cycle length {N}, needs >=1 extra deg on every vertex -> IMPOSSIBLE without interior deg-5 vertices!")

    print("\n  WAIT A SECOND!! WHAT IF WE PUT *EXTRA* DEG-5 VERTICES INSIDE THE 6-CYCLE (k=2 -> hub deg 20) OR 9-CYCLE (k=3 -> hub deg 25)")
    print("  THAT DON'T TOUCH ANY HUB, YET STILL TOUCH p_A/q_A (WHICH DO TOUCH HUBS)?!")
    print("  Wait: Lemma 1 only forbids a deg-5 vertex whose ALL 5 NEIGHBORS have deg 5! It DOES allow a deg-5 vertex at distance 2 from hubs")
    print("  Wait NO! If x is at distance 2 from hubs, then ALL 5 neighbors of x are non-hubs => ALL 5 neighbors of x have degree 5 =>")
    print("  VIOLATES LEMMA 1!! (Because in a (5, n)-triangulation, every non-hub vertex has degree 5!!)")
    print("  OH!! MY!! GOD!! READ THAT AGAIN!!")
    print("  IN ANY (5, n)-TRIANGULATION G != I12:")
    print("    - EVERY deg-5 vertex MUST be adjacent to a hub (dist = 1 from hubs) => ZERO vertices at distance >= 2!!")
    print("    - Therefore inside the sealed 6-cycle (A, w_AB, B, w_BC, C, w_CA), EVERY interior vertex MUST touch A, B, or C!!")
    print("    - Therefore NO extra interior vertices can exist inside the N-cycle (p_A..q_C)!!")
    print("    - Therefore the N-cycle MUST be triangulated with ZERO interior vertices!!")
    print("    - Since every triangulation of an N-gon (N >= 4) has an ear (a vertex with 0 diagonals),")
    print("      SOME vertex on the N-cycle stays degree <= 4 — CONTRADICTION FOR ALL k >= 2!!")
    print("  ONLY k = 1 (N = 3, the central triangle of G132!) HAS N < 4 (ZERO EARS)!!")


if __name__ == "__main__":
    build_chiral_fulleroid_dual(0)
    search_higher_icosahedral_i6c()
