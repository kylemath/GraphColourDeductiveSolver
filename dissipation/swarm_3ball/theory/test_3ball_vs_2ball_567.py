"""Check mirror/chiral symmetry of world_567_7_std.pkl and inspect the 6 rrz core receivers."""
import pickle

PKL = "/Users/fulkanjou/GraphColour/dissipation/w16/data/world_567_7_std.pkl"

def canon_dihedral(seq):
    n = len(seq)
    best = seq
    for r in range(n):
        t1 = seq[r:] + seq[:r]
        if t1 < best: best = t1
        rev = seq[::-1]
        t2 = rev[r:] + rev[:r]
        if t2 < best: best = t2
    return best

def main():
    rows = pickle.load(open(PKL, "rb"))
    r_rows = [r for r in rows if r[0] == "R"]
    s_rows = [r for r in rows if r[0] == "S"]
    c_rows = [r for r in rows if r[0] == "C"]

    # 1. Check mirror symmetry of world_567_7_std.pkl:
    # Since world_567_7_std.pkl is dihedral-canonicalized, each row (w, s) represents
    # both itself and its mirror image. In any mirror-closed world, if a chiral rule D
    # achieves t, then (D + mirror(D))/2 is mirror-closed and achieves <= t.
    # Let's verify how many of the 110,087 R7 rows are chiral (not self-mirror).
    chiral_r = 0
    for _, d, w, s in r_rows:
        # mirror of (w, s): w_rev[i] = w[-i % d], s_rev[i] = s[(-i-1) % d]
        w_rev = tuple(w[(-i) % 7] for i in range(7))
        s_rev = tuple(s[(-i - 1) % 7] for i in range(7))
        is_self_mirror = any(
            (w[k:] + w[:k], s[k:] + s[:k]) == (w_rev, s_rev)
            for k in range(7)
        )
        if not is_self_mirror:
            chiral_r += 1
    print(f"R7 rows: {len(r_rows)} total, {chiral_r} chiral ({100*chiral_r/len(r_rows):.1f}%), "
          f"{len(r_rows)-chiral_r} self-mirror")

    # 2. Check the 6 rrz core receivers and 8 senders from w16/REPORT.md:
    # Receivers:
    #   5556667/7576677, 5556677/7576757, 5557557/5777777,
    #   5757577/5577567, 5757677/5556657, 5757677/5577657
    rrz_recs = [
        ((5,5,5,6,6,6,7), (7,5,7,6,6,7,7)),
        ((5,5,5,6,6,7,7), (7,5,7,6,7,5,7)),
        ((5,5,5,7,5,5,7), (5,7,7,7,7,7,7)),
        ((5,7,5,7,5,7,7), (5,5,7,7,5,6,7)),
        ((5,7,5,7,6,7,7), (5,5,5,6,6,5,7)),
        ((5,7,5,7,6,7,7), (5,5,7,7,6,5,7)),
    ]
    # Check their 5-neighbor kites!
    for w, s in rrz_recs:
        k5 = []
        for i in range(7):
            if w[i] == 5:
                # 5's link from (w, s) at slot i: (7, w[i-1], s[i-1], s[i], w[i+1])
                w5 = canon_dihedral((7, w[(i-1)%7], s[(i-1)%7], s[i], w[(i+1)%7]))
                k5.append((i, w5))
        print(f"  rrz rec {''.join(map(str,w))}/{''.join(map(str,s))}: n7={w.count(7)}, 5-nbr links={[x[1] for x in k5]}")

if __name__ == "__main__":
    main()
