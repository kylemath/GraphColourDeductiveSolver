#!/usr/bin/env python3
"""
Renders a standalone 3D perspective animated GIF (`k3_genesis_1_to_586.gif`) showing the
exact `K3Program` Genesis Pyramid growing from `1` single top triangle `SEED_K3` through:
  `1 Seed K_3 -> 9 Wheel Cores -> 25 Closed Skeletons -> 91 Prime Atoms -> 586 Configurations`!
"""

import json
import math
import os
from PIL import Image, ImageDraw, ImageFont

TANGLES_JS = "/Users/fulkanjou/GraphColour/docs/navigator/tangles_data.js"
GEN_JSON = "/Users/fulkanjou/GCOct26/metaproof_experiments/k3_genesis_verification.json"
ART_DIR = "/Users/fulkanjou/.gemini/antigravity/brain/653356df-c116-4013-8595-a53e43376c46"
FIG_DIR = "/Users/fulkanjou/GCOct26/figures"
os.makedirs(FIG_DIR, exist_ok=True)


def project_3d(x, y, z, rot_y, W=960, H=680):
    cy, sy = math.cos(rot_y), math.sin(rot_y)
    rx = x * cy + z * sy
    rz = -x * sy + z * cy
    # Tilt slightly downward (pitch = 0.24 rad)
    cp, sp = math.cos(0.24), math.sin(0.24)
    ry = y * cp - rz * sp
    rz2 = y * sp + rz * cp
    cam_dist = 82.0
    scale = 760.0 / max(10.0, cam_dist - rz2)
    sx = W * 0.5 + rx * scale
    sy_px = H * 0.49 - ry * scale
    return sx, sy_px, scale, rz2


def main():
    raw_js = open(TANGLES_JS).read()
    prefix = "window.TANGLES_DATA = "
    tdata = json.loads(raw_js[raw_js.index(prefix) + len(prefix) :].rstrip(";\n"))
    gen = json.load(open(GEN_JSON))

    cores = tdata["cores"]
    skels = tdata["skeletons"]
    atoms = tdata["atoms"]
    cfgs = tdata["configs"]

    core_pos = {}
    for idx, cr in enumerate(cores):
        if cr["core_id"] == "C_01":
            core_pos[cr["core_id"]] = (0.0, 22.5, 0.0)
        else:
            ang = ((idx - 1) / max(1, len(cores) - 1)) * 2.0 * math.pi
            rad = 7.8 if cr["n_buried_hubs"] == 1 else 13.0
            ylvl = 15.0 if cr["n_buried_hubs"] == 1 else 9.8
            core_pos[cr["core_id"]] = (rad * math.cos(ang), ylvl, rad * math.sin(ang))

    skel_pos = {}
    for idx, sk in enumerate(skels):
        ang = (idx / len(skels)) * 2.0 * math.pi
        skel_pos[sk["skel_id"]] = (17.5 * math.cos(ang), 1.8, 17.5 * math.sin(ang))

    atom_pos = {}
    for idx, a in enumerate(atoms):
        ang = (idx / len(atoms)) * 2.0 * math.pi
        atom_pos[a["atom_id"]] = (25.0 * math.cos(ang), -7.5, 25.0 * math.sin(ang))

    cfg_pos = {}
    for idx, c in enumerate(cfgs):
        band = idx % 3
        bidx = idx // 3
        btot = (len(cfgs) + 2) // 3
        ang = (bidx / btot) * 2.0 * math.pi + band * 0.04
        rad = 32.5 + band * 4.0
        ylvl = -17.0 - band * 3.6
        cfg_pos[c["pool_id"]] = (rad * math.cos(ang), ylvl, rad * math.sin(ang))

    # Build edge beam list `(p1, p2, rgb, width, t_start, t_end)`
    beams = []
    for cr in cores:
        if cr["parent_core"]:
            tb = gen["core_birth"][cr["core_id"]]
            beams.append((core_pos[cr["parent_core"]], core_pos[cr["core_id"]], (255, 155, 20), 3, max(0.04, tb - 0.05), tb))

    for sk in skels:
        tb = gen["skel_birth"][sk["skel_id"]]
        beams.append((core_pos[sk["core_id"]], skel_pos[sk["skel_id"]], (0, 227, 150), 2, tb - 0.045, tb))

    cat_rgb = {
        "L": (0, 210, 255),
        "M": (0, 227, 150),
        "R": (181, 124, 255),
        "P_bowtie": (255, 184, 0),
        "P_wheel": (255, 107, 107),
    }
    for a in atoms:
        tb = gen["atom_birth"][a["atom_id"]]
        beams.append((skel_pos[a["skel_id"]], atom_pos[a["atom_id"]], cat_rgb[a["category"]], 1, tb - 0.04, tb))

    for c in cfgs:
        tb = gen["cfg_birth"][str(c["pool_id"])]
        w = c["ast_word"]
        aids = [w[0][1]] if len(w) == 1 else [w[0][1], w[len(w) // 2][1]]
        col = (0, 175, 220) if c["kind"] == "D" else ((155, 100, 220) if c["kind"] == "C_merge" else (0, 185, 125))
        for aid in aids:
            if aid in atom_pos:
                beams.append((atom_pos[aid], cfg_pos[c["pool_id"]], col, 1, tb - 0.035, tb))

    try:
        font_hdr = ImageFont.truetype("/System/Library/Fonts/Supplemental/Arial Bold.ttf", 19)
        font_sub = ImageFont.truetype("/System/Library/Fonts/Supplemental/Arial.ttf", 14)
    except Exception:
        font_hdr = ImageFont.load_default()
        font_sub = ImageFont.load_default()

    W, H = 960, 680
    n_frames = 76
    frames = []

    for fi in range(n_frames):
        # Hold final completed pyramid for the last 14 frames!
        t = min(1.0, fi / float(n_frames - 15))
        rot_y = fi * 0.042

        img = Image.new("RGB", (W, H), (8, 12, 22))
        drw = ImageDraw.Draw(img)

        # Draw beams active at time `t`
        for p1, p2, col, lw, ts, te in beams:
            if t <= ts:
                continue
            prog = min(1.0, (t - ts) / max(0.005, te - ts))
            px = p1[0] + (p2[0] - p1[0]) * prog
            py = p1[1] + (p2[1] - p1[1]) * prog
            pz = p1[2] + (p2[2] - p1[2]) * prog
            x1, y1, _, _ = project_3d(*p1, rot_y, W, H)
            x2, y2, _, _ = project_3d(px, py, pz, rot_y, W, H)
            # Dim distant configuration filaments slightly so structure stays razor-sharp
            c_draw = col if lw >= 2 else (int(col[0] * 0.58), int(col[1] * 0.58), int(col[2] * 0.58))
            drw.line([(x1, y1), (x2, y2)], fill=c_draw, width=lw)

        n_seed = 0
        n_core = 0
        n_skel = 0
        n_atom = 0
        n_cfg = 0

        # Draw 586 outer configuration crystals
        for c in cfgs:
            tb = gen["cfg_birth"][str(c["pool_id"])]
            if t < tb:
                continue
            n_cfg += 1
            sx, sy, sc, _ = project_3d(*cfg_pos[c["pool_id"]], rot_y, W, H)
            r = 4.5 if c["pool_id"] == 3 else 2.4
            col = (255, 230, 0) if c["pool_id"] == 3 else ((0, 210, 255) if c["kind"] == "D" else ((181, 124, 255) if c["kind"] == "C_merge" else (0, 227, 150)))
            drw.ellipse([sx - r, sy - r, sx + r, sy + r], fill=col)

        # Draw 91 Prime Atoms
        for a in atoms:
            tb = gen["atom_birth"][a["atom_id"]]
            if t < tb:
                continue
            n_atom += 1
            sx, sy, sc, _ = project_3d(*atom_pos[a["atom_id"]], rot_y, W, H)
            col = cat_rgb[a["category"]]
            r = 4.2
            drw.ellipse([sx - r, sy - r, sx + r, sy + r], outline=col, fill=(20, 30, 52), width=2)

        # Draw 25 Closed Skeletons
        for sk in skels:
            tb = gen["skel_birth"][sk["skel_id"]]
            if t < tb:
                continue
            n_skel += 1
            sx, sy, sc, _ = project_3d(*skel_pos[sk["skel_id"]], rot_y, W, H)
            r = 6.2
            drw.ellipse([sx - r, sy - r, sx + r, sy + r], outline=(0, 210, 255), fill=(15, 38, 60), width=2)
            # Mini gold triangle inside skeleton
            drw.polygon([(sx, sy - 3.5), (sx - 3.2, sy + 2.5), (sx + 3.2, sy + 2.5)], outline=(255, 220, 40))

        # Draw 9 Wheel Cores + Apex Seed K_3!
        for cr in cores:
            tb = gen["core_birth"][cr["core_id"]]
            if t < tb:
                continue
            n_core += 1
            sx, sy, sc, _ = project_3d(*core_pos[cr["core_id"]], rot_y, W, H)
            if cr["core_id"] == "C_01":
                n_seed = 1
                r = 16.0
                drw.ellipse([sx - r - 3, sy - r - 3, sx + r + 3, sy + r + 3], outline=(255, 255, 255), width=2)
                drw.polygon([(sx, sy - 12), (sx - 11, sy + 8), (sx + 11, sy + 8)], outline=(255, 230, 0), fill=(60, 50, 10))
                for vx, vy in [(sx, sy - 12), (sx - 11, sy + 8), (sx + 11, sy + 8)]:
                    drw.ellipse([vx - 3.5, vy - 3.5, vx + 3.5, vy + 3.5], fill=(255, 215, 0))
            else:
                r = 9.5
                col = (255, 82, 82) if cr["n_buried_hubs"] == 1 else (255, 0, 170)
                drw.ellipse([sx - r, sy - r, sx + r, sy + r], outline=col, fill=(38, 14, 28), width=2)
                drw.ellipse([sx - 3, sy - 3, sx + 3, sy + 3], fill=col)

        # Clean top header banner
        if t < 0.10:
            title = "ACT I: Single Top Seed Triangle K3 (1 Axiom, 0 Lookup Tables)"
        elif t < 0.29:
            title = "ACT II: Spoke & Hub Zipping (GLUE K3) -> 9 Irreducible Wheel Cores"
        elif t < 0.49:
            title = "ACT III: Boundary Ear Snip-Ins (GLUE K3) -> 25 Closed Skeletons"
        elif t < 0.69:
            title = "ACT IV: Ring-Fan 1-Swaps & Cut Portals -> 91 Prime Tangle Atoms"
        elif t < 0.99:
            title = "ACT V: 4-Strand Tangle Assembly -> All 586 Unavoidable Configurations"
        else:
            title = "COMPLETE: 1 Seed K3 -> 9 Cores -> 25 Skeletons -> 91 Atoms -> 586 / 586 Verified!"

        drw.text((24, 18), title, fill=(255, 235, 130) if t >= 0.99 else (235, 242, 255), font=font_hdr)
        stats = (
            f"Seed K3: {n_seed}/1   |   Wheel Cores: {n_core}/9   |   Skeletons: {n_skel}/25   |   "
            f"Prime Atoms: {n_atom}/91   |   Configs: {n_cfg}/586   ({int(round(t * 15857)):,}/15,857 GLUE_K3 steps)"
        )
        drw.text((24, 46), stats, fill=(145, 178, 220), font=font_sub)

        # Progress bar at bottom
        drw.rectangle([24, H - 22, W - 24, H - 14], fill=(22, 32, 54))
        drw.rectangle([24, H - 22, 24 + int((W - 48) * t), H - 14], fill=(255, 195, 0) if t >= 0.99 else (0, 210, 255))

        frames.append(img)

    for out_dir in (FIG_DIR, ART_DIR):
        gif_path = f"{out_dir}/k3_genesis_1_to_586.gif"
        frames[0].save(
            gif_path,
            save_all=True,
            append_images=frames[1:],
            duration=75,
            loop=0,
            optimize=True,
        )
    print(f"[DONE] Rendered {len(frames)}-frame 3D Genesis Animation GIF to {ART_DIR}/k3_genesis_1_to_586.gif!")


if __name__ == "__main__":
    main()
