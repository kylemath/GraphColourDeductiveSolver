#!/usr/bin/env python3
"""
Renders a standalone 3D perspective animation (`origami_k3_hinge_fold.gif`) of the
Single-Rule K_3 Origami Duplication & 180-Degree Hinge-Fold Construction:
- Left panel: "IN TURN (1-by-1 Sequential Steps)" — Watch each triangle duplicate in place
  on top of its parent triangle, rotate 180 degrees in 3D space (+z) around the shared
  hinge edge (A, B) with a glowing cyan semicircular trajectory arc, and snap flat.
- Right panel: "IN PARALLEL (Simultaneous Frontier Waves)" — Watch all frontier triangles
  that share the same parallel wave step fold simultaneously across multiple crystals!
"""
import json
import math
import os
from PIL import Image, ImageDraw, ImageFont

ORIGAMI_JS = "/Users/fulkanjou/GraphColour/docs/navigator/origami_data.js"
OUT_ARTIFACT = "/Users/fulkanjou/.gemini/antigravity/brain/653356df-c116-4013-8595-a53e43376c46/origami_k3_hinge_fold.gif"
OUT_NAV = "/Users/fulkanjou/GraphColour/docs/navigator/origami_k3_hinge_fold.gif"


def load_origami():
    with open(ORIGAMI_JS, "r", encoding="utf-8") as f:
        txt = f.read()
    idx = txt.find("{")
    ridx = txt.rfind("}")
    return json.loads(txt[idx : ridx + 1])


def project_3d(x, y, z, cx_scr, cy_scr, scale, tilt_deg=52.0, azim_deg=-18.0):
    """3D perspective projection with camera tilt so +z folding arcs rise prominently."""
    az = math.radians(azim_deg)
    el = math.radians(tilt_deg)
    # Rotate in xy plane by az
    xr = x * math.cos(az) - y * math.sin(az)
    yr = x * math.sin(az) + y * math.cos(az)
    # Tilt y/z by elevation el
    yp = yr * math.cos(el) - z * math.sin(el)
    zp = yr * math.sin(el) + z * math.cos(el)
    persp = 1.0 / max(0.45, 1.0 + 0.08 * yr)
    sx = cx_scr + xr * scale * persp
    sy = cy_scr - yp * scale * persp
    return sx, sy, zp


def precompute_tris(raw_tris):
    items = []
    max_w = max((t[8] for t in raw_tris), default=1)
    n_tris = len(raw_tris)
    for tr in raw_tris:
        ax, ay, bx, by, px, py, wx, wy, wave, seq, op, w_deg = tr
        dx, dy = bx - ax, by - ay
        ln = max(1e-5, math.hypot(dx, dy))
        tx, ty = dx / ln, dy / ln
        nx, ny = -ty, tx
        hW = (wx - ax) * nx + (wy - ay) * ny
        if hW < 0:
            nx, ny, hW = -nx, -ny, -hW
        nP = (px - ax) * nx + (py - ay) * ny
        rP = -nP if nP < -1e-4 else hW
        sP = (px - ax) * tx + (py - ay) * ty
        sW = (wx - ax) * tx + (wy - ay) * ty
        items.append({
            "ax": ax, "ay": ay, "bx": bx, "by": by,
            "px": px, "py": py, "wx": wx, "wy": wy,
            "tx": tx, "ty": ty, "nx": nx, "ny": ny,
            "sP": sP, "rP": rP, "sW": sW, "rW": hW,
            "wave": wave, "seq": seq, "op": op, "w_deg": w_deg,
            "max_w": max_w, "n_tris": n_tris,
        })
    return items


def draw_origami_patch(draw, items, t_norm, mode, cx_scr, cy_scr, scale, show_arcs=True):
    """
    mode = 'seq' (1-by-1 in turn) or 'wave' (parallel frontier waves)
    """
    if not items:
        return 0, 0, 0
    n_tris = items[0]["n_tris"]
    max_w = max(1, items[0]["max_w"])

    # Blueprint ghost edges at z = 0
    for it in items:
        pA = project_3d(it["ax"], it["ay"], 0.0, cx_scr, cy_scr, scale)
        pB = project_3d(it["bx"], it["by"], 0.0, cx_scr, cy_scr, scale)
        pW = project_3d(it["wx"], it["wy"], 0.0, cx_scr, cy_scr, scale)
        draw.line([(pA[0], pA[1]), (pB[0], pB[1])], fill=(38, 56, 84), width=1)
        draw.line([(pB[0], pB[1]), (pW[0], pW[1])], fill=(38, 56, 84), width=1)
        draw.line([(pW[0], pW[1]), (pA[0], pA[1])], fill=(38, 56, 84), width=1)

    draw_list = []
    active_arcs = []
    n_landed = 0
    n_folding = 0
    cur_wave = 0

    for it in items:
        w = it["wave"]
        s = it["seq"]
        if w == 0:
            t0, t1 = 0.0, 0.03
        elif mode == "seq":
            span = 0.90 / max(1, n_tris - 1)
            t0 = 0.04 + (s - 1) * span
            t1 = t0 + span * 0.96
        else:
            span = 0.88 / max(1, max_w)
            t0 = 0.05 + (w - 1) * span
            t1 = t0 + span * 0.90

        if t_norm < t0:
            continue

        is_folding = False
        if w == 0 or t_norm >= t1:
            vx, vy, vz = it["wx"], it["wy"], 0.0
            n_landed += 1
            if w > cur_wave:
                cur_wave = w
        else:
            is_folding = True
            n_folding += 1
            if w > cur_wave:
                cur_wave = w
            u = (t_norm - t0) / max(1e-4, t1 - t0)
            ss = u * u * (3.0 - 2.0 * u)
            theta = math.pi * ss
            s_cur = (1.0 - ss) * it["sP"] + ss * it["sW"]
            r_cur = (1.0 - ss) * it["rP"] + ss * it["rW"]
            n_proj = -r_cur * math.cos(theta)
            vx = it["ax"] + s_cur * it["tx"] + n_proj * it["nx"]
            vy = it["ay"] + s_cur * it["ty"] + n_proj * it["ny"]
            vz = 0.04 + r_cur * math.sin(theta)
            if show_arcs:
                active_arcs.append((it, vx, vy, vz))

        z_hinge = 0.03 if is_folding else 0.0
        pA = project_3d(it["ax"], it["ay"], z_hinge, cx_scr, cy_scr, scale)
        pB = project_3d(it["bx"], it["by"], z_hinge, cx_scr, cy_scr, scale)
        pV = project_3d(vx, vy, vz, cx_scr, cy_scr, scale)
        z_sort = (pA[2] + pB[2] + pV[2]) / 3.0 + (2.0 if is_folding else 0.0)
        draw_list.append((z_sort, is_folding, it, pA, pB, pV))

    # Sort back-to-front so folding triangles in +z render cleanly on top of landed triangles
    draw_list.sort(key=lambda x: x[0])

    for _, is_folding, it, pA, pB, pV in draw_list:
        op = it["op"]
        if is_folding:
            fcol = (255, 214, 46)
            ecol = (255, 250, 175)
        elif op == 0:
            fcol = (180, 134, 18)
            ecol = (255, 215, 64)
        elif op == 2:
            fcol = (14, 118, 82)
            ecol = (24, 224, 150)
        elif op == 1:
            fcol = (112, 48, 148)
            ecol = (196, 118, 255)
        else:
            fcol = (18, 86, 138)
            ecol = (64, 196, 255)

        pts = [(pA[0], pA[1]), (pB[0], pB[1]), (pV[0], pV[1])]
        draw.polygon(pts, fill=fcol)
        w_line = 2 if is_folding else 1
        draw.line([pts[0], pts[1]], fill=ecol, width=w_line)
        draw.line([pts[1], pts[2]], fill=ecol, width=w_line)
        draw.line([pts[2], pts[0]], fill=ecol, width=w_line)

        if is_folding:
            # Bright white-gold hinge axle (A, B)
            draw.line([pts[0], pts[1]], fill=(255, 255, 255), width=3)

    # Draw 3D semicircular trajectory arcs and glowing tip spheres on top
    for it, vx, vy, vz in active_arcs:
        arc_pts = []
        for s in range(19):
            u0 = s / 18.0
            th0 = math.pi * u0
            s0 = (1.0 - u0) * it["sP"] + u0 * it["sW"]
            r0 = (1.0 - u0) * it["rP"] + u0 * it["rW"]
            ax0 = it["ax"] + s0 * it["tx"] - r0 * math.cos(th0) * it["nx"]
            ay0 = it["ay"] + s0 * it["ty"] - r0 * math.cos(th0) * it["ny"]
            az0 = 0.04 + r0 * math.sin(th0)
            pa = project_3d(ax0, ay0, az0, cx_scr, cy_scr, scale)
            arc_pts.append((pa[0], pa[1]))
        draw.line(arc_pts, fill=(0, 240, 255), width=2)
        pTip = project_3d(vx, vy, vz, cx_scr, cy_scr, scale)
        r_dot = max(3, int(scale * 0.042))
        draw.ellipse(
            [pTip[0] - r_dot, pTip[1] - r_dot, pTip[0] + r_dot, pTip[1] + r_dot],
            fill=(255, 248, 160),
            outline=(255, 184, 0),
        )

    return n_landed, n_folding, cur_wave


def main():
    ori = load_origami()
    # Hero config #13 (`7322` or first rich config)
    hero_rec = ori["configs"].get("13") or next(iter(ori["configs"].values()))
    hero_items = precompute_tris(hero_rec["tris"])

    # Pick 9 diverse atoms representing the 9 Wheel Cores for the right-side parallel grid
    rep_atom_ids = ["L_00", "M_00", "M_03", "M_08", "R_00", "R_04", "P_00", "P_10", "P_14"]
    grid_patches = []
    for aid in rep_atom_ids:
        if aid in ori["atoms"]:
            grid_patches.append((aid, precompute_tris(ori["atoms"][aid]["tris"])))

    W, H = 960, 520
    n_frames = 54
    frames = []

    for fi in range(n_frames):
        t_norm = min(1.0, fi / float(n_frames - 6))
        img = Image.new("RGB", (W, H), (8, 12, 22))
        draw = ImageDraw.Draw(img)

        # Header banner
        draw.rectangle([0, 0, W, 46], fill=(13, 20, 36))
        draw.line([(0, 46), (W, 46)], fill=(34, 52, 84), width=1)
        draw.text(
            (18, 9),
            "SINGLE-RULE K3 ORIGAMI: 180-DEGREE TRIANGLE DUPLICATION & HINGE-FOLD",
            fill=(255, 212, 77),
        )
        draw.text(
            (18, 26),
            "Every triangle duplicates on top of its parent, hinges 180 deg around shared edge (A,B) in 3D (+z), and snaps flat!",
            fill=(160, 185, 220),
        )

        # Divider between Left ("In Turn" 1-by-1) and Right ("In Parallel" Frontier Waves)
        draw.line([(475, 47), (475, H - 36)], fill=(34, 52, 84), width=1)

        # Left Panel: IN TURN (1-by-1 Sequential Hinge Folds)
        n_l, n_f, w_l = draw_origami_patch(
            draw, hero_items, t_norm, mode="seq", cx_scr=235, cy_scr=275, scale=155.0, show_arcs=True
        )
        draw.text(
            (22, 56),
            f"A. IN TURN (1-by-1 Sequential Hinge-Folds)  |  Locked: {n_l}/{len(hero_items)}",
            fill=(0, 227, 150),
        )
        draw.text(
            (22, 74),
            "Cyan arc = 180 deg 3D path of duplicated triangle over white hinge edge",
            fill=(130, 165, 205),
        )

        # Right Panel: IN PARALLEL (Simultaneous Frontier Waves across 9 Atoms + Hero Wave)
        draw.text(
            (492, 56),
            "B. IN PARALLEL (Simultaneous Frontier Waves Across Crystals)",
            fill=(0, 210, 255),
        )
        draw.text(
            (492, 74),
            "All frontier triangles at the same wave depth fold simultaneously!",
            fill=(130, 165, 205),
        )
        for idx, (aid, p_items) in enumerate(grid_patches):
            r = idx // 3
            c = idx % 3
            gx = 565 + c * 145
            gy = 152 + r * 116
            draw_origami_patch(
                draw, p_items, t_norm, mode="wave", cx_scr=gx, cy_scr=gy, scale=46.0, show_arcs=True
            )
            draw.text((gx - 18, gy + 44), aid, fill=(200, 220, 245))

        # Bottom progress bar
        draw.rectangle([0, H - 34, W, H], fill=(13, 20, 36))
        bar_w = int((W - 40) * t_norm)
        draw.rectangle([20, H - 20, W - 20, H - 10], fill=(25, 38, 62))
        if bar_w > 0:
            draw.rectangle([20, H - 20, 20 + bar_w, H - 10], fill=(255, 184, 0))

        frames.append(img)

    frames[0].save(
        OUT_ARTIFACT,
        save_all=True,
        append_images=frames[1:],
        duration=85,
        loop=0,
    )
    frames[0].save(
        OUT_NAV,
        save_all=True,
        append_images=frames[1:],
        duration=85,
        loop=0,
    )
    print(f"Saved {OUT_ARTIFACT} ({os.path.getsize(OUT_ARTIFACT):,} bytes)")


if __name__ == "__main__":
    main()
