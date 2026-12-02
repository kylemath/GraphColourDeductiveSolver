#!/usr/bin/env python3
"""
Programmatic SVG Generator & Geometry Validator for Track 2 Unified Proof Spine.

Generates two publication-grade vector diagrams inside `NewIdeas/track2_unified_spine/`
matching the palette, card shadows, typography, and `width="860"` viewport conventions of
`docs/navigator/proof_slide*.svg`:
  1. `single_jordan_disk_switch.svg` — 4-panel unification of `RingJordan` / `Land-Water`,
     Slide 3 `deg = 4` swap, `Lemma B.1` (`ε ≡ 0`), and `Theorem 35M` (`|S_b| = 7` on `seq_d = 3`
     & `100%` Tait-polytope unlocking vs `Barrier 3B-B2`) as ONE `0/1` Jordan-disk switch `t* = t ⊕ 1_S`.
  2. `five_part_sharpness_pentagon.svg` — Radial 5-wall architecture around optimal
     `TwoConeFarkas (w₁ + w₂ = -1, w₃ ≡ 0)` + `1 Jordan-Disk Switch`.

Validates well-formed XML, viewport containment, and ZERO overlapping `<text>` bounding boxes.
"""
from __future__ import annotations

import math
from pathlib import Path
import xml.etree.ElementTree as ET

OUT_DIR = Path(__file__).resolve().parent

FONT_STACK = "system-ui, -apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif"

COMMON_DEFS = """  <defs>
    <filter id="cardShadow" x="-5%" y="-5%" width="110%" height="110%">
      <feDropShadow dx="0" dy="3" stdDeviation="5" flood-color="#0f172a" flood-opacity="0.07"/>
    </filter>
    <marker id="arrowBlue" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#2563eb"/>
    </marker>
    <marker id="arrowRed" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#dc2626"/>
    </marker>
    <marker id="arrowAmber" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#d97706"/>
    </marker>
    <marker id="arrowGreen" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#059669"/>
    </marker>
    <marker id="arrowPurple" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#7c3aed"/>
    </marker>
  </defs>"""


def esc(s: str) -> str:
    return (
        s.replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace('"', "&quot;")
    )


def node_circle(cx: float, cy: float, r: float, fill: str, label: str, font_size: float = 11.5) -> str:
    return (
        f'  <circle cx="{cx:.1f}" cy="{cy:.1f}" r="{r:.1f}" fill="{fill}" '
        f'stroke="#ffffff" stroke-width="2.5" filter="url(#cardShadow)"/>\n'
        f'  <text x="{cx:.1f}" y="{cy + font_size * 0.36:.1f}" text-anchor="middle" '
        f'fill="#ffffff" font-size="{font_size}" font-weight="800">{esc(label)}</text>'
    )


def build_single_jordan_disk_switch_svg() -> str:
    L: list[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 860 860" width="860" height="860" font-family="{FONT_STACK}">',
        COMMON_DEFS,
        '  <rect width="860" height="860" fill="#f8fafc"/>',
        "  <!-- HEADER & LEGEND -->",
        '  <text x="430" y="31" text-anchor="middle" fill="#0f172a" font-size="19.5" font-weight="800">The Unified Single 𝔽₂ Jordan-Disk Switch:  t* = t ⊕ 1_S</text>',
        '  <text x="430" y="51" text-anchor="middle" fill="#475569" font-size="11.8">One primal 0/1 disk toggle unifies RingJordan, Slide 3 deg=4, Lemma B.1, and I6C seq_d=3 / Tait-Polytope tangles</text>',
        '  <rect x="24" y="64" width="812" height="38" rx="10" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.5" filter="url(#cardShadow)"/>',
        '  <rect x="38" y="72" width="76" height="22" rx="6" fill="#dbeafe" stroke="#2563eb" stroke-width="1.5"/>',
        '  <text x="76" y="87" text-anchor="middle" fill="#1e40af" font-size="11" font-weight="800">S = 1 Disk</text>',
        '  <text x="122" y="87" fill="#0f172a" font-size="11" font-weight="700">Toggle t* = t ⊕ 1</text>',
        '  <rect x="236" y="72" width="78" height="22" rx="6" fill="#fef3c7" stroke="#d97706" stroke-width="1.5"/>',
        '  <text x="275" y="87" text-anchor="middle" fill="#92400e" font-size="11" font-weight="800">S = 0 Ext.</text>',
        '  <text x="322" y="87" fill="#0f172a" font-size="11" font-weight="700">Keep t* = t</text>',
        '  <line x1="406" y1="83" x2="444" y2="83" stroke="#dc2626" stroke-width="3.5" stroke-dasharray="6,4"/>',
        '  <text x="452" y="87" fill="#991b1b" font-size="11" font-weight="700">∂S Jordan Cut</text>',
        '  <rect x="558" y="72" width="264" height="22" rx="6" fill="#f3e8ff" stroke="#7c3aed" stroke-width="1.5"/>',
        '  <text x="690" y="87" text-anchor="middle" fill="#5b21b6" font-size="11" font-weight="800">Repaired 4-Coloring: φ* = (t ⊕ 1_S, q ⊕ ε)</text>',
    ]

    # ---------------- PANEL 1: RingJordan & Land/Water ----------------
    L += [
        "  <!-- PANEL 1: RingJordan & Land/Water -->",
        '  <rect x="24" y="116" width="398" height="354" rx="14" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.6" filter="url(#cardShadow)"/>',
        '  <text x="42" y="143" fill="#0f172a" font-size="14" font-weight="800">1. RingJordan &amp; Land/Water</text>',
        '  <rect x="272" y="126" width="134" height="24" rx="7" fill="#dbeafe" stroke="#2563eb" stroke-width="1.4"/>',
        '  <text x="339" y="142" text-anchor="middle" fill="#1e40af" font-size="10.3" font-weight="800">SimpleEquivalences</text>',
        '  <text x="42" y="163" fill="#475569" font-size="10.8">Loop C = ∂₂S splits S² into S = 0 (Land) vs S = 1 (Water).</text>',
        # Two half-zones inside panel 1
        '  <rect x="46" y="178" width="174" height="218" rx="12" fill="#fef3c7" fill-opacity="0.55" stroke="#d97706" stroke-width="1.5" stroke-dasharray="5,4"/>',
        '  <rect x="220" y="178" width="180" height="218" rx="12" fill="#dbeafe" fill-opacity="0.55" stroke="#2563eb" stroke-width="1.5" stroke-dasharray="5,4"/>',
        '  <text x="122" y="198" text-anchor="middle" fill="#92400e" font-size="11.5" font-weight="800">OUTSIDE (S = 0)</text>',
        '  <text x="318" y="198" text-anchor="middle" fill="#1e40af" font-size="11.5" font-weight="800">JORDAN DISK (S = 1)</text>',
        # Vertical (0,1) barrier wall at x = 220
        '  <line x1="220" y1="216" x2="220" y2="366" stroke="#1d4ed8" stroke-width="6" stroke-linecap="round"/>',
        '  <line x1="220" y1="216" x2="220" y2="366" stroke="#dc2626" stroke-width="6" stroke-dasharray="8,8" stroke-linecap="round"/>',
        # Blocked horizontal (2,3) attempt
        '  <line x1="94" y1="291" x2="202" y2="291" stroke="#d97706" stroke-width="5" stroke-linecap="round"/>',
        '  <line x1="94" y1="291" x2="202" y2="291" stroke="#059669" stroke-width="5" stroke-dasharray="7,7" stroke-linecap="round"/>',
        '  <line x1="238" y1="291" x2="346" y2="291" stroke="#dc2626" stroke-width="3" stroke-dasharray="5,4"/>',
        node_circle(220, 224, 13, "#1d4ed8", "0"),
        node_circle(220, 291, 14, "#dc2626", "1"),
        node_circle(220, 358, 13, "#1d4ed8", "0"),
        node_circle(94, 291, 13, "#d97706", "2"),
        node_circle(154, 291, 13, "#059669", "3"),
        node_circle(346, 291, 13, "#d97706", "2"),
        '  <text x="124" y="325" text-anchor="middle" fill="#92400e" font-size="10.8" font-weight="700">Team {2,3} walk</text>',
        '  <text x="316" y="325" text-anchor="middle" fill="#991b1b" font-size="10.8" font-weight="800">Blocked by {0,1}!</text>',
        '  <text x="220" y="387" text-anchor="middle" fill="#1e40af" font-size="10.8" font-weight="800">{0,1} Wall  ∩  {2,3} Walk  =  ∅</text>',
        '  <rect x="40" y="414" width="366" height="40" rx="9" fill="#dbeafe" stroke="#2563eb" stroke-width="1.4"/>',
        '  <text x="223" y="438" text-anchor="middle" fill="#1e40af" font-size="11.5" font-weight="800">H₁(S²; 𝔽₂) = 0  ⇒  2-Team Split (Land {0,1} | Water {2,3})</text>',
    ]

    # ---------------- PANEL 2: Slide 3 deg = 4 Swap ----------------
    L += [
        "  <!-- PANEL 2: Slide 3 deg=4 Swap -->",
        '  <rect x="438" y="116" width="398" height="354" rx="14" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.6" filter="url(#cardShadow)"/>',
        '  <text x="456" y="143" fill="#0f172a" font-size="14.5" font-weight="800">2. Slide 3: Degree-4 Lift</text>',
        '  <rect x="678" y="126" width="142" height="24" rx="7" fill="#dcfce7" stroke="#059669" stroke-width="1.4"/>',
        '  <text x="749" y="142" text-anchor="middle" fill="#065f46" font-size="10.5" font-weight="800">ε ≡ 0  (Classical)</text>',
        '  <text x="456" y="163" fill="#475569" font-size="10.8">Toggle S = K₀₂(u₀) while the (1,3)-wall isolates u₂.</text>',
        # Jordan pocket around u0 on the left
        '  <ellipse cx="536" cy="292" rx="68" ry="86" fill="#dbeafe" fill-opacity="0.65" stroke="#dc2626" stroke-width="2.5" stroke-dasharray="6,4"/>',
        '  <text x="536" y="224" text-anchor="middle" fill="#1e40af" font-size="10.8" font-weight="800">S = K₀₂(u₀)</text>',
        # Outer (1,3) arch on right from u1(637,212) via w(758,292) to u3(637,372)
        '  <path d="M 637 212 Q 764 226 764 292 Q 764 358 637 372" fill="none" stroke="#dc2626" stroke-width="4.5"/>',
        '  <path d="M 637 212 Q 764 226 764 292 Q 764 358 637 372" fill="none" stroke="#059669" stroke-width="4.5" stroke-dasharray="7,7"/>',
        # Spokes from center x(637, 292)
        '  <line x1="548" y1="292" x2="637" y2="292" stroke="#64748b" stroke-width="2.5"/>',
        '  <line x1="637" y1="212" x2="637" y2="292" stroke="#64748b" stroke-width="2.5"/>',
        '  <line x1="712" y1="292" x2="637" y2="292" stroke="#64748b" stroke-width="2.5"/>',
        '  <line x1="637" y1="372" x2="637" y2="292" stroke="#64748b" stroke-width="2.5"/>',
        '  <line x1="504" y1="334" x2="548" y2="292" stroke="#1d4ed8" stroke-width="3.5"/>',
        node_circle(504, 334, 11.5, "#1d4ed8", "0", 10.5),
        node_circle(548, 292, 14, "#d97706", "0→2", 9.5),
        node_circle(637, 212, 13.5, "#dc2626", "1"),
        node_circle(712, 292, 13.5, "#d97706", "2"),
        node_circle(637, 372, 13.5, "#059669", "3"),
        node_circle(764, 292, 11.5, "#059669", "3", 10.5),
        node_circle(637, 292, 15.5, "#1d4ed8", "x:0", 10.5),
        '  <text x="536" y="364" text-anchor="middle" fill="#1e40af" font-size="10.5" font-weight="800">t* = t ⊕ 1  (q* = q)</text>',
        '  <text x="794" y="262" text-anchor="middle" fill="#991b1b" font-size="10.2" font-weight="800">(1,3)</text>',
        '  <text x="794" y="276" text-anchor="middle" fill="#065f46" font-size="10.2" font-weight="800">Wall</text>',
        '  <rect x="454" y="414" width="366" height="40" rx="9" fill="#dcfce7" stroke="#059669" stroke-width="1.4"/>',
        '  <text x="637" y="438" text-anchor="middle" fill="#065f46" font-size="11.5" font-weight="800">S = K₀₂(u₀),  ε ≡ 0   ⇒   u₀: 0 → 2,  paint x := 0  ✓</text>',
    ]

    # ---------------- PANEL 3: Lemma B.1 Filled Jordan-Disk Pocket ----------------
    L += [
        "  <!-- PANEL 3: Lemma B.1 Filled Kempe Pocket -->",
        '  <rect x="24" y="486" width="398" height="354" rx="14" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.6" filter="url(#cardShadow)"/>',
        '  <text x="42" y="513" fill="#0f172a" font-size="14" font-weight="800">3. Lemma B.1: Filled Pocket</text>',
        '  <rect x="270" y="496" width="136" height="24" rx="7" fill="#fef3c7" stroke="#d97706" stroke-width="1.4"/>',
        '  <text x="338" y="512" text-anchor="middle" fill="#92400e" font-size="10.3" font-weight="800">ε ≡ 0 (Errera |S|=2)</text>',
        '  <text x="42" y="533" fill="#475569" font-size="10.8">Same-shade closed disk S = V \\ U_y needs zero shade flips.</text>',
        # Outer filled S = V \ U_y box on left + U_y pocket on right
        '  <rect x="46" y="550" width="354" height="214" rx="14" fill="#dbeafe" fill-opacity="0.58" stroke="#2563eb" stroke-width="1.8"/>',
        '  <text x="132" y="572" text-anchor="middle" fill="#1e40af" font-size="11.5" font-weight="800">FILLED DISK  S = V \\ U_y  (S = 1)</text>',
        # Trapped island inside S
        '  <circle cx="106" cy="696" r="34" fill="#e0e7ff" stroke="#4f46e5" stroke-width="1.6" stroke-dasharray="4,3"/>',
        '  <text x="106" y="676" text-anchor="middle" fill="#3730a3" font-size="9.8" font-weight="800">Island ⊂ S</text>',
        node_circle(92, 704, 10.5, "#dc2626", "1→3", 8.2),
        node_circle(120, 704, 10.5, "#059669", "3→1", 8.2),
        # U_y pocket on right bounded by ∂S
        '  <ellipse cx="312" cy="656" rx="72" ry="82" fill="#fef3c7" stroke="#dc2626" stroke-width="3" stroke-dasharray="7,4"/>',
        '  <text x="312" y="596" text-anchor="middle" fill="#92400e" font-size="11" font-weight="800">Pocket U_y (S=0)</text>',
        # Clash edge x0 -- y0 across ∂S
        '  <line x1="186" y1="636" x2="286" y2="636" stroke="#dc2626" stroke-width="4.5"/>',
        '  <text x="233" y="623" text-anchor="middle" fill="#991b1b" font-size="10.5" font-weight="800">clash e₀</text>',
        node_circle(186, 636, 15, "#d97706", "0→2", 9.5),
        node_circle(286, 636, 15, "#1d4ed8", "y₀:0", 9.5),
        node_circle(342, 694, 12, "#d97706", "2", 10.5),
        '  <line x1="286" y1="651" x2="332" y2="686" stroke="#1d4ed8" stroke-width="2.5"/>',
        '  <text x="186" y="668" text-anchor="middle" fill="#1e40af" font-size="10.5" font-weight="800">x₀ ∈ S</text>',
        '  <text x="234" y="748" text-anchor="middle" fill="#991b1b" font-size="10.8" font-weight="800">No {0,2} or {1,3} edge crosses ∂S  ⇒  q* = q</text>',
        '  <rect x="40" y="782" width="366" height="40" rx="9" fill="#fef3c7" stroke="#d97706" stroke-width="1.4"/>',
        '  <text x="223" y="806" text-anchor="middle" fill="#92400e" font-size="11.3" font-weight="800">zeroEpsJordanWitness:  t* = t ⊕ 1_S,  ε ≡ 0  ✓</text>',
    ]

    # ---------------- PANEL 4: Theorem 35M & Law 3B-L1 (I6C Tangles) ----------------
    L += [
        "  <!-- PANEL 4: Theorem 35M & Law 3B-L1 -->",
        '  <rect x="438" y="486" width="398" height="354" rx="14" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.6" filter="url(#cardShadow)"/>',
        '  <text x="456" y="513" fill="#0f172a" font-size="14" font-weight="800">4. Thm 35M &amp; Tait Polytope</text>',
        '  <rect x="676" y="496" width="144" height="24" rx="7" fill="#f3e8ff" stroke="#7c3aed" stroke-width="1.4"/>',
        '  <text x="748" y="512" text-anchor="middle" fill="#5b21b6" font-size="10.3" font-weight="800">I6C |S_b|=7 (seq_d=3)</text>',
        '  <text x="456" y="533" fill="#475569" font-size="10.8">1 Jordan disk + ε unlocks seq_d=3 &amp; 100% Tait k=2 traps.</text>',
        # Jordan disk S_b around x0 and z1
        '  <polygon points="466,568 634,558 634,686 466,704" rx="12" fill="#f3e8ff" fill-opacity="0.72" stroke="#7c3aed" stroke-width="2.8" stroke-dasharray="7,4"/>',
        '  <text x="548" y="582" text-anchor="middle" fill="#5b21b6" font-size="11" font-weight="800">Jordan Disk S_b (|S_b| = 7)</text>',
        # Exterior region on right with y0 and z2
        '  <rect x="646" y="558" width="166" height="146" rx="12" fill="#f8fafc" stroke="#94a3b8" stroke-width="1.5" stroke-dasharray="4,4"/>',
        '  <text x="729" y="580" text-anchor="middle" fill="#475569" font-size="10.8" font-weight="800">Exterior S = 0</text>',
        # Diamond edges around x0(568,644), y0(694,644), z1(598,598), z2(666,690)
        '  <line x1="568" y1="644" x2="694" y2="644" stroke="#7c3aed" stroke-width="4"/>',
        '  <line x1="568" y1="644" x2="598" y2="602" stroke="#64748b" stroke-width="2"/>',
        '  <line x1="694" y1="644" x2="598" y2="602" stroke="#64748b" stroke-width="2"/>',
        '  <line x1="568" y1="644" x2="668" y2="686" stroke="#64748b" stroke-width="2"/>',
        '  <line x1="694" y1="644" x2="668" y2="686" stroke="#64748b" stroke-width="2"/>',
        node_circle(568, 644, 14.5, "#7c3aed", "x₀", 10.5),
        node_circle(694, 644, 14.5, "#1d4ed8", "y₀", 10.5),
        node_circle(598, 602, 12.5, "#d97706", "z₁", 10),
        node_circle(668, 686, 12.5, "#d97706", "z₂", 10),
        '  <text x="510" y="648" text-anchor="middle" fill="#5b21b6" font-size="10.2" font-weight="800">t* = t ⊕ 1</text>',
        '  <text x="510" y="664" text-anchor="middle" fill="#5b21b6" font-size="10.2" font-weight="800">q* = q ⊕ ε</text>',
        '  <text x="762" y="648" text-anchor="middle" fill="#065f46" font-size="10.2" font-weight="800">z₁ ≁ z₂</text>',
        '  <text x="762" y="664" text-anchor="middle" fill="#065f46" font-size="10.2" font-weight="800">(75/75 I6C)</text>',
        # Comparison pills at y=720..768
        '  <rect x="454" y="718" width="176" height="50" rx="8" fill="#fef2f2" stroke="#dc2626" stroke-width="1.4"/>',
        '  <text x="542" y="738" text-anchor="middle" fill="#991b1b" font-size="10.5" font-weight="800">Classical 2-Color Kempe:</text>',
        '  <text x="542" y="756" text-anchor="middle" fill="#dc2626" font-size="10.3" font-weight="800">seq_d = 3 &amp; 4.3% Tait Stuck</text>',
        '  <rect x="644" y="718" width="176" height="50" rx="8" fill="#dcfce7" stroke="#059669" stroke-width="1.4"/>',
        '  <text x="732" y="738" text-anchor="middle" fill="#065f46" font-size="10.5" font-weight="800">1 Jordan-Disk Switch:</text>',
        '  <text x="732" y="756" text-anchor="middle" fill="#059669" font-size="10.3" font-weight="800">1 Step &amp; 5,000/5,000 = 100%</text>',
        '  <rect x="454" y="782" width="366" height="40" rx="9" fill="#f3e8ff" stroke="#7c3aed" stroke-width="1.4"/>',
        '  <text x="637" y="806" text-anchor="middle" fill="#5b21b6" font-size="11.3" font-weight="800">coloring_of_jordanDiskGluing:  b₁(𝒢₀, 𝒢₁) = (0, 0)  ✓</text>',
        "</svg>",
    ]
    return "\n".join(L) + "\n"


def pentagon_card(
    cx: float,
    cy: float,
    w: float,
    h: float,
    bg: str,
    border: str,
    title_col: str,
    pill_bg: str,
    pill_col: str,
    wall_title: str,
    witness_line: str,
    metric_line: str,
    verdict_pill: str,
) -> str:
    x0 = cx - w / 2.0
    y0 = cy - h / 2.0
    pw = w - 24.0
    px = cx - pw / 2.0
    py = y0 + h - 32.0
    return "\n".join(
        [
            f'  <rect x="{x0:.1f}" y="{y0:.1f}" width="{w:.1f}" height="{h:.1f}" rx="13" fill="#ffffff" stroke="{border}" stroke-width="2" filter="url(#cardShadow)"/>',
            f'  <rect x="{x0:.1f}" y="{y0:.1f}" width="{w:.1f}" height="28" rx="12" fill="{bg}" stroke="{border}" stroke-width="1.4"/>',
            f'  <text x="{cx:.1f}" y="{y0 + 18.5:.1f}" text-anchor="middle" fill="{title_col}" font-size="11.5" font-weight="800">{esc(wall_title)}</text>',
            f'  <text x="{cx:.1f}" y="{y0 + 48.0:.1f}" text-anchor="middle" fill="#0f172a" font-size="11.2" font-weight="800">{esc(witness_line)}</text>',
            f'  <text x="{cx:.1f}" y="{y0 + 68.0:.1f}" text-anchor="middle" fill="#475569" font-size="10.5" font-weight="700">{esc(metric_line)}</text>',
            f'  <rect x="{px:.1f}" y="{py:.1f}" width="{pw:.1f}" height="23" rx="6" fill="{pill_bg}" stroke="{border}" stroke-width="1.2"/>',
            f'  <text x="{cx:.1f}" y="{py + 15.5:.1f}" text-anchor="middle" fill="{pill_col}" font-size="10.3" font-weight="800">{esc(verdict_pill)}</text>',
        ]
    )


def build_five_part_sharpness_pentagon_svg() -> str:
    # Center hub at (430, 466), 5 surrounding pentagon vertices well-separated in 860x860:
    # Top: (430, 182), Upper-Right: (706, 366), Lower-Right: (628, 676), Lower-Left: (232, 676), Upper-Left: (154, 366)
    pts = [
        (430.0, 182.0),
        (706.0, 366.0),
        (628.0, 676.0),
        (232.0, 676.0),
        (154.0, 366.0),
    ]
    poly_str = " ".join(f"{x:.1f},{y:.1f}" for x, y in pts)

    L: list[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 860 860" width="860" height="860" font-family="{FONT_STACK}">',
        COMMON_DEFS,
        '  <rect width="860" height="860" fill="#f8fafc"/>',
        "  <!-- HEADER & LEGEND -->",
        '  <text x="430" y="31" text-anchor="middle" fill="#0f172a" font-size="19.5" font-weight="800">Slide 5 Upgrade: The 5-Part Sharpness Pentagon</text>',
        '  <text x="430" y="51" text-anchor="middle" fill="#475569" font-size="11.8">Why S² Topology + 2 Catalan Cones (w₃ ≡ 0) + 1 Jordan-Disk Switch is the exact mathematical floor</text>',
        '  <rect x="24" y="64" width="812" height="38" rx="10" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.5" filter="url(#cardShadow)"/>',
        '  <rect x="42" y="72" width="248" height="22" rx="6" fill="#0f172a" stroke="#059669" stroke-width="1.6"/>',
        '  <text x="166" y="87" text-anchor="middle" fill="#86efac" font-size="10.8" font-weight="800">Center: Certified 2-Cone / 1-Switch Floor</text>',
        '  <line x1="312" y1="83" x2="354" y2="83" stroke="#dc2626" stroke-width="3" stroke-dasharray="5,3" marker-end="url(#arrowRed)"/>',
        '  <text x="366" y="87" fill="#991b1b" font-size="11" font-weight="800">Relax Any 1 Assumption  ⇒  Explicit Counterexample Wall (I–V)</text>',
        # Outer dashed pentagon frame + radial spokes
        f'  <polygon points="{poly_str}" fill="#f1f5f9" fill-opacity="0.45" stroke="#cbd5e1" stroke-width="2.2" stroke-dasharray="8,6"/>',
        # Spokes from hub (430, 466) toward the 5 cards (clipped cleanly outside hub & cards)
        '  <line x1="430" y1="392" x2="430" y2="252" stroke="#dc2626" stroke-width="3.2" stroke-dasharray="6,4" marker-end="url(#arrowRed)"/>',
        '  <line x1="552" y1="426" x2="574" y2="414" stroke="#2563eb" stroke-width="3.2" marker-end="url(#arrowBlue)"/>',
        '  <line x1="498" y1="538" x2="564" y2="606" stroke="#d97706" stroke-width="3.2" stroke-dasharray="6,4" marker-end="url(#arrowAmber)"/>',
        '  <line x1="362" y1="538" x2="296" y2="606" stroke="#7c3aed" stroke-width="3.2" stroke-dasharray="6,4" marker-end="url(#arrowPurple)"/>',
        '  <line x1="308" y1="426" x2="286" y2="414" stroke="#dc2626" stroke-width="3.2" stroke-dasharray="6,4" marker-end="url(#arrowRed)"/>',
        # Central Optimal Hub Card (cx=430, cy=466, w=244, h=140)
        '  <rect x="308" y="396" width="244" height="140" rx="16" fill="#0f172a" stroke="#10b981" stroke-width="2.8" filter="url(#cardShadow)"/>',
        '  <text x="430" y="422" text-anchor="middle" fill="#86efac" font-size="13.5" font-weight="900">EXACT OPTIMUM  ✓</text>',
        '  <text x="430" y="445" text-anchor="middle" fill="#ffffff" font-size="12.2" font-weight="800">TwoConeFarkas (w₃ ≡ 0)</text>',
        '  <text x="430" y="466" text-anchor="middle" fill="#cbd5e1" font-size="11.2" font-weight="700">w₁ + w₂ = −1  (0-Loop Static)</text>',
        '  <text x="430" y="487" text-anchor="middle" fill="#c4b5fd" font-size="11.2" font-weight="800">1 Jordan Switch (Thm 35M)</text>',
        '  <rect x="328" y="500" width="204" height="24" rx="7" fill="#065f46" stroke="#10b981" stroke-width="1.2"/>',
        '  <text x="430" y="516" text-anchor="middle" fill="#ecfdf5" font-size="10.5" font-weight="800">633/633 Patches  |  S² H₁ = 0</text>',
        # 5 Surrounding Barrier Cards
        pentagon_card(
            430.0,
            182.0,
            292.0,
            118.0,
            "#fef2f2",
            "#dc2626",
            "#991b1b",
            "#fef2f2",
            "#dc2626",
            "Wall I: Drop to 1-Cone (0 Swaps)",
            "Birkhoff Ghost  g_birk ∈ ℝ³¹  (14/31 {0,1})",
            "Exact NC Span: P₆ y = g_birk  (8 ±1 parts)",
            "Blocks 1-Cone;  2-Cone dot = −84 < 0 ✓",
        ),
        pentagon_card(
            706.0,
            366.0,
            248.0,
            122.0,
            "#dbeafe",
            "#2563eb",
            "#1e40af",
            "#eff6ff",
            "#1d4ed8",
            "Wall II: V₄-Fourier Hull",
            "B₀ ⊕ B₁⊕³  (Tr = 27648, 19456)",
            "1-Planar 6.099 < 6.399 < Mix 6.726",
            "41-Planar Convex Mix Builds g_birk",
        ),
        pentagon_card(
            628.0,
            676.0,
            284.0,
            122.0,
            "#fef3c7",
            "#d97706",
            "#92400e",
            "#fffbeb",
            "#b45309",
            "Wall III: Higher Genus (g ≥ 1)",
            "Fisk Torus (g=1) & Ori_g6_V71 (g=6, w₁=0)",
            "40/40 Plan A0 Locks SAT,  lr_cut = 0/20",
            "110 Ising Singletons Break S² Parity",
        ),
        pentagon_card(
            232.0,
            676.0,
            284.0,
            122.0,
            "#f3e8ff",
            "#7c3aed",
            "#5b21b6",
            "#faf5ff",
            "#6d28d9",
            "Wall IV: Classical 2-Color Kempe",
            "ChiralHB_L5 (I6C) & Errera Tait Space",
            "Primal seq_d = 3 > 2;  Tait 4.3% Stuck",
            "Barriers 35M-B1 & 3B-B2 (1-Disk = 100%)",
        ),
        pentagon_card(
            154.0,
            366.0,
            248.0,
            122.0,
            "#fef2f2",
            "#dc2626",
            "#991b1b",
            "#fef2f2",
            "#b91c1c",
            "Wall V: Non-Hamiltonian Dual",
            "Tutte_46  (V = 25, F* = 46, δ=4, κ=3)",
            "Even Holonomy Cycle  b₁(𝒢₀,𝒢₁) = (1, 1)",
            "Barrier 35M-B2 & 48 Tait Islands",
        ),
        # Bottom summary banner
        '  <rect x="24" y="798" width="812" height="42" rx="10" fill="#dcfce7" stroke="#059669" stroke-width="1.6" filter="url(#cardShadow)"/>',
        '  <text x="430" y="824" text-anchor="middle" fill="#065f46" font-size="12.2" font-weight="800">Takeaway: Every relaxation fails by an explicit witness — 2-Cone Static Farkas + 1 Jordan-Disk Switch is tight.</text>',
        "</svg>",
    ]
    return "\n".join(L) + "\n"


def extract_text_bboxes(svg_path: Path) -> tuple[tuple[float, float], list[tuple[float, float, float, float, str]]]:
    """Parses `svg_path` via ElementTree, checks viewBox `0 0 860 860`, and estimates AABBs for all `<text>` elements."""
    tree = ET.parse(svg_path)
    root = tree.getroot()
    vb = [float(v) for v in root.attrib["viewBox"].split()]
    assert vb == [0.0, 0.0, 860.0, 860.0], f"Unexpected viewBox in {svg_path.name}: {vb}"
    assert root.attrib.get("width") == "860", f"Expected width='860' in {svg_path.name}"

    boxes: list[tuple[float, float, float, float, str]] = []
    for elem in root.iter():
        tag = elem.tag.split("}")[-1]
        if tag != "text":
            continue
        txt = "".join(elem.itertext()).strip()
        if not txt:
            continue
        x = float(elem.attrib["x"])
        y = float(elem.attrib["y"])
        fs = float(elem.attrib.get("font-size", "12"))
        anchor = elem.attrib.get("text-anchor", "start")
        # Conservative glyph width estimate (0.56 * font_size per character) & height (0.82 * font_size)
        est_w = len(txt) * fs * 0.56
        est_h = fs * 0.82
        if anchor == "middle":
            x0, x1 = x - est_w / 2.0, x + est_w / 2.0
        elif anchor == "end":
            x0, x1 = x - est_w, x
        else:
            x0, x1 = x, x + est_w
        y0, y1 = y - est_h * 0.82, y + est_h * 0.18
        boxes.append((x0, y0, x1, y1, txt))
    return (vb[2], vb[3]), boxes


def validate_svg_file(svg_path: Path) -> tuple[int, int]:
    (vw, vh), boxes = extract_text_bboxes(svg_path)
    assert len(boxes) >= 15, f"Too few text elements in {svg_path.name}"
    for x0, y0, x1, y1, txt in boxes:
        assert -2.0 <= x0 and x1 <= vw + 2.0 and 0.0 <= y0 and y1 <= vh, (
            f"Out-of-bounds text '{txt}' at ({x0:.1f},{y0:.1f})-({x1:.1f},{y1:.1f}) in {svg_path.name}"
        )
    overlaps = []
    for i in range(len(boxes)):
        ax0, ay0, ax1, ay1, atxt = boxes[i]
        for j in range(i + 1, len(boxes)):
            bx0, by0, bx1, by1, btxt = boxes[j]
            ix = min(ax1, bx1) - max(ax0, bx0)
            iy = min(ay1, by1) - max(ay0, by0)
            if ix > 1.5 and iy > 1.5:
                overlaps.append((atxt, btxt, ix, iy))
    assert not overlaps, f"Text bounding-box overlap(s) in {svg_path.name}: {overlaps[:3]}"
    return len(boxes), 0


def main() -> None:
    svg1 = OUT_DIR / "single_jordan_disk_switch.svg"
    svg2 = OUT_DIR / "five_part_sharpness_pentagon.svg"
    svg1.write_text(build_single_jordan_disk_switch_svg(), encoding="utf-8")
    svg2.write_text(build_five_part_sharpness_pentagon_svg(), encoding="utf-8")

    for p in (svg1, svg2):
        n_txt, n_ov = validate_svg_file(p)
        print(f"[SVG PASS] {p.name}: XML well-formed, viewBox='0 0 860 860', {n_txt} text boxes, {n_ov} overlaps")


if __name__ == "__main__":
    main()
