// ============================================================================
// Magnetic Equilateral K_3 Proof Tile & 4-Color Vertex Cap Set (OpenSCAD)
// For physical hands-on demonstration of the Single-Rule K_3 Four-Color Proof:
//   - Seed K_3 -> 180° Hinge-Fold Duplication (SPROUT / 1-Swap) -> Loop-Closure (ZIP)
//   - 5 Triangles zipped around a hub -> pops UP into a 3D Pentagonal Hill (+60° deficit, 138.2° dihedral)
//   - 6 Triangles zipped around a hub -> lies FLAT on the table (0° deficit, 180° dihedral)
//   - 7 or 8 Triangles zipped around a hub -> buckles into 3D Alternating Hills & Valleys (-60°/-120° saddle)
//
// Recommended Hardware:
//   - Option A (Polarity-Free, Best for Arbitrary Hinge Flips):
//     3x 5mm spherical neodymium ball magnets per tile (dropped into the cylindrical roll-capsules
//     at mid-print pause or sealed with the snap-in edge plugs). Spherical magnets rotate freely
//     inside their capsule so ANY tile edge attracts ANY other tile edge in both mountain & valley folds!
//   - Option B (Standard Disc Magnets):
//     6x 5mm x 2mm neodymium disc magnets per tile (2 per edge, paired Left=North-out, Right=South-out
//     so every edge is Hermaphroditic / chirality-matched when flipping 180°!).
// ============================================================================

$fn = 48;

/* [Tile Dimensions] */
// Triangle side length from corner to corner (mm) — 72mm (+50% scale) gives ~23mm corner magnet separation!
edge_length = 72.0;
// Total tile thickness (mm) — must be >= magnet_diam + 1.4mm wall
tile_thickness = 6.8;
// Edge bevel angle from vertical (deg). 35° allows +-70° fold past flat (dihedral 110°..250°),
// easily clearing the 138.19° pentagonal cone angle (deg 5) and +-42° hyperbolic saddle waves (deg 7, 8)!
bevel_angle_deg = 35.0;
// Corner rounding radius (mm)
corner_radius = 3.0;
// Central weight-reduction & color-viewing window radius (mm)
center_window_r = 12.0;

/* [Magnet Pockets (Hermaphroditic Dual-Disc or Free-Rolling Sphere)] */
// "dual_disc" (2x cylinder/disc magnets per edge, N-out/S-out) or "sphere_capsule" (1x 5mm ball magnet per edge)
magnet_mode = "dual_disc"; // ["dual_disc", "sphere_capsule"]
// Magnet diameter + 0.15mm snug friction-fit clearance (mm) — 5.15 for 5x3mm, 4.15 for 4x2mm
magnet_diam = 5.15;
// Magnet axial length / thickness + 0.15mm snug clearance (mm) — 3.15 for 5x3mm, 2.15 for 4x2mm
magnet_thick = 3.15;
// Half-spacing of dual magnets along each edge as a fraction of edge_length (0.12 keeps magnets well away from 60° corners!)
magnet_pair_offset = 0.12;
// Thin outer skin wall between magnet cavity and beveled edge face (mm) — 0.8mm = 2 perimeter lines
edge_skin_wall = 0.8;

/* [Two-Piece Machine Screw Fasteners (M2 default)] */
// Split plane Z offset above mid-plane (mm) — +1.4mm creates deep drop-in U-pockets in the base + a 2.0mm screwed top lid
split_z = 1.4;
// Self-tapping pilot hole diameter in bottom half (mm) — ~1.85 for M2, ~1.45 for M1.6
screw_thread_d = 1.85;
// Clearance hole diameter in top half (mm) — ~2.2 for M2, ~1.8 for M1.6
screw_shaft_d = 2.2;
// Screw head counterbore diameter (mm)
screw_head_d = 4.0;
// Screw head counterbore depth (mm) — leaves ~0.8mm flange in 2.0mm lid
screw_head_h = 1.2;
// Radial distance of the 3 screw holes from tile center along vertex bisectors (mm)
screw_inset = 21.0;

/* [4-Color Corner Vertex Socket System] */
// Radius of corner snap-in color cap socket (mm)
vertex_socket_r = 4.0;
// Distance from exact geometric triangle vertex to socket center (mm)
vertex_inset = 10.5;

/* [Render Selection] */
// "two_piece_print_plate" (recommended), "tile_with_cap_preview", "tile_only_pause_print", "color_cap_pegs"
part_to_render = "two_piece_print_plate"; // ["two_piece_print_plate", "tile_with_cap_preview", "tile_only_pause_print", "color_cap_pegs"]


// ----------------------------------------------------------------------------
// Derived Equilateral Geometry
// ----------------------------------------------------------------------------
circum_r = edge_length / sqrt(3);
in_r     = edge_length / (2 * sqrt(3));

function tri_pts(r_in) = [
    [ -r_in * sqrt(3), -r_in ],
    [ +r_in * sqrt(3), -r_in ],
    [  0,              +2 * r_in ]
];

// Double-beveled equilateral prism: widest at z = 0 (mid-plane), chamfered at `bevel_angle_deg` on top & bottom
// so the magnetic contact ridge runs right along the z = 0 mid-plane!
module beveled_equilateral_body() {
    h_half = tile_thickness / 2;
    inset_bevel = h_half * tan(bevel_angle_deg);
    r_mid = in_r - corner_radius;
    r_top = max(1.0, r_mid - inset_bevel);

    hull() {
        // Mid-plane equator (z = 0): sharp magnetic hinge line
        translate([0, 0, -0.2])
            linear_extrude(height = 0.4)
                offset(r = corner_radius)
                    polygon(points = tri_pts(r_mid));
        // Top beveled face (z = +h_half)
        translate([0, 0, h_half - 0.15])
            linear_extrude(height = 0.15)
                offset(r = corner_radius)
                    polygon(points = tri_pts(r_top));
        // Bottom beveled face (z = -h_half)
        translate([0, 0, -h_half])
            linear_extrude(height = 0.15)
                offset(r = corner_radius)
                    polygon(points = tri_pts(r_top));
    }
}

// 3 Edge Magnet Cavities (placed along the 3 mid-plane edge normals at distance `in_r - edge_skin_wall - magnet_diam/2`)
module magnet_cavities() {
    for (ang = [0, 120, 240]) {
        rotate([0, 0, ang]) {
            // Bottom edge lies at y = -in_r, outward normal is (0, -1, 0), edge tangent is (+1, 0, 0)
            if (magnet_mode == "sphere_capsule") {
                // Cylindrical roll-capsule parallel to the edge at y = -(in_r - edge_skin_wall - magnet_diam/2)
                yc = -(in_r - edge_skin_wall - magnet_diam / 2);
                translate([0, yc, 0])
                    rotate([0, 90, 0])
                        cylinder(h = magnet_diam * 1.45, d = magnet_diam, center = true);
            } else {
                // Dual hermaphroditic disc pockets (Left = N-out, Right = S-out)
                yc = -(in_r - edge_skin_wall - magnet_thick / 2);
                for (x_off = [-edge_length * magnet_pair_offset, +edge_length * magnet_pair_offset]) {
                    translate([x_off, yc, 0]) {
                        rotate([90, 0, 0])
                            cylinder(h = magnet_thick, d = magnet_diam, center = true);
                        // Vertical drop-in U-slot up to split_z so magnets seat deeply in the base without jumping out
                        if (split_z > 0) {
                            translate([0, 0, split_z / 2 + 0.05])
                                cube([magnet_diam, magnet_thick, split_z + 0.1], center = true);
                        }
                    }
                }
            }
        }
    }
}

// 3 Corner 4-Color Vertex Sockets + Central Equilateral Frame Window
module corner_sockets_and_window() {
    // // 3 corner through-sockets for snap-in Red/Green/Blue/Yellow Klein-4 color pegs (disabled during testing)
    // for (ang = [0, 120, 240]) {
    //     rotate([0, 0, ang]) {
    //         translate([0, 2 * in_r - vertex_inset, 0]) {
    //             cylinder(h = tile_thickness + 2, r = vertex_socket_r, center = true);
    //             // Counterbore lip
    //             translate([0, 0, tile_thickness / 2 - 0.8])
    //                 cylinder(h = 1.8, r = vertex_socket_r + 0.8, center = false);
    //             translate([0, 0, -tile_thickness / 2 - 1.0])
    //                 cylinder(h = 1.8, r = vertex_socket_r + 0.8, center = false);
    //         }
    //     }
    // }
    // Central triangular lightening window with beveled inner rim
    linear_extrude(height = tile_thickness + 2, center = true)
        offset(r = 1.5)
            polygon(points = tri_pts(center_window_r / 2));
}

module magnetic_k3_tile() {
    difference() {
        beveled_equilateral_body();
        magnet_cavities();
        corner_sockets_and_window();
    }
}

// 3 Machine Screw Holes (placed at `screw_inset` along each vertex bisector)
module screw_holes_bottom() {
    // Through self-tapping pilot holes in bottom half
    for (ang = [0, 120, 240]) {
        rotate([0, 0, ang])
            translate([0, screw_inset, -tile_thickness / 2 - 0.5])
                cylinder(h = split_z + tile_thickness / 2 + 1.0, d = screw_thread_d, center = false);
    }
}

module screw_holes_top() {
    for (ang = [0, 120, 240]) {
        rotate([0, 0, ang])
            translate([0, screw_inset, 0]) {
                // Clearance shaft through top lid
                translate([0, 0, split_z - 0.5])
                    cylinder(h = tile_thickness / 2 - split_z + 1.0, d = screw_shaft_d, center = false);
                // Counterbore for screw head on top face
                translate([0, 0, tile_thickness / 2 - screw_head_h])
                    cylinder(h = screw_head_h + 0.5, d = screw_head_d, center = false);
            }
    }
}

module tile_bottom_half() {
    difference() {
        intersection() {
            magnetic_k3_tile();
            translate([-edge_length, -edge_length, -tile_thickness])
                cube([edge_length * 2, edge_length * 2, tile_thickness + split_z]);
        }
        screw_holes_bottom();
    }
}

module tile_top_half() {
    difference() {
        intersection() {
            magnetic_k3_tile();
            translate([-edge_length, -edge_length, split_z])
                cube([edge_length * 2, edge_length * 2, tile_thickness]);
        }
        screw_holes_top();
    }
}

module color_cap_peg(col_hex) {
    color(col_hex) {
        cylinder(h = tile_thickness - 0.4, r = vertex_socket_r - 0.15, center = true);
        translate([0, 0, tile_thickness / 2 - 0.9])
            cylinder(h = 0.9, r = vertex_socket_r + 0.65, center = false);
        translate([0, 0, -tile_thickness / 2])
            cylinder(h = 0.9, r = vertex_socket_r + 0.65, center = false);
    }
}

// ----------------------------------------------------------------------------
// Main Assembly / Print Layout
// ----------------------------------------------------------------------------
if (part_to_render == "two_piece_print_plate") {
    // Both halves print inside (split) face flat on the build plate for a seamless mate
    translate([-edge_length * 0.65, 0, split_z])
        rotate([180, 0, 0])
            tile_bottom_half();
    translate([+edge_length * 0.65, 0, -split_z])
        tile_top_half();
} else if (part_to_render == "tile_only_pause_print") {
    magnetic_k3_tile();
} else if (part_to_render == "color_cap_pegs") {
    cols = ["#ff4d6a", "#00e396", "#00d2ff", "#ffd24d"];
    for (i = [0 : 3]) {
        translate([i * 12 - 18, 0, tile_thickness / 2])
            color_cap_peg(cols[i]);
    }
} else {
    // Full preview of Seed K_3 tile with Red (0), Green (1), Blue (2) corner pegs installed
    color("#1e2d4a") magnetic_k3_tile();
    preview_cols = ["#ff4d6a", "#00e396", "#00d2ff"];
    for (i = [0 : 2]) {
        rotate([0, 0, i * 120])
            translate([0, 2 * in_r - vertex_inset, 0])
                color_cap_peg(preview_cols[i]);
    }
}
