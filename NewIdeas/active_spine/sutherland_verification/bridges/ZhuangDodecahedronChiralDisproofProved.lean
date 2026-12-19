import ZhuangDodecahedronChiralDisproof
import ZhuangDodecahedronDisproof

theorem ZhuangDodecahedronChiralDisproofProved.theoremProved :
    ZhuangDodecahedronChiralDisproof.Statement :=
  ⟨ZhuangDodecahedronDisproof.all_unit_norm,
   ZhuangDodecahedronDisproof.all_vertex_orth,
   ZhuangDodecahedronDisproof.all_lines_distinct,
   ZhuangDodecahedronDisproof.trivial_pu3_stabilizer_minors,
   ZhuangDodecahedronDisproof.chiral_twin_disjoint_components,
   ZhuangDodecahedronDisproof.f11_root_valid⟩
