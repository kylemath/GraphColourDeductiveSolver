import FourColor633
import Main

theorem FourColor633Proved.theoremProved.{u} : FourColor633.Statement.{u} :=
  ⟨@four_color_euler.{u}, @four_color_planar.{u}, @five_color_planar.{u},
   nonvacuous_K4_spherical, nonvacuous_K5_not_spherical, nonvacuous_K33_not_spherical⟩
