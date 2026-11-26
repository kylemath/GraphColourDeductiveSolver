import Statements

/-!
# Challenge: External `leanprover/comparator` Trust Gate

Target declarations for `leanprover/comparator` (`comparator.json`), importing **only**
`FourColor/Statements.lean` (which itself imports **only** upstream `Mathlib`).
Every theorem below is proved without `sorry` or `native_decide` in `FourColor/Main.lean`.
-/

theorem four_color_euler : FourColor.Statements.FourColorEulerStmt := sorry

theorem four_color_planar : FourColor.Statements.FourColorPlanarStmt := sorry

theorem five_color_planar : FourColor.Statements.FiveColorPlanarStmt := sorry

theorem nonvacuous_K4_spherical : FourColor.Statements.NonvacuousK4Stmt := sorry

theorem nonvacuous_K5_not_spherical : FourColor.Statements.NonvacuousK5Stmt := sorry

theorem nonvacuous_K33_not_spherical : FourColor.Statements.NonvacuousK33Stmt := sorry
