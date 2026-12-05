import OMAStatements.S_mo_201370
import Mathlib

/-!
Thales' theorem as stated in Mathlib, `angle_eq_pi_div_two_iff_mem_sphere_ofDiameter`,
applied in the Euclidean space of dimension n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_201370.main := by
  intro n a b c
  exact EuclideanGeometry.Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter
