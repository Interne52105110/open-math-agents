import OMAStatements.S_mo_37968
import Mathlib

/-!
The difference of the two midpoints is half of `y - z`, and the norm of half a vector is half its
norm.
-/

theorem OMA.solution : type_of% @OMA.S_mo_37968.main := by
  intro E _ _ x y z
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, add_sub_add_left_eq_sub,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring
