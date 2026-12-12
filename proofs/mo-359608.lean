import OMAStatements.S_mo_359608
import Mathlib

/-!
The list product is the canonical alternating map. Apply its permutation law.
-/

open ExteriorAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_359608.main := by
  intro k V _ _ _
  refine ⟨ι_sq_zero (R := k), fun v w => eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := k) v w), ?_⟩
  intro n v σ
  exact (ιMulti k n).map_perm v σ
