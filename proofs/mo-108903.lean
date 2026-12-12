import OMAStatements.S_mo_108903
import Mathlib

/-!
Mapping the equation into the reals would give a negative square.
-/

theorem OMA.solution : type_of% @OMA.S_mo_108903.main := by
  rintro L _ ⟨φ⟩ d hd ⟨x, hx⟩
  have h := congrArg φ hx
  rw [map_pow, map_neg, map_ratCast] at h
  exact (not_lt_of_ge (sq_nonneg (φ x))) (h.trans_lt (neg_neg_of_pos (by exact_mod_cast hd)))
