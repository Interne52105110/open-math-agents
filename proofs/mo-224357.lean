import OMAStatements.S_mo_224357
import Mathlib

/-!
Two monotone sequences monovary, so the rearrangement inequality
(Monovary.sum_mul_comp_perm_le_sum_mul) applies to any permutation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_224357.main := by
  intro n a b ha hb σ
  exact (ha.monovary hb).sum_mul_comp_perm_le_sum_mul
