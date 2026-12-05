import OMAStatements.S_mo_227986
import Mathlib

/-!
Take t = |C| + 1, which is positive and exceeds C.
-/

theorem OMA.solution : type_of% @OMA.S_mo_227986.main := by
  intro C
  have ht : 0 < |C| + 1 := by linarith [abs_nonneg C]
  refine ⟨|C| + 1, ht, ?_⟩
  rw [div_lt_one ht]
  linarith [le_abs_self C]
