import OMAStatements.S_mo_280607
import Mathlib

/-!
Evaluate both sides at -1: the left side gives 0^n (which is 0 or 1), the right side gives -2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  have h1 := congrArg (Polynomial.eval (-1 : ℚ)) h
  rcases n with _ | n <;> norm_num at h1
