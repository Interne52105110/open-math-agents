import OMAStatements.S_mo_262988
import Mathlib

/-!
Since `log √(a b) = (log a + log b) / 2`, both differences equal `(log b - log a) / 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262988.main := by
  intro a b ha hb
  rw [Real.log_sqrt (mul_pos ha hb).le, Real.log_mul ha.ne' hb.ne']
  congr 1
  ring
