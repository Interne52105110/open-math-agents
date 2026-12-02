import OMAStatements.S_mo_251013
import Mathlib

/-!
For 1 < s < 2 the number s - 1 lies strictly between 0 and 1, so its logarithm is negative, and
the Riemann zeta function has positive real part at real arguments greater than 1 (Mathlib's
riemannZeta_re_pos_of_one_lt).
-/

theorem OMA.solution : type_of% @OMA.S_mo_251013.main := by
  intro s h1 h2
  have hlog : Real.log (s - 1) < 0 := Real.log_neg (by linarith) (by linarith)
  exact mul_neg_of_neg_of_pos hlog (riemannZeta_re_pos_of_one_lt h1)
