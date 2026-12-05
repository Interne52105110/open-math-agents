import OMAStatements.S_mo_239063
import Mathlib

/-!
By the Leibniz rule D (x ^ p) = p • x ^ (p - 1) • D x, and p = 0 in A since A has
characteristic p.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239063.main := by
  intro p A _ _ D x
  rw [D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
