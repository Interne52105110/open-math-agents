import OMAStatements.S_mo_279695
import Mathlib

/-!
With c = (x²+y²)/(yP-xQ) we have c(yP-xQ) = x²+y², so x(cQ)-y(cP) = -(x²+y²), and dividing by
x²+y² gives -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279695.main := by
  intro x y P Q h1 h2 c
  have hc : c * (y * P - x * Q) = x ^ 2 + y ^ 2 := div_mul_cancel₀ _ h2
  rw [div_eq_iff h1]
  linear_combination (-1 : ℝ) * hc
