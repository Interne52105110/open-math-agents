import OMAStatements.S_mo_239649
import Mathlib

/-!
Write f/g - z = (f - z g)/g and use multiplicativity of normSq; then 1 + |f/g|^2 = (|f|^2+|g|^2)/|g|^2
and the common factor |g|^2 cancels.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239649.main := by
  intro f g z hg
  have hb : Complex.normSq g ≠ 0 := (Complex.normSq_pos.mpr hg).ne'
  have e1 : f / g - z = (f - z * g) / g := by
    rw [sub_div, mul_div_assoc, div_self hg, mul_one]
  rw [e1, Complex.normSq_div, Complex.normSq_div]
  have e2 : (1 + Complex.normSq f / Complex.normSq g) * (1 + Complex.normSq z) =
      ((Complex.normSq f + Complex.normSq g) * (1 + Complex.normSq z)) / Complex.normSq g := by
    rw [eq_div_iff hb]
    linear_combination (Complex.normSq f * (1 + Complex.normSq z)) * (mul_inv_cancel₀ hb)
  rw [e2, div_div_div_cancel_right₀ hb]
