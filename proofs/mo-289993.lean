import OMAStatements.S_mo_289993
import Mathlib

/-!
Take x = ε/2 and a = 2/(3x). The derivative of z^2 - a z^3 is 2z - 3a z^2, which vanishes at 0
and at x; the derivative of 2z - 3a z^2 at 0 is 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  have hx : 0 < ε / 2 := half_pos hε
  have h2 : ∀ z : ℝ, HasDerivAt (fun z : ℝ => z ^ 2) (2 * z) z := fun z => by
    simpa using hasDerivAt_pow 2 z
  have h3 : ∀ z : ℝ, HasDerivAt (fun z : ℝ => z ^ 3) (3 * z ^ 2) z := fun z => by
    simpa using hasDerivAt_pow 3 z
  have hd : ∀ (a z : ℝ), HasDerivAt (fun z : ℝ => z ^ 2 - a * z ^ 3) (2 * z - 3 * a * z ^ 2) z :=
    fun a z => ((h2 z).sub ((h3 z).const_mul a)).congr_deriv (by ring)
  refine ⟨2 / (3 * (ε / 2)), ε / 2, hx, half_lt_self hε,
    (hd _ 0).congr_deriv (by ring), (hd _ (ε / 2)).congr_deriv ?_, ?_⟩
  · linear_combination (-2 * (ε / 2)) * mul_inv_cancel₀ hx.ne'
  · exact (((hasDerivAt_id' (0 : ℝ)).const_mul 2).sub
      ((h2 0).const_mul (3 * (2 / (3 * (ε / 2)))))).congr_deriv (by ring)
