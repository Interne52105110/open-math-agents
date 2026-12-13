import OMAStatements.S_mo_379113
import Mathlib

/-!
The exponent is imaginary. Uniqueness of norm limits excludes decay.
-/

theorem OMA.solution : type_of% @OMA.S_mo_379113.main := by
  intro ξ
  have h (x : ℝ) : ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  refine ⟨h, fun ht => ?_⟩
  have hl := ht.norm
  simp only [h, norm_zero] at hl
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hl)
