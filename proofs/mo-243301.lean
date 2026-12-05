import OMAStatements.S_mo_243301
import Mathlib

/-!
Part 1 is exp 0 = 1. Part 2 is the chain rule for the complex exponential composed with the
real-linear map s ↦ I λ s. Part 3: the exponent has zero real part, so the factor has norm 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by
  intro lambda u₀
  refine ⟨by simp, fun t => ?_, fun t => ?_⟩
  · have h := (((hasDerivAt_id' t).ofReal_comp).const_mul (Complex.I * lambda)).cexp.mul_const u₀
    refine h.congr_deriv ?_
    rw [Complex.ofReal_one]
    ring
  · rw [norm_mul, Complex.norm_exp]
    simp
