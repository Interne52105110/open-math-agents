import OMAStatements.S_mo_260021
import Mathlib

/-!
Complete the square: `-g*x^2 + 2*a*x = a^2/g + (-g*(x - a/g)^2)` since `g ≠ 0`. Hence the integrand
is `exp (a^2/g) * exp (-g*(x - a/g)^2)`, and the constant factor comes out of the integral.
-/

theorem OMA.solution : type_of% @OMA.S_mo_260021.main := by
  intro g a r hg
  have hinv : g * g⁻¹ = 1 := mul_inv_cancel₀ hg.ne'
  have h1 : ∀ x : ℝ, Real.exp (-g*x^2 + 2*a*x) =
      Real.exp (a^2/g) * Real.exp (-g*(x-a/g)^2) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    linear_combination (a^2/g - 2*a*x) * hinv
  simp_rw [h1]
  exact intervalIntegral.integral_const_mul _ _
