import OMAStatements.S_mo_277827
import Mathlib

/-!
Factor the integrand as exp(-t c) * exp(-t x^2), pull out the constant and use the
Gaussian integral ∫ exp(-t x^2) = sqrt(π/t).
-/

theorem OMA.solution : type_of% @OMA.S_mo_277827.main := by
  intro t c _
  have h : (fun x : ℝ => Real.exp (-t*(x^2+c))) =
      fun x => Real.exp (-t*c) * Real.exp (-t * x^2) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h, MeasureTheory.integral_const_mul, integral_gaussian]
