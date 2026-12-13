import OMAStatements.S_mo_376961
import Mathlib

/-!
Separate the constant power and rewrite the exponential power as one exponential.
Integrate with the negative rate given by the product of the two positive parameters.
-/

theorem OMA.solution : type_of% @OMA.S_mo_376961.main := by
  intro α σ μ ha _ hm
  refine ⟨by simp, by simp [Real.zero_rpow ha.ne'], by simp, ?_, ?_⟩
  · intro t₁ t₂ u
    rw [← Real.exp_add]
    congr 1
    ring
  · intro u
    have e (s : ℝ) : |Real.exp (-μ * s) * σ * u| ^ α =
        Real.exp (-(α * μ) * s) * |σ * u| ^ α := by
      rw [mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _),
        Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _), ← Real.exp_mul]
      ring_nf
    simp_rw [e]
    rw [MeasureTheory.integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos (mul_pos ha hm))]
    simp only [mul_zero, Real.exp_zero]
    ring
