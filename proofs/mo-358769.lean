import OMAStatements.S_mo_358769
import Mathlib

/-!
Counterexample: a = 1/2 and h w = exp (w/2). The left side holds with g = 1, but the right side
would make h invariant under w ↦ w + 2πi near the puncture, while h (w + 2πi) = -h w ≠ 0.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358769.main) := by
  intro H
  have key := H (1/2) (fun w => Complex.exp ((1/2 : ℂ) * w))
    (Differentiable.differentiableOn
      (Complex.differentiable_exp.comp (differentiable_id.const_mul _)))
    (fun w _ => by
      rw [← Complex.exp_add]
      congr 1
      ring)
  obtain ⟨f, m, r, -, hr, -, hf⟩ :=
    key.mp ⟨fun _ => 1, 1, MeromorphicAt.const 1 0, one_pos, le_rfl, fun w _ => (mul_one _).symm⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℂ, ‖Complex.exp w₀‖ < r := by
    refine ⟨((Real.log (r / 2) : ℝ) : ℂ), ?_⟩
    rw [Complex.norm_exp_ofReal, Real.exp_log (by positivity)]
    exact half_lt_self hr
  have hper : Complex.exp (w₀ + 2 * (Real.pi : ℂ) * Complex.I) = Complex.exp w₀ := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h1 : Complex.exp ((1/2 : ℂ) * (w₀ + 2 * (Real.pi : ℂ) * Complex.I)) =
      Complex.exp ((1/2 : ℂ) * w₀) :=
    (hf _ (by rw [hper]; exact hw₀)).trans
      ((congrArg (fun z => f z / z ^ m) hper).trans (hf _ hw₀).symm)
  have h2 : Complex.exp ((1/2 : ℂ) * (w₀ + 2 * (Real.pi : ℂ) * Complex.I)) =
      - Complex.exp ((1/2 : ℂ) * w₀) := by
    rw [show (1/2 : ℂ) * (w₀ + 2 * (Real.pi : ℂ) * Complex.I) =
      1/2 * w₀ + (Real.pi : ℂ) * Complex.I by ring, Complex.exp_add, Complex.exp_pi_mul_I,
      mul_neg_one]
  exact Complex.exp_ne_zero ((1/2 : ℂ) * w₀) (by linear_combination (1/2 : ℂ) * h2 - (1/2 : ℂ) * h1)
