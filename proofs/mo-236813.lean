import OMAStatements.S_mo_236813
import Mathlib

/-!
On (0, ∞) the first derivative of (n-1) log E - E is (n-1)/E - 1, so near
p = n ε > 0 the derivative agrees with that function and the second
derivative at p is -(n-1)/p^2. Its absolute value is (n-1)/(n^2 ε^2), which is
at most n/(n^2 ε^2) = 1/(n ε^2).
-/

theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by
  intro n ε hn hε
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp : 0 < (n : ℝ) * ε := mul_pos hn0 hε
  have hd : ∀ E : ℝ, 0 < E →
      deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) E = ((n : ℝ) - 1) * E⁻¹ - 1 := by
    intro E hE
    exact (((Real.hasDerivAt_log hE.ne').const_mul ((n : ℝ) - 1)).sub (hasDerivAt_id' E)).deriv
  have heq : deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) =ᶠ[nhds ((n : ℝ) * ε)]
      fun E => ((n : ℝ) - 1) * E⁻¹ - 1 := by
    filter_upwards [lt_mem_nhds hp] with E hE using hd E hE
  have h3 : deriv (fun E : ℝ => ((n : ℝ) - 1) * E⁻¹ - 1) ((n : ℝ) * ε) =
      ((n : ℝ) - 1) * -(((n : ℝ) * ε) ^ 2)⁻¹ :=
    (((hasDerivAt_inv hp.ne').const_mul ((n : ℝ) - 1)).sub_const 1).deriv
  have h2 : deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε) =
      -(((n : ℝ) - 1) / ((n : ℝ) * ε) ^ 2) := by
    rw [heq.deriv_eq, h3]
    ring
  refine ⟨by rw [h2]; ring, ?_⟩
  rw [h2, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg _)),
    div_le_div_iff₀ (pow_pos hp 2) (mul_pos hn0 (pow_pos hε 2))]
  nlinarith [mul_pos hn0 (pow_pos hε 2)]
