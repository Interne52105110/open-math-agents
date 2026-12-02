import OMAStatements.S_arxiv_2606_09096
import Mathlib

/-!
The integrand is `exp (c x)` with `c = i (z + π n / a)`. If `c = 0` the integral of `1` over
`[-a, a]` is `2 a`. Otherwise Mathlib's `integral_exp_mul_complex` gives
`(exp (c a) - exp (-c a)) / c`, which is `2 sin (a z + n π) / (z + π n / a)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09096.main := by
  intro a n z ha
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hint : ∀ x : ℝ, OMA.S_arxiv_2606_09096.intervalMode a n x *
      Complex.exp (Complex.I * z * x) =
      Complex.exp (Complex.I * (z + (Real.pi : ℂ) * n / a) * x) := by
    intro x
    unfold OMA.S_arxiv_2606_09096.intervalMode
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [hint]
  have hw : (z + (Real.pi : ℂ) * n / a) * a = a * z + n * (Real.pi : ℂ) := by
    rw [add_mul, div_mul_cancel₀ _ ha']
    ring
  split_ifs with h0
  · rw [h0]
    simp only [mul_zero, zero_mul, Complex.exp_zero]
    rw [intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  · have hc : Complex.I * (z + (Real.pi : ℂ) * n / a) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero h0
    have e1 : Complex.I * (z + (Real.pi : ℂ) * n / a) * (a : ℂ) =
        ((a : ℂ) * z + n * (Real.pi : ℂ)) * Complex.I := by
      rw [mul_assoc, hw, mul_comm]
    have e2 : Complex.I * (z + (Real.pi : ℂ) * n / a) * ((-a : ℝ) : ℂ) =
        -((a : ℂ) * z + n * (Real.pi : ℂ)) * Complex.I := by
      rw [Complex.ofReal_neg, mul_neg, e1, neg_mul]
    rw [integral_exp_mul_complex hc, e1, e2, Complex.sin, div_eq_div_iff hc h0]
    linear_combination
      ((Complex.exp (((a : ℂ) * z + n * (Real.pi : ℂ)) * Complex.I) -
        Complex.exp (-((a : ℂ) * z + n * (Real.pi : ℂ)) * Complex.I)) *
        (z + (Real.pi : ℂ) * n / a)) * Complex.I_sq
