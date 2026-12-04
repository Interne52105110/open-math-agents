import OMAStatements.S_mo_38253
import Mathlib

/-!
Expand the product of the sums of two exponentials into a sum over sign choices of single exponentials
`exp (2 pi i s theta)`, integrate termwise, and evaluate each integral: it is `2 pi` when `s = 0`, and
otherwise `(exp (i w) - exp (-i w)) / (2 pi i s)` with `w = 2 pi^2 s`, which gives the sine quotient.
-/

theorem OMA.solution : type_of% @OMA.S_mo_38253.main := by
  intro n a
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have key : ∀ s : ℤ, (1 / (2 * (Real.pi : ℂ))) *
      (∫ θ in (-(Real.pi : ℝ))..Real.pi,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (θ : ℂ))) =
      if s = 0 then 1 else
        Complex.sin (2 * (Real.pi : ℂ)^2 * (s : ℂ)) / (2 * (Real.pi : ℂ)^2 * (s : ℂ)) := by
    intro s
    split_ifs with hs
    · subst hs
      have h0 : ∀ θ : ℝ,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ)) = 1 := by
        intro θ
        simp
      simp only [h0, intervalIntegral.integral_const, Complex.real_smul]
      push_cast
      linear_combination mul_inv_cancel₀ hpi
    · have hs' : (s : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hs
      have hc : 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) ≠ 0 := by
        simp [hs', hpi, Complex.I_ne_zero]
      rw [integral_exp_mul_complex hc]
      have e1 : 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * ((Real.pi : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ)^2 * (s : ℂ)) * Complex.I := by ring
      have e2 : 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * ((-Real.pi : ℝ) : ℂ) =
          (-(2 * (Real.pi : ℂ)^2 * (s : ℂ))) * Complex.I := by push_cast; ring
      rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      field_simp
      ring
  have expand : ∀ θ : ℝ,
      (∏ k, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (θ : ℂ)) +
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (θ : ℂ)))) =
      ∑ σ : Fin n → Bool, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((∑ k, if σ k then a k else -(a k) : ℤ)) : ℂ) * (θ : ℂ)) := by
    intro θ
    have h1 : ∀ k, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (θ : ℂ)) +
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (θ : ℂ))) =
        ∑ b : Bool, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((if b then a k else -(a k) : ℤ)) : ℂ) * (θ : ℂ)) := by
      intro k
      rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true]
      push_cast
      ring_nf
    rw [Finset.prod_congr rfl (fun k _ => h1 k), Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [← Complex.exp_sum, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum
    (fun σ _ => Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun σ _ => key (∑ k, if σ k then a k else -(a k)))
