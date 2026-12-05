import OMAStatements.S_mo_404475
import Mathlib

/-!
Split the sum over {1, 2}: the first term is exp(i pi/2) = i, the second is 2^d exp(2 pi i) = 2^d.
-/

theorem OMA.solution : type_of% @OMA.S_mo_404475.main := by
  intro d
  have h : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have e1 : Complex.exp (2 * Real.pi * Complex.I * ((((1 : ℕ) : ℂ)) ^ 2 / (2 * 2)))
      = Complex.I := by
    have : 2 * (Real.pi : ℂ) * Complex.I * ((((1 : ℕ) : ℂ)) ^ 2 / (2 * 2))
        = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have e2 : Complex.exp (2 * Real.pi * Complex.I * ((((2 : ℕ) : ℂ)) ^ 2 / (2 * 2)))
      = 1 := by
    have : 2 * (Real.pi : ℂ) * Complex.I * ((((2 : ℕ) : ℂ)) ^ 2 / (2 * 2))
        = 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_two_pi_mul_I]
  rw [h, Finset.sum_pair (by norm_num), e1, e2]
  norm_num
