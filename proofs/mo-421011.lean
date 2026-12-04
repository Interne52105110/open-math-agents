import OMAStatements.S_mo_421011
import Mathlib

/-!
The statement is false. Counterexample: the Gaussian density psi k = exp (-k^2) is positive and
integrable, and its Fourier transform is f x = sqrt pi * exp (-x^2/4) (Mathlib's
`fourierIntegral_gaussian`), which tends to 0 at infinity without reaching its infimum:
f (|x0| + 1) < f x0 for every x0.
-/

open Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421011.main) := by
  intro h
  have hint_eq : ∀ x : ℝ, (∫ k : ℝ, ((Real.exp (-1 * k ^ 2) : ℝ) : ℂ) * cexp (I * (k : ℂ) * (x : ℂ)))
      = ∫ k : ℝ, cexp (I * (x : ℂ) * (k : ℂ)) * cexp (-1 * (k : ℂ) ^ 2) := by
    intro x
    congr 1
    funext k
    rw [mul_comm, mul_right_comm I]
    push_cast
    rfl
  have hval : ∀ x : ℝ, ((Real.sqrt Real.pi * Real.exp (-x ^ 2 / 4) : ℝ) : ℂ)
      = ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * cexp (-(x : ℂ) ^ 2 / (4 * 1)) := by
    intro x
    rw [div_one, mul_one, Real.sqrt_eq_rpow, Complex.ofReal_mul,
      Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  obtain ⟨x₀, hx₀⟩ := h (fun k => Real.exp (-1 * k ^ 2))
    (fun x => Real.sqrt Real.pi * Real.exp (-x ^ 2 / 4)) (fun k => Real.exp_pos _)
    (integrable_exp_neg_mul_sq one_pos)
    (fun x => (hval x).trans
      ((fourierIntegral_gaussian (b := 1) (by simp) (x : ℂ)).symm.trans (hint_eq x).symm))
  have h1 := hx₀ (|x₀| + 1)
  have hsq : x₀ ^ 2 < (|x₀| + 1) ^ 2 := by nlinarith [abs_nonneg x₀, sq_abs x₀]
  have h2 : Real.exp (-(|x₀| + 1) ^ 2 / 4) < Real.exp (-x₀ ^ 2 / 4) :=
    Real.exp_lt_exp.mpr (by linarith)
  have h3 := mul_lt_mul_of_pos_left h2 (Real.sqrt_pos.mpr Real.pi_pos)
  linarith
