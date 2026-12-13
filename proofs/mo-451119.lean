import OMAStatements.S_mo_451119
import Mathlib

/-!
Factor the exponential of the sum and expand the second exponential.
Linearity of the inner product turns the phase into an nth power.
-/

theorem OMA.solution : type_of% @OMA.S_mo_451119.main := by
  intro d r u h
  let z := Complex.I * (inner ℝ u h : ℂ)
  have series (x : ℂ) : Complex.exp x = ∑' n : ℕ, x ^ n / n.factorial := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [show (r : ℂ) * (Complex.exp z - 1) = -(r : ℂ) + r * Complex.exp z by ring,
    Complex.exp_add, series ((r : ℂ) * Complex.exp z), ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [inner_smul_right, Complex.ofReal_mul, Complex.ofReal_natCast,
    show Complex.I * ((n : ℂ) * (inner ℝ u h : ℂ)) = n * z by unfold z; ring,
    Complex.exp_nat_mul, mul_pow]
  ring
