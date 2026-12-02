import OMAStatements.S_arxiv_2001_04240
import Mathlib

/-!
Let a = arcosh (r / tau). The integral of cosh^2 over [0, a] is (sinh a cosh a + a) / 2,
with cosh a = r / tau and sinh a = q := sqrt ((r / tau)^2 - 1). For tau < r the height has
derivative tau * (q⁻¹ * (1 / tau)) and sqrt (1 - tau^2 / r^2) = (tau / r) q, and both sides
equal 2 pi tau^2 (q r / tau + a). At r = tau both sides vanish.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_04240.main := by
  intro τ r hτ hτr
  have hint : ∀ A : ℝ, ∫ s in (0:ℝ)..A, Real.cosh s ^ 2 = (Real.sinh A * Real.cosh A + A) / 2 := by
    intro A
    have hder : ∀ x ∈ Set.uIcc (0:ℝ) A,
        HasDerivAt (fun s => (Real.sinh s * Real.cosh s + s) / 2) (Real.cosh x ^ 2) x := by
      intro x _
      exact ((((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_cosh x)).add
        (hasDerivAt_id' x)).div_const 2).congr_deriv
        (by linear_combination (-1 / 2 : ℝ) * Real.cosh_sq_sub_sinh_sq x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((Real.continuous_cosh.pow 2).intervalIntegrable _ _)]
    simp only [Real.sinh_zero, Real.cosh_zero]
    ring
  rcases hτr.eq_or_lt with h | h
  · rw [← h, OMA.S_arxiv_2001_04240.bridgeArea, div_self hτ.ne', Real.arcosh_zero,
      intervalIntegral.integral_same, div_self (pow_ne_zero 2 hτ.ne'), sub_self, Real.sqrt_zero]
    ring
  have hr : 0 < r := by linarith
  have hc : 1 < r / τ := (one_lt_div hτ).2 h
  have hu : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ.ne'
  have hv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have hq : 0 < Real.sqrt ((r / τ) ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
  have hw : Real.sqrt ((r / τ) ^ 2 - 1) * (Real.sqrt ((r / τ) ^ 2 - 1))⁻¹ = 1 :=
    mul_inv_cancel₀ hq.ne'
  have h1 : HasDerivAt (fun x : ℝ => x / τ) (1 / τ) r := (hasDerivAt_id r).div_const τ
  have h2 := (Real.hasDerivAt_arcosh (x := r / τ) hc).comp r h1
  have hd : HasDerivAt (OMA.S_arxiv_2001_04240.height τ)
      (τ * ((Real.sqrt ((r / τ) ^ 2 - 1))⁻¹ * (1 / τ))) r := h2.const_mul τ
  have hs1 : Real.sqrt (1 - τ ^ 2 / r ^ 2) = τ / r * Real.sqrt ((r / τ) ^ 2 - 1) := by
    rw [show 1 - τ ^ 2 / r ^ 2 = (τ / r) ^ 2 * ((r / τ) ^ 2 - 1) by
        linear_combination (-(τ * τ⁻¹ * (r * r⁻¹) + 1) * (r * r⁻¹)) * hu +
          (-(τ * τ⁻¹ * (r * r⁻¹) + 1)) * hv,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hτ.le hr.le)]
  rw [OMA.S_arxiv_2001_04240.bridgeArea, hint, Real.cosh_arcosh hc.le, Real.sinh_arcosh hc.le,
    hd.deriv, hs1, OMA.S_arxiv_2001_04240.height]
  linear_combination
    (2 * Real.pi * r * Real.sqrt ((r / τ) ^ 2 - 1) * τ -
      2 * Real.pi * τ ^ 2 * Real.arcosh (r / τ) * (r * r⁻¹) *
        (Real.sqrt ((r / τ) ^ 2 - 1) * (Real.sqrt ((r / τ) ^ 2 - 1))⁻¹)) * hu +
    (-(2 * Real.pi * r * Real.sqrt ((r / τ) ^ 2 - 1) * τ) -
      2 * Real.pi * τ ^ 2 * Real.arcosh (r / τ) *
        (Real.sqrt ((r / τ) ^ 2 - 1) * (Real.sqrt ((r / τ) ^ 2 - 1))⁻¹)) * hv +
    (-(2 * Real.pi * τ ^ 2 * Real.arcosh (r / τ))) * hw
