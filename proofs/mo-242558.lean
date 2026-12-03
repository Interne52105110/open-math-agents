import OMAStatements.S_mo_242558
import Mathlib

/-!
Fundamental theorem of calculus with the antiderivative
F t = (1/3) log (1 + t) - (1/6) log (t^2 - t + 1) + (1/√3) arctan ((2t - 1)/√3),
whose derivative is 1 / (1 + t^3) on [0, 1]; then F 1 - F 0 is evaluated with arctan (1/√3) = π/6.
-/

theorem OMA.solution : type_of% @OMA.S_mo_242558.main := by
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsne : Real.sqrt 3 ≠ 0 := hs0.ne'
  set s := Real.sqrt 3
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => 1 / 3 * Real.log (1 + t)
      - 1 / 6 * Real.log (t ^ 2 - t + 1) + 1 / s * Real.arctan ((2 * t - 1) / s))
      (1 / (1 + x ^ 3)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    obtain ⟨hx0, hx1⟩ := hx
    have h1 : 1 + x ≠ 0 := by linarith
    have h2' : 0 < x ^ 2 - x + 1 := by nlinarith [sq_nonneg (2 * x - 1)]
    have h2 : x ^ 2 - x + 1 ≠ 0 := h2'.ne'
    have h3' : 0 < 1 + x ^ 3 := by have := pow_nonneg hx0 3; linarith
    have h3 : 1 + x ^ 3 ≠ 0 := h3'.ne'
    have hA : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id' (x := x)).const_add 1
    have hB : HasDerivAt (fun t : ℝ => t ^ 2 - t + 1) (2 * x - 1) x := by
      exact (((hasDerivAt_pow 2 x).sub (hasDerivAt_id' (x := x))).add_const 1).congr_deriv
        (by norm_num)
    have hC : HasDerivAt (fun t : ℝ => (2 * t - 1) / s) (2 / s) x := by
      exact ((((hasDerivAt_id' (x := x)).const_mul 2).sub_const 1).div_const s).congr_deriv
        (by ring)
    have hq : 1 + ((2 * x - 1) / s) ^ 2 = 4 * (x ^ 2 - x + 1) / 3 := by
      rw [div_pow, hs]
      ring
    have hF := ((hA.log h1).const_mul (1 / 3)).sub ((hB.log h2).const_mul (1 / 6))
      |>.add (hC.arctan.const_mul (1 / s))
    refine hF.congr_deriv ?_
    rw [hq]
    have hk : 1 / s * (1 / (4 * (x ^ 2 - x + 1) / 3) * (2 / s))
        = 1 / 2 * (1 / (x ^ 2 - x + 1)) * (3 / s ^ 2) := by
      rw [one_div_div, div_mul_eq_div_div_swap]
      ring
    rw [hk, hs, show 1 + x ^ 3 = (1 + x) * (x ^ 2 - x + 1) by ring,
      eq_div_iff (mul_ne_zero h1 h2)]
    linear_combination (x ^ 2 - x + 1) / 3 * mul_inv_cancel₀ h1
      + (1 + x) * (2 - x) / 3 * mul_inv_cancel₀ h2
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (1 + t ^ 3)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have : 0 ≤ x ^ 3 := pow_nonneg hx.1 3
    exact (by linarith : (0:ℝ) < 1 + x ^ 3).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have ha1 : Real.arctan (1 / s) = Real.pi / 6 := by
    rw [← Real.tan_pi_div_six]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have e1 : (2 * (1:ℝ) - 1) / s = 1 / s := by norm_num
  have e0 : (2 * (0:ℝ) - 1) / s = -(1 / s) := by ring
  have l1 : Real.log (1 + 1) = Real.log 2 := by norm_num
  have l2 : Real.log ((1:ℝ) ^ 2 - 1 + 1) = 0 := by norm_num
  have l3 : Real.log (1 + (0:ℝ)) = 0 := by norm_num
  have l4 : Real.log ((0:ℝ) ^ 2 - 0 + 1) = 0 := by norm_num
  simp only [e1, e0, Real.arctan_neg, ha1, l1, l2, l3, l4]
  field_simp
  ring
