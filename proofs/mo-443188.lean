import OMAStatements.S_mo_443188
import Mathlib

/-!
Mass one: pull out the constant and use the Gaussian integral
`∫ exp (-b x ^ 2) = √(π / b)` with `b = 1 / (4 t)`.
Heat equation: compute both derivatives with `HasDerivAt` rules and compare; the
only non-ring step is `π * π⁻¹ = 1` (and `√(4 π t) ^ 2 = 4 π t`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_443188.main := by
  refine ⟨?_, ?_⟩
  · intro t ht
    show ∫ x : ℝ, (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (4 * t)) = 1
    rw [MeasureTheory.integral_const_mul]
    have hfun : (fun x : ℝ => Real.exp (-x ^ 2 / (4 * t))) =
        fun x => Real.exp (-(1 / (4 * t)) * x ^ 2) := by
      funext x
      congr 1
      ring
    rw [hfun, integral_gaussian]
    have h4 : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by
      rw [div_div_eq_mul_div, div_one]
      ring
    rw [h4, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  · intro t ht x
    have hpos : 0 < 4 * Real.pi * t := by positivity
    have hr : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr hpos
    have hr2 : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt hpos.le
    have h4t : (4 : ℝ) * t ≠ 0 := by positivity
    show deriv (fun s => (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-x ^ 2 / (4 * s))) t =
      deriv (fun y => deriv (fun z => (Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-z ^ 2 / (4 * t))) y) x
    have hsq : HasDerivAt (fun s : ℝ => Real.sqrt (4 * Real.pi * s)) _ t :=
      ((hasDerivAt_id' (x := t)).const_mul (4 * Real.pi)).sqrt hpos.ne'
    have hinv : HasDerivAt (fun s : ℝ => (Real.sqrt (4 * Real.pi * s))⁻¹) _ t :=
      hsq.inv hr.ne'
    have hq : HasDerivAt (fun s : ℝ => -x ^ 2 / (4 * s)) _ t :=
      (hasDerivAt_const t (-x ^ 2)).fun_div ((hasDerivAt_id' (x := t)).const_mul 4) h4t
    have hT : HasDerivAt (fun s => (Real.sqrt (4 * Real.pi * s))⁻¹ *
        Real.exp (-x ^ 2 / (4 * s))) _ t := hinv.mul hq.exp
    have hE : ∀ y : ℝ, HasDerivAt (fun y : ℝ => -y ^ 2 / (4 * t)) (-(2 * y) / (4 * t)) y := by
      intro y
      have h := ((hasDerivAt_pow 2 y).neg).div_const (4 * t)
      exact h.congr_deriv (by norm_num)
    have hG1 : ∀ y : ℝ, HasDerivAt (fun z => (Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-z ^ 2 / (4 * t)))
        ((Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.exp (-y ^ 2 / (4 * t)) * (-(2 * y) / (4 * t))))
        y := fun y => ((hE y).exp).const_mul _
    have hd1 : (fun y => deriv (fun z => (Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-z ^ 2 / (4 * t))) y) = fun y => (Real.sqrt (4 * Real.pi * t))⁻¹ *
          (Real.exp (-y ^ 2 / (4 * t)) * (-(2 * y) / (4 * t))) :=
      funext fun y => (hG1 y).deriv
    have hL : HasDerivAt (fun y : ℝ => -(2 * y) / (4 * t)) _ x :=
      (((hasDerivAt_id' (x := x)).const_mul 2).neg).div_const (4 * t)
    have hG2 : HasDerivAt (fun y => (Real.sqrt (4 * Real.pi * t))⁻¹ *
        (Real.exp (-y ^ 2 / (4 * t)) * (-(2 * y) / (4 * t)))) _ x :=
      (((hE x).exp).mul hL).const_mul _
    rw [hT.deriv, hd1, hG2.deriv, hr2]
    linear_combination (-(Real.exp (-x ^ 2 / (4 * t)) * (Real.sqrt (4 * Real.pi * t))⁻¹ *
      t⁻¹ / 2)) * mul_inv_cancel₀ Real.pi_ne_zero
