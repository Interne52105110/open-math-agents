import OMAStatements.S_mo_387119
import Mathlib

/-!
Take F z = exp (-z^2): entire and never zero. On the line z = x + t i its norm is exp (t^2 - x^2).
For n = 0 the factor n^x vanishes for x > 0; for n ≥ 1 the product is
exp (t^2 - x^2 + x log n), whose exponent tends to -∞.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_387119.main := by
  have hre : ∀ x t : ℝ, (-((x:ℂ) + t * Complex.I) ^ 2).re = t ^ 2 - x ^ 2 := by
    intro x t
    simp only [Complex.neg_re, sq, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
    ring
  refine ⟨fun z => Complex.exp (-z ^ 2), by fun_prop, ?_, ?_⟩
  · intro t n
    show Tendsto (fun x : ℝ => ‖Complex.exp (-((x:ℂ) + t * Complex.I) ^ 2)‖ * (n:ℝ) ^ x)
      atTop (𝓝 0)
    have hnorm : ∀ x : ℝ, ‖Complex.exp (-((x:ℂ) + t * Complex.I) ^ 2)‖ = Real.exp (t ^ 2 - x ^ 2) := by
      intro x
      rw [Complex.norm_exp, hre]
    simp only [hnorm]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Nat.cast_zero, Real.zero_rpow hx.ne', mul_zero]
    · have hL : 0 < (n:ℝ) := by exact_mod_cast hn
      have e : ∀ x : ℝ, Real.exp (t ^ 2 - x ^ 2) * (n:ℝ) ^ x
          = Real.exp (t ^ 2 + (-x ^ 2 + x * Real.log n)) := by
        intro x
        rw [Real.rpow_def_of_pos hL, ← Real.exp_add]
        congr 1
        ring
      simp only [e]
      refine Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _
        (tendsto_atBot_mono' _ ?_ tendsto_neg_atTop_atBot))
      filter_upwards [eventually_ge_atTop (|Real.log n| + 1)] with x hx
      show -x ^ 2 + x * Real.log n ≤ -x
      nlinarith [mul_nonneg (by linarith [abs_nonneg (Real.log n)] : (0:ℝ) ≤ x)
        (by linarith [le_abs_self (Real.log n)] : (0:ℝ) ≤ x - Real.log n - 1)]
  · intro σ
    exact ⟨(σ + 1 : ℝ), by simp, Complex.exp_ne_zero _⟩
