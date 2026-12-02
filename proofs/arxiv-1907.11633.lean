import OMAStatements.S_arxiv_1907_11633
import Mathlib

/-!
The set {y | ε y < |x|} is Iio (|x|/ε), so the integral is over Ioo 0 T with T = |x|/ε, i.e. an
interval integral from 0 to T. The integrand has antiderivative -(1/x) (1 + y²)⁻¹, so the
integral equals (1/x) T²/(1 + T²) = x/(ε² + x²).
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_11633.main := by
  intro ε x hε hx
  have hε' : ε ≠ 0 := hε.ne'
  have hT : 0 < |x| / ε := div_pos (abs_pos.mpr hx) hε
  have hset : {y : ℝ | |x| > ε * y} = Iio (|x| / ε) := by
    ext y
    show ε * y < |x| ↔ y < |x| / ε
    rw [lt_div_iff₀ hε, mul_comm]
  have hderiv : ∀ y ∈ uIcc 0 (|x| / ε),
      HasDerivAt (fun y : ℝ => -(1 / x) * (1 + y ^ 2)⁻¹) ((1 / x) * (2 * y / (1 + y ^ 2) ^ 2)) y := by
    intro y _
    have h1 : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
    refine ((((hasDerivAt_pow 2 y).const_add 1).inv h1).const_mul (-(1 / x))).congr_deriv ?_
    rw [show ((2 : ℕ) : ℝ) * y ^ (2 - 1) = 2 * y by norm_num]
    ring
  have hint : IntervalIntegrable (fun y : ℝ => (1 / x) * (2 * y / (1 + y ^ 2) ^ 2)) volume 0
      (|x| / ε) :=
    (continuous_const.mul ((continuous_const.mul continuous_id).div (by fun_prop)
      (fun y => by positivity))).intervalIntegrable _ _
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hset, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le, key]
  congr 1
  rw [div_pow, sq_abs]
  have hs : ε ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring
