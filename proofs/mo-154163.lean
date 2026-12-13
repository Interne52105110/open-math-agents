import OMAStatements.S_mo_154163
import Mathlib

/-!
Differentiate the quadratic energy using symmetry and integrate the
cross term. Nonpositivity controls the endpoint, and the square of the
difference of the two square roots gives the last bound.
-/

open scoped RealInnerProductSpace in
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_154163.main := by
  intro H _ _ A v f T hT hs hn hv hd h₀ he
  let D := fun t => ‖deriv v t‖ ^ 2
  let B := fun t => ‖A (v t)‖ ^ 2
  let C := fun t => ⟪A (v t), deriv v t⟫ + ⟪A (deriv v t), v t⟫
  have iD : IntervalIntegrable D volume 0 T := (hd.norm.pow 2).intervalIntegrable _ _
  have iB : IntervalIntegrable B volume 0 T :=
    ((A.continuous.comp hv.continuous).norm.pow 2).intervalIntegrable _ _
  have iC : IntervalIntegrable C volume 0 T :=
    (((A.continuous.comp hv.continuous).inner hd).add
      ((A.continuous.comp hd).inner hv.continuous)).intervalIntegrable _ _
  have hc : (∫ t in (0 : ℝ)..T, C t) = ⟪A (v T), v T⟫ := by
    have hu (x : ℝ) : HasDerivAt (fun t => ⟪A (v t), v t⟫) (C x) x :=
      (A.hasFDerivAt.comp_hasDerivAt x (hv x).hasDerivAt).inner ℝ (hv x).hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hu t) iC, h₀,
      map_zero, inner_zero_left, sub_zero]
  have eq : (∫ t in (0 : ℝ)..T, D t) + (∫ t in (0 : ℝ)..T, B t) +
      ⟪-A (v T), v T⟫ = ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
    have e : (fun t => ‖f t‖ ^ 2) = fun t => D t + B t - C t := by
      funext t
      have hf : f t = deriv v t - A (v t) := by rw [he]; abel
      rw [hf, norm_sub_sq_real]
      unfold D B C
      rw [hs (deriv v t), real_inner_comm (A (v t))]
      ring
    rw [e, intervalIntegral.integral_sub (iD.add iB) iC, intervalIntegral.integral_add iD iB,
      hc, inner_neg_left, sub_eq_add_neg]
  refine ⟨eq, ?_⟩
  have posD : 0 ≤ ∫ t in (0 : ℝ)..T, D t :=
    intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
  have posB : 0 ≤ ∫ t in (0 : ℝ)..T, B t :=
    intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
  have aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x + y ≤ z) :
      Real.sqrt x + Real.sqrt y ≤ Real.sqrt 2 * Real.sqrt z := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by linarith : 0 ≤ z)]
    nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy]
  apply aux _ _ _ posD posB
  rw [← eq, inner_neg_left]
  exact le_add_of_nonneg_right (neg_nonneg.mpr (hn _))
