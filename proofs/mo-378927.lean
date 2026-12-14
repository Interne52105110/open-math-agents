import OMAStatements.S_mo_378927
import Mathlib

/-!
Expand both kernels by angle subtraction and differentiate the resulting
products using the fundamental theorem of calculus. For each estimate,
integrate the square inequality for the kernel times the forcing term.
-/

open OMA.S_mo_378927 intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_378927.main := by
  intro l hl g hg
  let r := Real.sqrt l
  have hr : 0 < r := Real.sqrt_pos.2 hl
  have hsq : r ^ 2 = l := Real.sq_sqrt hl.le
  let S (x : ℝ) := Real.sin (r * x)
  let C (x : ℝ) := Real.cos (r * x)
  let P (x : ℝ) := ∫ s in (0 : ℝ)..x, C s * g s
  let Q (x : ℝ) := ∫ s in (0 : ℝ)..x, S s * g s
  have hc : Continuous C := by unfold C; fun_prop
  have hs : Continuous S := by unfold S; fun_prop
  have ft (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ) :
      HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, f s) (f t) t :=
    integral_hasDerivAt_right (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have du : duhamelU l g = fun x => 1 / r * (S x * P x - C x * Q x) := by
    funext x
    unfold duhamelU
    congr 1
    change (∫ s in (0 : ℝ)..x, Real.sin (r * (x - s)) * g s) = _
    simp_rw [mul_sub r, Real.sin_sub, sub_mul, mul_assoc]
    rw [intervalIntegral.integral_sub, integral_const_mul, integral_const_mul]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have dv : duhamelV l g = fun x => C x * P x + S x * Q x := by
    funext x
    change (∫ s in (0 : ℝ)..x, Real.cos (r * (x - s)) * g s) = _
    simp_rw [mul_sub r, Real.cos_sub, add_mul, mul_assoc]
    rw [intervalIntegral.integral_add, integral_const_mul, integral_const_mul]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have ds (x : ℝ) : HasDerivAt S (C x * r) x := (hasDerivAt_const_mul r).sin
  have dc (x : ℝ) : HasDerivAt C (-S x * r) x := (hasDerivAt_const_mul r).cos
  have dp (x : ℝ) : HasDerivAt P (C x * g x) x := ft _ (hc.mul hg) x
  have dq (x : ℝ) : HasDerivAt Q (S x * g x) x := ft _ (hs.mul hg) x
  refine ⟨by simp [duhamelU], by simp [duhamelV], ?_, ?_, ?_⟩
  · intro x
    rw [du, dv]
    apply (((ds x).mul (dp x) |>.sub ((dc x).mul (dq x))).const_mul (1 / r)).congr_deriv
    field_simp
    ring
  · intro x
    rw [du, dv]
    apply (((dc x).mul (dp x)).add ((ds x).mul (dq x))).congr_deriv
    have trig : S x ^ 2 + C x ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    rw [← hsq]
    field_simp
    linear_combination g x * trig
  intro t ht
  have bound (f : ℝ → ℝ) (hf : Continuous f) (h : ∀ s, f s ^ 2 ≤ 1) :
      (∫ s in (0 : ℝ)..t, f s * g s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, g s ^ 2 := by
    rcases ht.eq_or_lt with he | hp
    · subst t
      simp
    let a := ∫ s in (0 : ℝ)..t, f s * g s
    have H : (∫ s in (0 : ℝ)..t, (2 * t * a) * (f s * g s)) ≤
        ∫ s in (0 : ℝ)..t, t ^ 2 * g s ^ 2 + a ^ 2 := by
      apply integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro s _
      have e := mul_le_mul_of_nonneg_right (h s) (sq_nonneg (t * g s))
      nlinarith only [e, sq_nonneg (t * (f s * g s) - a)]
    rw [integral_const_mul, intervalIntegral.integral_add, integral_const_mul,
      integral_const, sub_zero, smul_eq_mul] at H
    swap
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    swap
    · exact continuous_const.intervalIntegrable _ _
    apply le_of_mul_le_mul_left _ hp
    dsimp [a] at H
    linarith only [H]
  constructor
  · have H := bound (fun s => Real.sin (r * (t - s))) (by fun_prop) (fun s => by
      nlinarith [Real.sin_sq_add_cos_sq (r * (t - s)), sq_nonneg (Real.cos (r * (t - s)))])
    unfold duhamelU
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hl.le, div_mul_eq_mul_div,
      div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right H hl.le
  · have H := bound (fun s => Real.cos (r * (t - s))) (by fun_prop) (fun s => by
      nlinarith [Real.sin_sq_add_cos_sq (r * (t - s)), sq_nonneg (Real.sin (r * (t - s)))])
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right H hl.le
