import OMAStatements.S_mo_332584
import Mathlib

/-!
The Jacobian determinant of y ↦ y ^ 2 at x is 2 * x, so h agrees with 2 * |x| off 0.
By continuity and density of the complement of 0, h = fun x => 2 * |x| everywhere.
Smoothness of h would make |.| differentiable at 0, which is false.
-/

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_332584.main := by
  rintro ⟨h, hh, hx⟩
  have hdet : ∀ x : ℝ, (fderiv ℝ (fun y : ℝ => y ^ 2) x).toLinearMap.det = 2 * x := by
    intro x
    rw [LinearMap.det_ring, ContinuousLinearMap.coe_coe, fderiv_apply_one_eq_deriv,
      deriv_pow_field]
    norm_num
  have heq : h = fun x => 2 * |x| := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hh.continuous (by fun_prop) ?_
    intro x hx'
    have hx0 : x ≠ 0 := hx'
    show h x = 2 * |x|
    rw [hx x (by rw [hdet]; exact mul_ne_zero two_ne_zero hx0), hdet, abs_mul, abs_two, mul_one]
  have hd : DifferentiableAt ℝ (fun x : ℝ => 2 * |x|) 0 := heq ▸ hh.differentiable (by simp) 0
  apply not_differentiableAt_abs_zero
  have h2 := hd.const_mul (1 / 2 : ℝ)
  have hf : (fun y : ℝ => 1 / 2 * (2 * |y|)) = abs := by
    funext y
    ring
  rw [hf] at h2
  exact h2
