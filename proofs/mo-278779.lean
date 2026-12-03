import OMAStatements.S_mo_278779
import Mathlib

/-!
The first part is the hypothesis at `t = a`. For the second part, in the plane with the maximum
norm take `x = (1, 2)` and `y = (1 / a, 0)`: then `x - a • y = (0, 2)` and `x + a • y = (2, 2)`
both have norm `2`, while at `t = 2 * a` the two vectors `(-1, 2)` and `(3, 2)` have norms `2`
and `3`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_278779.main := by
  refine ⟨fun E _ _ x y a h => h a,
    fun a ha => ⟨((1 : ℝ), (2 : ℝ)), (a⁻¹, (0 : ℝ)), ?_, ?_⟩⟩
  · simp only [Prod.norm_def, Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul,
      mul_inv_cancel₀ ha, mul_zero, Real.norm_eq_abs]
    norm_num [max_def]
  · intro h
    have h2 := h (2 * a)
    simp only [Prod.norm_def, Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul,
      mul_assoc, mul_inv_cancel₀ ha, mul_zero, Real.norm_eq_abs] at h2
    norm_num [max_def] at h2
