import OMAStatements.S_mo_451015
import Mathlib

/-!
If the midpoint `z = (x + y) / 2` had norm `1`, then `‖x + y‖ = 2`, and the parallelogram law
`‖x + y‖² + ‖x - y‖² = 2 (‖x‖² + ‖y‖²) = 4` would give `‖x - y‖ = 0`, that is `x = y`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_451015.main := by
  intro d x y hxy
  rintro ⟨z, hz⟩
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hy : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hzn : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have hne : x.val - y.val ≠ 0 := sub_ne_zero.mpr fun h => hxy (Subtype.ext h)
  have hpos : 0 < ‖x.val - y.val‖ := norm_pos_iff.mpr hne
  have hpar := parallelogram_law_with_norm ℝ x.val y.val
  have h2 : ‖x.val + y.val‖ = 2 := by
    have h3 : ‖z.val‖ = ‖(1 / 2 : ℝ) • (x.val + y.val)‖ := by rw [hz]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hzn] at h3
    linarith
  rw [hx, hy, h2] at hpar
  linarith [mul_pos hpos hpos]
