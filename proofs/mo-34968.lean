import OMAStatements.S_mo_34968
import Mathlib

/-!
By the parallelogram law `‖x - y‖ ^ 2 ≤ 2 (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ 4`. Equality for `x = 1`,
`y = -1` on the real line.
-/

theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  refine ⟨fun E _ _ x y h => ?_, ⟨1, -1, ?_, ?_⟩⟩
  · have hpar := parallelogram_law_with_norm ℝ x y
    have h2 : 0 ≤ ‖x - y‖ := norm_nonneg _
    have h1 : ‖x - y‖ ^ 2 ≤ 4 := by nlinarith [mul_self_nonneg ‖x + y‖]
    nlinarith
  · norm_num
  · norm_num
