import OMAStatements.S_mo_209900
import Mathlib

/-!
If the derivatives converged uniformly near 0, the uniform-limit derivative theorem
would make the pointwise limit |x| differentiable at 0, which it is not.
-/

theorem OMA.solution : type_of% @OMA.S_mo_209900.main := by
  intro F D g hD hF hU
  have h : HasDerivAt (fun y : ℝ => |y|) (g 0) 0 :=
    hasDerivAt_of_tendstoUniformlyOnFilter hU
      (Filter.Eventually.of_forall fun n => hD n.1 n.2)
      (Filter.Eventually.of_forall fun y => hF y)
  exact not_differentiableAt_abs_zero h.differentiableAt
