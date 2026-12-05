import OMAStatements.S_mo_283646
import Mathlib

/-!
For f(t,x) = x^2 - t: the time derivative is -1 and the second space derivative is 2,
so -1 + 2/2 = 0 and -1 - 2/2 = -2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_283646.main := by
  intro t x
  have h1 : deriv (fun s : ℝ => x ^ 2 - s) t = -1 := by simp
  have h2 : deriv (fun y : ℝ => y ^ 2 - t) = fun y => 2 * y := by
    funext y
    simp
  have h3 : deriv (fun y : ℝ => 2 * y) x = 2 := by simp
  rw [h1, h2, h3]
  constructor <;> norm_num
