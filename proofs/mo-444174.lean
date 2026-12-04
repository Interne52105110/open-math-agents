import OMAStatements.S_mo_444174
import Mathlib

/-!
The statement is false (the sign is wrong): for `f x = x` on `[0, 1]` the integral of `-f'` is
`-1`, while `f 1 - f 0 = 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444174.main) := by
  intro h
  have h1 := h 0 1 zero_lt_one (fun x => x) contDiff_id
  have h2 : (fun x : ℝ => -deriv (fun x : ℝ => x) x) = fun _ => (-1 : ℝ) := by
    funext x
    rw [deriv_id'']
  rw [h2, intervalIntegral.integral_const] at h1
  norm_num at h1
