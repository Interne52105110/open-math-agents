import OMAStatements.S_mo_103275
import Mathlib

/-!
At `t = 0` the integral over the empty interval vanishes. For `t > 0` the exponential factor is
positive and the integral of the positive continuous function `exp (-w s + s / 2)` over `[0, t]`
is positive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_103275.main := by
  intro w hw
  constructor
  · simp [OMA.S_mo_103275.solution]
  · intro t ht
    unfold OMA.S_mo_103275.solution
    have hc : Continuous fun s : ℝ => Real.exp (-w s + s / 2) := by fun_prop
    exact mul_pos (Real.exp_pos _)
      (intervalIntegral.intervalIntegral_pos_of_pos (hc.intervalIntegrable 0 t)
        (fun s => Real.exp_pos _) ht)
