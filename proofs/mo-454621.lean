import OMAStatements.S_mo_454621
import Mathlib

/-!
With s = √2 we have 1 < s < 2 and s ^ 2 = 2, so t = s - 1 lies in (0, 1), and
(s - 1) * (s + 1) = s ^ 2 - 1 = 1 gives t = 1 / (2 + t). Finally 1 + t = s.
-/

theorem OMA.solution : type_of% @OMA.S_mo_454621.main := by
  intro t
  have ht : t = Real.sqrt 2 - 1 := rfl
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨by linarith, by linarith, ?_, by rw [ht]; ring⟩
  rw [ht, eq_div_iff (by linarith)]
  linear_combination hs
