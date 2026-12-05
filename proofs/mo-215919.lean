import OMAStatements.S_mo_215919
import Mathlib

/-!
Direct computation: 0! = 1! = 1, 2! = 2, 3! = 6 = 1 mod 5, 4! = 24 = 4 mod 5,
so 0 < a! mod 5 < 2 holds exactly for a = 0, 1, 3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_215919.main := by
  refine ⟨by norm_num, fun a ha => ?_⟩
  interval_cases a <;> decide
