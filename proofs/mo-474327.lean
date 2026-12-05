import OMAStatements.S_mo_474327
import Mathlib

/-!
The Lucas-Lehmer sequence starts `4, 14, 194`, and the numbers `7` and `31` are prime: all five
claims are checked by direct computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_474327.main := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
