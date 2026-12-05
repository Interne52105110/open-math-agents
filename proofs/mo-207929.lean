import OMAStatements.S_mo_207929
import Mathlib

/-!
All counts are finite computations in `ZMod 5`, checked by `decide`; the last equality is
`|1/3 - 1| = 2/3`, checked by `norm_num`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_207929.main := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [abs_of_neg]
