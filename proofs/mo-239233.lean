import OMAStatements.S_mo_239233
import Mathlib

/-!
The real part is a ring identity using r^2 = 5; the ZMod 2 parts are finite checks done by `decide`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239233.main := by
  refine ⟨fun r hr => ⟨by linear_combination hr / 4, by ring⟩, by decide, by decide, by decide⟩
