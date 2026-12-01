import OMAStatements.S_mo_60164
import Mathlib

/-!
The intermediate value theorem applied to `f x - x` on `[0, 1]`, as packaged by Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_60164.main := by
  intro f hf hm
  exact exists_mem_Icc_isFixedPt_of_mapsTo hf zero_le_one hm
