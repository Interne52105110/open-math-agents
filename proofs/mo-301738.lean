import OMAStatements.S_mo_301738
import Mathlib

/-!
Intermediate value theorem: 0 lies in [f a, f b], and the image of [a, b] under a function
continuous on it contains [f a, f b] (`intermediate_value_Icc`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_301738.main := by
  intro f a b hab hf ha hb
  exact intermediate_value_Icc hab hf ⟨ha, hb⟩
