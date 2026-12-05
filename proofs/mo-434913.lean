import OMAStatements.S_mo_434913
import Mathlib

/-!
This is Zorn's lemma for partial orders, available in Mathlib as `zorn_le`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_434913.main := by
  intro α _ h
  exact zorn_le h
