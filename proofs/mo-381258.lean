import OMAStatements.S_mo_381258
import Mathlib

/-!
This is the theorem of Cantor on cardinals, which is in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381258.main := by
  intro α
  exact Cardinal.cantor _
