import OMAStatements.S_mo_82972
import Mathlib

/-!
Cardinals carry a linear order, so totality gives the comparison.
-/

theorem OMA.solution : type_of% @OMA.S_mo_82972.main := by
  exact fun a b => le_total a b
