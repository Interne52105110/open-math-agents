import OMAStatements.S_mo_337392
import Mathlib

/-!
This is the compactness theorem of first-order logic, already in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337392.main := by
  intro L T
  exact FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable
