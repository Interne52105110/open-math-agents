import OMAStatements.S_mo_375533
import Mathlib

/-!
Unfold stabilizer membership and use the subgroup identity law.
-/

theorem OMA.solution : type_of% @OMA.S_mo_375533.main := by
  intro G _ α _ x g
  exact ⟨Iff.rfl, (MulAction.stabilizer G x).one_mem⟩
