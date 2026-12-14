import OMAStatements.S_mo_434583
import Mathlib

/-!
Apply Dirichlet nonvanishing at one to the nontrivial character.
-/

theorem OMA.solution : type_of% @OMA.S_mo_434583.main := by
  intro N _ χ h
  exact DirichletCharacter.LFunction_apply_one_ne_zero h
