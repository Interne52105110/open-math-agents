import OMAStatements.S_mo_434864
import Mathlib

/-!
Nontriviality alone suffices for Dirichlet nonvanishing at one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_434864.main := by
  intro N _ χ _ h
  exact DirichletCharacter.LFunction_apply_one_ne_zero h
