import OMAStatements.S_mo_499265
import Mathlib

/-!
Both properties are inherited from adic completeness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_499265.main := by
  intro R _ I h
  exact ⟨inferInstance, inferInstance⟩
