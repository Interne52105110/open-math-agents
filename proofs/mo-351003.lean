import OMAStatements.S_mo_351003
import Mathlib

/-!
Use the free algebra adjunction and preservation of limits by the forgetful functor.
-/

theorem OMA.solution : type_of% @OMA.S_mo_351003.main := by
  intro C _ T
  exact ⟨⟨T.adj⟩, inferInstance⟩
