import OMAStatements.S_mo_218146
import Mathlib

/-!
Use the equivalence sending a lax monoidal functor to the image of the unit.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218146.main := by
  intro C _ _
  exact ⟨CategoryTheory.Mon.equivLaxMonoidalFunctorPUnit⟩
