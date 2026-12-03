import OMAStatements.S_mo_55954
import Mathlib

/-!
This is the Gelfand transform of Mathlib: for a commutative unital C⋆-algebra it is a
star-algebra isomorphism onto the continuous functions on the character space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_55954.main := by
  intro A _
  exact ⟨gelfandStarTransform A⟩
