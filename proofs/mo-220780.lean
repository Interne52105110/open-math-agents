import OMAStatements.S_mo_220780
import Mathlib

/-!
Use the equalizer of the two maps between the products of objects and arrows.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220780.main := by
  intro D _ _ _
  exact CategoryTheory.Limits.has_limits_of_hasEqualizers_and_products
