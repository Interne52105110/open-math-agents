import OMAStatements.S_mo_427353
import Mathlib

/-!
This is Freyd's theorem, which Mathlib provides as an instance: a small category with all small
products is thin, that is, every hom-set has at most one element.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_427353.main := by
  intro C _ _ X Y
  exact (inferInstance : Quiver.IsThin C) X Y
