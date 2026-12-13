import OMAStatements.S_mo_401697
import Mathlib

/-!
The nerve is reflective and hence preserves limits. Its preservation
of finite products induces the braided structure.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_401697.main := by
  have h : PreservesLimits nerveFunctor.{0, 0} := inferInstance
  refine ⟨h, ?_⟩
  intro C
  let _ : BraidedCategory Cat.{0, 0} := .ofCartesianMonoidalCategory
  let _ : BraidedCategory SSet.{0} := .ofCartesianMonoidalCategory
  exact ⟨Functor.Braided.ofChosenFiniteProducts nerveFunctor⟩
