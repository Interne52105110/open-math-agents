import OMAStatements.S_mo_83403
import Mathlib

/-!
Flatness implies torsion freeness, and over a Dedekind domain
the converse holds. Injectivity gives torsion freeness for the algebra.
-/

theorem OMA.solution : type_of% @OMA.S_mo_83403.main := by
  constructor
  · intro R M _ _ _ _ _
    exact ⟨fun _ => inferInstance, fun _ => inferInstance⟩
  · intro R S _ _ _ _ _ _ h
    have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr h
    infer_instance
