import OMAStatements.S_mo_108465
import Mathlib

/-!
Both halves of the Galois correspondence are in Mathlib:
`IsGalois.fixedField_fixingSubgroup` and `IsGalois.fixingSubgroup_fixedField`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_108465.main := by
  intro K L _ _ _ _ _
  exact ⟨fun F => IsGalois.fixedField_fixingSubgroup F,
    fun H => IntermediateField.fixingSubgroup_fixedField H⟩
