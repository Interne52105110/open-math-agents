import OMAStatements.S_mo_233891
import Mathlib

/-!
Existence: `AlgebraicClosure K`. Uniqueness: `IsAlgClosure.equiv`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_233891.main := by
  refine ⟨fun K _ => ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance⟩, ?_⟩
  intro K L₁ L₂ _ _ _ _ _ _ _
  exact ⟨IsAlgClosure.equiv K L₁ L₂⟩
