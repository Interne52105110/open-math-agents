import OMAStatements.S_mo_74500
import Mathlib

/-!
Restriction of scalars preserves the underlying functions.
Check the equality of submodules on elements.
-/

theorem OMA.solution : type_of% @OMA.S_mo_74500.main := by
  intro A B M₁ M₂ M₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ α β
  refine ⟨?_, fun h => h, fun h => h⟩
  intro h
  ext x
  change x ∈ LinearMap.range α ↔ x ∈ LinearMap.ker β
  rw [h]
