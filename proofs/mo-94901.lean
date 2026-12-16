import OMAStatements.S_mo_94901
import Mathlib

/-!
Dividing the first block by the nonzero coordinate recovers every generator.
The other ratios already belong to the original subfield.
-/

open OMA.S_mo_94901 in
theorem OMA.solution : type_of% @OMA.S_mo_94901.main := by
  intro K _ k n m x a t ha f
  have hx (i : Fin n) : f (some (.inl i)) / f none = x i := by
    change a.val * x i / a.val = x i
    exact (mul_div_cancel_left₀ _ ha)
  refine ⟨ha, hx, le_antisymm ?_ ?_⟩
  · apply Subfield.closure_le.mpr
    rintro y (hy | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hy)
    cases i with
    | inl i =>
      change f (some (.inl i)) / f none ∈ chartField k x
      rw [hx]
      exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
    | inr j => exact (chartField k x).div_mem (t j).property a.property
  · apply Subfield.closure_le.mpr
    rintro y (hy | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hy)
    · exact Subfield.subset_closure (Or.inr ⟨.inl i, hx i⟩)
