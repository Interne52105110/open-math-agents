import OMAStatements.S_mo_236113
import Mathlib

/-!
All three facts are in Mathlib: algebraically closed fields are infinite, every polynomial
splits (the definition), and `IsAlgClosed.exists_root`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236113.main := by
  intro K _ _
  exact ⟨inferInstance, IsAlgClosed.splits, fun p hp => IsAlgClosed.exists_root p hp⟩
