import OMAStatements.S_mo_135493
import Mathlib

/-!
Transport both factors to the base ring and use the left unit equivalence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_135493.main := by
  rintro R M N _ _ _ _ _ ⟨e⟩ ⟨f⟩
  exact ⟨(TensorProduct.congr e f).trans (TensorProduct.lid R R)⟩
