import OMAStatements.S_mo_199774
import Mathlib

/-!
Test each identity on pure tensors, where reindexing precomposes with the inverse.
-/

open OMA.S_mo_199774 in
theorem OMA.solution : type_of% @OMA.S_mo_199774.main := by
  intro R V _ _ _ N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact PiTensorProduct.map_id
  · intro g₁ g₂
    exact PiTensorProduct.map_comp (fun _ : Fin N => g₁) (fun _ => g₂)
  · apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp [permAction]
    rfl
  · intro σ τ
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp [permAction]
    rfl
  · intro g σ
    exact PiTensorProduct.map_comp_reindex_eq (fun _ : Fin N => g) σ
