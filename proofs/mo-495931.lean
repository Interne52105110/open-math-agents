import OMAStatements.S_mo_495931
import Mathlib

/-!
Continuous homomorphisms preserve the identity component. Apply this to conjugation and both directions of the automorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_495931.main := by
  intro G _ _ _
  have aux (f : G ≃* G) (hf : Continuous f) :
      f '' connectedComponent (1 : G) ⊆ connectedComponent (1 : G) := by
    simpa only [map_one] using hf.image_connectedComponent_subset 1
  refine ⟨⟨?_⟩, isClosed_connectedComponent, ?_⟩
  · intro x hx g
    apply aux (MulAut.conj g) (by change Continuous (fun x : G => g * x * g⁻¹); fun_prop)
    exact ⟨x, hx, rfl⟩
  · intro f hf hi
    refine Set.Subset.antisymm (aux f hf) ?_
    intro x hx
    exact ⟨f.symm x, aux f.symm hi ⟨x, hx, rfl⟩, f.apply_symm_apply x⟩
