import OMAStatements.S_mo_442137
import Mathlib

/-!
Both adjunctions come from Galois connections between the power-set preorders:
image is left adjoint to preimage, and preimage is left adjoint to the universal image.
`GaloisConnection.adjunction` turns each Galois connection into an adjunction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_442137.main := by
  intro A B f
  have h1 : GaloisConnection (OMA.S_mo_442137.exImage f) (OMA.S_mo_442137.substSet f) :=
    fun _ _ => Set.image_subset_iff
  have h2 : GaloisConnection (OMA.S_mo_442137.substSet f) (OMA.S_mo_442137.allImage f) :=
    fun s t => ⟨fun h b hb a ha => h (show f a ∈ s from ha ▸ hb),
      fun h a ha => h ha a rfl⟩
  exact ⟨⟨h1.adjunction⟩, ⟨h2.adjunction⟩⟩
