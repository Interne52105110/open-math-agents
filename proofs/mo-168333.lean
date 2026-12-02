import OMAStatements.S_mo_168333
import Mathlib

/-!
This is the tensor-hom adjunction for modules over the integers: a linear map out of a tensor
product is the same as a bilinear map, the correspondence sending a map `f` to the bilinear map
`(g, h) ↦ f (g ⊗ h)`. Mathlib provides it as a linear equivalence, which is in particular an
additive equivalence, and the evaluation formula holds by definition.
-/

theorem OMA.solution : type_of% @OMA.S_mo_168333.main := by
  intro G H _ _ _ _ _ _ _ _ _ _
  exact ⟨(TensorProduct.lift.equiv (RingHom.id ℤ) _ _ _).symm.toAddEquiv, fun _ _ _ => rfl⟩
