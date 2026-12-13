import OMAStatements.S_mo_322844
import Mathlib

/-!
Reindex the finite sum by left and right translations, then by inversion for the adjoint.
-/

open OMA.S_mo_322844 in
theorem OMA.solution : type_of% @OMA.S_mo_322844.main := by
  intro H _ Γ _ f
  constructor
  · intro a b x y
    unfold automorphicKernel
    apply Fintype.sum_equiv ((Equiv.mulLeft a⁻¹).trans (Equiv.mulRight b))
    intro g
    simp [mul_assoc]
  · intro hf x y
    unfold automorphicKernel
    rw [star_sum]
    apply Fintype.sum_equiv (Equiv.inv Γ)
    intro g
    rw [← hf]
    simp [mul_assoc]
