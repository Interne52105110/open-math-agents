import OMAStatements.S_mo_265604
import Mathlib

/-!
The inverse of the tensor product lifting equivalence restricts a map
to the two canonical inclusions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265604.main := by
  intro k A M _ _ _ _ _
  exact ⟨(Algebra.TensorProduct.liftEquiv (R := k) (S := k) (A := A)
    (B := Aᵐᵒᵖ) (C := Module.End k M)).symm, fun _ => rfl⟩
