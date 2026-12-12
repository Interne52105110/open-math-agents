import OMAStatements.S_mo_315407
import Mathlib

/-!
Use the inverse of the universal lifting equivalence.
On generators both naturality identities reduce to composition.
-/

open OMA.S_mo_315407 in
theorem OMA.solution : type_of% @OMA.S_mo_315407.main := by
  intro k _
  refine ⟨fun {_ _} [_] [_] [_] [_] => SymmetricAlgebra.lift.symm, ?_, ?_⟩
  · intro M A B _ _ _ _ _ _ f ψ
    rfl
  · intro M M' A _ _ _ _ _ _ f g
    apply LinearMap.ext
    intro x
    change f (symMap g (SymmetricAlgebra.ι k M' x)) = f (SymmetricAlgebra.ι k M (g x))
    rw [symMap, SymmetricAlgebra.lift_ι_apply]
    rfl
