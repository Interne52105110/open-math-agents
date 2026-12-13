import OMAStatements.S_mo_347668
import Mathlib

/-!
Transpose the family of linear forms by pointwise evaluation.
The angular momentum identities are polynomial identities in coordinates.
-/

open OMA.S_mo_347668 in
theorem OMA.solution : type_of% @OMA.S_mo_347668.main := by
  constructor
  · intro V M _ _
    exact ⟨{
      toFun := fun f => LinearMap.pi f
      invFun := fun g m => (LinearMap.proj m).comp g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }⟩
  · intro u v q p a b
    refine ⟨?_, ⟨rfl, ?_⟩, ?_⟩
    · simp [angMomComoment, angMomGradQ, angMomGradP, dot, cross]
      ring
    · funext i
      fin_cases i <;> simp [angMomGradQ, cross] <;> ring
    · simp [poissonBracket, angMomComoment, angMomGradQ, angMomGradP, dot, cross]
      ring
