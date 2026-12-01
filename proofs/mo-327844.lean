import OMAStatements.S_mo_327844
import Mathlib

/-!
`AlgebraicClosure ℚ` is algebraically closed by construction, and two algebraic closures of `ℚ` are isomorphic
over `ℚ` (`IsAlgClosure.equiv`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_327844.main := by
  refine ⟨inferInstance, fun L M _ _ _ _ hL hM => ?_⟩
  exact ⟨@IsAlgClosure.equiv ℚ _ _ L M _ _ _ _ hM _ _ hL⟩
