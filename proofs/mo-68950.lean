import OMAStatements.S_mo_68950
import Mathlib

/-!
Mathlib builds a basis indexed by a subset of `V` by extending the empty linearly independent family.
-/

theorem OMA.solution : type_of% @OMA.S_mo_68950.main :=
  fun K V _ _ _ => ⟨_, ⟨Module.Basis.ofVectorSpace K V⟩⟩
