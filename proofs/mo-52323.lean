import OMAStatements.S_mo_52323
import Mathlib

/-!
Swap the first two nodes in both exceptional coincidences.
The remaining identity is the general transpose formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_52323.main := by
  exact ⟨by decide, by decide, ⟨Equiv.swap 0 1, by decide⟩,
    ⟨Equiv.swap 0 1, by decide⟩, CartanMatrix.B_transpose⟩
