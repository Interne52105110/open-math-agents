import OMAStatements.S_mo_208887
import Mathlib

/-!
The zero play follows the constant zero strategy for either player.
Membership in the payoff set determines which player witnesses determinacy.
-/

open OMA.S_mo_208887 in
theorem OMA.solution : type_of% @OMA.S_mo_208887.main := by
  intro _ A
  by_cases h : (fun _ : ℕ => 0) ∈ A
  · exact Or.inl ⟨fun _ => 0, fun _ => 0, h, fun _ => rfl⟩
  · exact Or.inr ⟨fun _ => 0, fun _ => 0, h, fun _ => rfl⟩
