import OMAStatements.S_mo_268533
import Mathlib

/-!
Compute each permutation on the three sheets.
The last two transformed colors coincide, forcing a collision.
-/

open OMA.S_mo_268533 in
theorem OMA.solution : type_of% @OMA.S_mo_268533.main := by
  refine ⟨?_, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro i
    cases i <;> exact ⟨rfl, rfl⟩
  · apply Prod.ext
    · funext i
      cases i <;> rfl
    apply Prod.ext <;> funext i <;> cases i <;> rfl
  · rintro ⟨f, inj, _, hq, hp⟩
    have e : f Sheet.a = f Sheet.b := (hq Sheet.a).trans (hp Sheet.a).symm
    cases inj _ _ e
