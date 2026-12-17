import OMAStatements.S_mo_217558
import Mathlib

/-!
Composition preserves both compatibility equations. Test the converse on the identity family.
-/

open OMA.S_mo_217558 in
theorem OMA.solution : type_of% @OMA.S_mo_217558.main := by
  intro T B C u
  refine ⟨⟨?_, ?_⟩, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · intro hu A c hc
    constructor
    · intro i x y
      unfold alternate
      rw [hc.1, hu.1]
    · intro k i j e x
      unfold alternate
      rw [hc.2, hu.2]
  · intro h
    exact h B (fun _ x => x) ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
