import OMAStatements.S_mo_262506
import Mathlib

/-!
A subgroup normalizes itself. The membership condition unfolds to conjugation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262506.main := by
  intro G _ H
  exact ⟨H.le_normalizer, fun _ => Iff.rfl⟩
