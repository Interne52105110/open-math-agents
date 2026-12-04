import OMAStatements.S_mo_355868
import Mathlib

/-! A triangle and a quadrilateral: every vertex of a polygon lies on exactly two edges, and a
combinatorial equivalence would be a bijection between `Fin 3` and `Fin 4`. -/

theorem OMA.solution : type_of% @OMA.S_mo_355868.main := by
  refine ⟨⟨3, le_refl 3⟩, ⟨4, by norm_num⟩, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_355868.twoSegments OMA.S_mo_355868.incident
    decide
  · unfold OMA.S_mo_355868.twoSegments OMA.S_mo_355868.incident
    decide
  · rintro ⟨ve, _, _⟩
    have h := Fintype.card_congr ve
    simp at h
