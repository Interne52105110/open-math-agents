import OMAStatements.S_mo_282000
import Mathlib

/-!
A 2x2 matrix with zero determinant is an outer product: split on whether a or b vanishes.
The converse is a ring identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        exact ⟨0, 1, c, d, by ring, by ring, by ring, by ring⟩
      · have hc : c = 0 := by
          have h' : b * c = 0 := by rw [← h]; ring
          exact (mul_eq_zero.1 h').resolve_left hb
        subst hc
        exact ⟨1, d / b, 0, b, by ring, by ring, by ring, (div_mul_cancel₀ d hb).symm⟩
    · refine ⟨1, c / a, a, b, by ring, by ring, (div_mul_cancel₀ c ha).symm, ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      linear_combination h
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring
