import OMAStatements.S_mo_160467
import Mathlib

/-!
Use a vector perpendicular to a nonzero row of the two equations.
Conversely elimination kills the determinant times each coefficient.
-/

theorem OMA.solution : type_of% @OMA.S_mo_160467.main := by
  intro α β i j _ _ _ _ _
  refine ⟨by ring, ?_⟩
  constructor
  · intro h
    by_cases hi : β ^ i - 1 ≠ 0 ∨ 1 - α ^ i ≠ 0
    · exact ⟨_, _, hi, by ring, by linear_combination -h⟩
    by_cases hj : β ^ j - 1 ≠ 0 ∨ 1 - α ^ j ≠ 0
    · exact ⟨_, _, hj, by linear_combination h, by ring⟩
    push Not at hi hj
    exact ⟨1, 0, Or.inl one_ne_zero, by linear_combination -hi.2,
      by linear_combination -hj.2⟩
  · rintro ⟨a, b, ha | hb, h, k⟩
    · apply (mul_eq_zero.mp (show a * (α ^ i * β ^ j - α ^ j * β ^ i + β ^ i -
          β ^ j + α ^ j - α ^ i) = 0 by
          linear_combination (β ^ j - 1) * h - (β ^ i - 1) * k)).resolve_left ha
    · apply (mul_eq_zero.mp (show b * (α ^ i * β ^ j - α ^ j * β ^ i + β ^ i -
          β ^ j + α ^ j - α ^ i) = 0 by
          linear_combination (α ^ i - 1) * k - (α ^ j - 1) * h)).resolve_left hb
