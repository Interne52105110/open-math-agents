import OMAStatements.S_mo_278893
import Mathlib

/-!
The metrics `|x - y|` and `min |x - y| 1` are uniformly equivalent, and `x ↦ x / 2` halves the
first one. For `x = 2`, `y = 0` both truncated distances equal `1`, so no constant `c < 1` works
for the truncated metric.
-/

theorem OMA.solution : type_of% @OMA.S_mo_278893.main := by
  refine ⟨fun x y => |x - y|, fun x y => min |x - y| 1, fun x => x / 2, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro ε hε
    refine ⟨⟨ε, hε, fun x y h => ?_⟩, ⟨min ε 1, lt_min hε one_pos, fun x y h => ?_⟩⟩
    · exact lt_of_le_of_lt (min_le_left _ _) h
    · rcases min_lt_iff.mp h with h1 | h1
      · exact lt_of_lt_of_le h1 (min_le_left _ _)
      · exact absurd (lt_of_lt_of_le h1 (min_le_right _ _)) (lt_irrefl 1)
  · intro x y
    show |x / 2 - y / 2| = 1 / 2 * |x - y|
    rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    ring
  · rintro ⟨c, _, hc1, h⟩
    have h1 : min |(2 : ℝ) / 2 - 0 / 2| 1 ≤ c * min |(2 : ℝ) - 0| 1 := h 2 0
    have e1 : min |(2 : ℝ) / 2 - 0 / 2| 1 = 1 := by
      rw [show (2 : ℝ) / 2 - 0 / 2 = 1 by norm_num, abs_one, min_self]
    have e2 : min |(2 : ℝ) - 0| 1 = 1 := by
      rw [sub_zero, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      exact min_eq_right (by norm_num)
    rw [e1, e2] at h1
    linarith
