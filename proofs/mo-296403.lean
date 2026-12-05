import OMAStatements.S_mo_296403
import Mathlib

/-!
Since |1-c| + |c| ≥ 1, the weighted sum p|1-c| + (1-p)|c| is at least the smaller weight.
The constant 0 attains p and the constant 1 attains 1-p.
-/

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p hp0 hp1
  refine ⟨fun c => ?_, ?_⟩
  · have h1 : (0:ℝ) ≤ |1 - c| + |c| - 1 := by linarith [le_abs_self (1 - c), le_abs_self c]
    rcases le_total p (1 - p) with h | h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (abs_nonneg c), mul_nonneg hp0 h1]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (abs_nonneg (1 - c)), mul_nonneg (sub_nonneg.2 hp1) h1]
  · rcases le_total p (1 - p) with h | h
    · exact ⟨0, by rw [min_eq_left h]; simp⟩
    · exact ⟨1, by rw [min_eq_right h]; simp⟩
