import OMAStatements.S_mo_134131
import Mathlib

/-!
Take `t = y / (1 + x)`, so `y = t (1 + x)`. The circle equation becomes `(1 + x) (t² (1 + x) - (1 - x)) = 0`, hence `t² (1 + x) = 1 - x`, which gives both formulas.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134131.main := by
  intro x y h hx
  have h1 : 1 + x ≠ 0 := fun h0 => hx (by linarith)
  obtain ⟨t, ht⟩ : ∃ t, y = t * (1 + x) := ⟨y / (1 + x), (div_mul_cancel₀ y h1).symm⟩
  have h2 : t ^ 2 * (1 + x) = 1 - x := by
    have h3 : (1 + x) * (t ^ 2 * (1 + x) - (1 - x)) = 0 := by
      rw [ht] at h
      linear_combination h
    rcases mul_eq_zero.1 h3 with h0 | h0
    · exact absurd h0 h1
    · linarith
  have hd : (1 : ℚ) + t ^ 2 ≠ 0 := by positivity
  refine ⟨t, ?_, ?_⟩
  · rw [eq_div_iff hd]
    linear_combination h2
  · rw [eq_div_iff hd, ht]
    linear_combination t * h2
