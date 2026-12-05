import OMAStatements.S_mo_453356
import Mathlib

/-!
If a is nonzero take (c, d) = (0, a⁻¹); otherwise b is nonzero and we take (c, d) = (-b⁻¹, 0).
-/

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  intro a b h
  rcases h with ha | hb
  · refine ⟨0, a⁻¹, ?_⟩
    rw [mul_inv_cancel₀ ha]
    ring
  · refine ⟨-b⁻¹, 0, ?_⟩
    rw [mul_neg, mul_inv_cancel₀ hb]
    ring
