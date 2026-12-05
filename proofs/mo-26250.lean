import OMAStatements.S_mo_26250
import Mathlib

/-!
The first identity follows by rewriting with h and inv_inv. For the second, apply φ
to h: in the commutative group A the conjugate φ t * φ a * (φ t)⁻¹ equals φ a, so
φ a = (φ a)⁻¹ and φ (a^2) = φ a * (φ a)⁻¹ = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_26250.main := by
  intro G A _ _ a t φ h
  refine ⟨?_, ?_⟩
  · rw [h, inv_inv, sq]
  · have h2 := congrArg φ h
    rw [map_mul, map_mul, map_inv, map_inv] at h2
    have h3 : φ a = (φ a)⁻¹ := by rw [← h2, mul_comm (φ t), mul_inv_cancel_right]
    rw [map_pow, sq]
    nth_rewrite 2 [h3]
    exact mul_inv_cancel _
