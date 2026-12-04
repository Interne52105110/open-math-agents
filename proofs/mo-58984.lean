import OMAStatements.S_mo_58984
import Mathlib

/-!
(1) If `x = 0` then `y = 0` and `z = 0` works; otherwise `z = x⁻¹ * y` has valuation
`v x⁻¹ * v y ≤ v x⁻¹ * v x = 1`. Conversely `v (x * z) = v x * v z ≤ v x`.
(2) Ultrametric inequality with `v (x + y) = v 1 = 1`, split by trichotomy of `v x`, `v y`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_58984.main := by
  intro K Γ₀ _ _ v
  refine ⟨fun x y => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · by_cases hx : x = 0
    · subst hx
      rw [map_zero] at h
      have hy : y = 0 := (v.zero_iff).1 (le_antisymm h zero_le)
      subst hy
      exact ⟨0, by rw [map_zero]; exact zero_le, by ring⟩
    · refine ⟨x⁻¹ * y, ?_, ?_⟩
      · rw [map_mul]
        calc v x⁻¹ * v y ≤ v x⁻¹ * v x := mul_le_mul_right h _
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hx, map_one]
      · rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  · obtain ⟨z, hz, rfl⟩ := h
    rw [map_mul]
    exact mul_le_of_le_one_right' hz
  · rintro ⟨x, y⟩ hxy
    have hxy' : x + y = 1 := hxy
    have h1 : v (x + y) = 1 := by rw [hxy', map_one]
    show (v x = v y ∧ 1 ≤ v x) ∨ (v x = 1 ∧ v y ≤ 1) ∨ (v y = 1 ∧ v x ≤ 1)
    rcases lt_trichotomy (v x) (v y) with h | h | h
    · have e := v.map_add_eq_of_lt_right h
      rw [h1] at e
      exact Or.inr (Or.inr ⟨e.symm, e ▸ h.le⟩)
    · refine Or.inl ⟨h, ?_⟩
      have m := v.map_add x y
      rw [h1, ← h, max_self] at m
      exact m
    · have e := v.map_add_eq_of_lt_left h
      rw [h1] at e
      exact Or.inr (Or.inl ⟨e.symm, e ▸ h.le⟩)
