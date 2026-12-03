import OMAStatements.S_mo_364689
import Mathlib

/-!
For `c` commuting with `x`, `c * y⁻¹` commutes with `x * y` iff `c * w * c⁻¹ = y` where
`w = x⁻¹ * y⁻¹ * x * y ^ 2`. So the first finset is the set of such `c`. If it is empty both
sides are zero; otherwise, for one such `c₀`, right multiplication by `c₀⁻¹` is a bijection
onto the common centralizer of `x` and `y`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364689.main := by
  intro G _ _ x y
  have key : ∀ c : G, c * x = x * c →
      (Commute (c * y⁻¹) (x * y) ↔ c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ = y) := by
    intro c hc
    have hc' : x⁻¹ * c = c * x⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hc, mul_assoc, mul_inv_cancel, mul_one]
    have e1 : x⁻¹ * (c * y⁻¹ * (x * y)) * y * c⁻¹ = c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ := by
      calc x⁻¹ * (c * y⁻¹ * (x * y)) * y * c⁻¹
          = (x⁻¹ * c) * (y⁻¹ * x * y ^ 2) * c⁻¹ := by rw [pow_two]; simp only [mul_assoc]
        _ = c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ := by rw [hc']; simp only [mul_assoc]
    have e2 : x⁻¹ * (x * y * (c * y⁻¹)) * y * c⁻¹ = y := by group
    constructor
    · intro h
      rw [← e1, h.eq, e2]
    · intro h
      have h3 : x⁻¹ * (c * y⁻¹ * (x * y)) * y * c⁻¹ = x⁻¹ * (x * y * (c * y⁻¹)) * y * c⁻¹ := by
        rw [e1, e2, h]
      exact mul_left_cancel (mul_right_cancel (mul_right_cancel h3))
  have hcut : ∀ c, c ∈ OMA.S_mo_364689.cosetCut x y ↔
      Commute c x ∧ c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ = y := by
    intro c
    simp only [OMA.S_mo_364689.cosetCut, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (key c h1.eq).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (key c h1.eq).2 h2⟩
  have hcom : ∀ c, c ∈ OMA.S_mo_364689.common x y ↔ Commute c x ∧ Commute c y := by
    intro c
    simp only [OMA.S_mo_364689.common, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · obtain ⟨c₀, hc₀x, hc₀⟩ := h
    generalize x⁻¹ * y⁻¹ * x * y ^ 2 = W at hcut hc₀
    apply Finset.card_nbij' (fun c => c * c₀⁻¹) (fun d => d * c₀)
    · intro c hc
      obtain ⟨h1, h2⟩ := (hcut c).1 hc
      refine (hcom _).2 ⟨h1.mul_left hc₀x.inv_left, ?_⟩
      show c * c₀⁻¹ * y = y * (c * c₀⁻¹)
      calc c * c₀⁻¹ * y = c * c₀⁻¹ * (c₀ * W * c₀⁻¹) := by rw [hc₀]
        _ = c * W * c⁻¹ * (c * c₀⁻¹) := by group
        _ = y * (c * c₀⁻¹) := by rw [h2]
    · intro d hd
      obtain ⟨h1, h2⟩ := (hcom d).1 hd
      refine (hcut _).2 ⟨h1.mul_left hc₀x, ?_⟩
      calc d * c₀ * W * (d * c₀)⁻¹
          = d * (c₀ * W * c₀⁻¹) * d⁻¹ := by group
        _ = y := by rw [hc₀, h2.eq, mul_inv_cancel_right]
    · intro c _
      exact inv_mul_cancel_right c c₀
    · intro d _
      exact mul_inv_cancel_right d c₀
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    exact h ⟨c, (hcut c).1 hc⟩
