import OMAStatements.S_mo_468423
import Mathlib

/-!
e fixes 0 and 1 and commutes with inverses; for x nonzero, x - y = x * (1 - x⁻¹ * y) shows that
e preserves subtraction from x. Also e(-1) = -1 (its square is 1, and the case e(-1) = 1 forces
-1 = 1 in both rings), so e(-y) = -e y, and x + y = x - (-y) finishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_468423.main := by
  intro F G _ _ e hm hs
  have h0 : e 0 = 0 := by
    have := hm 0 (e.symm 0)
    rw [zero_mul, Equiv.apply_symm_apply, mul_zero] at this
    exact this
  have h1 : e 1 = 1 := by
    have := hs 0
    rw [sub_zero, h0, sub_zero] at this
    exact this
  have hne : ∀ x, x ≠ 0 → e x ≠ 0 := by
    intro x hx h
    apply hx
    apply e.injective
    rw [h, h0]
  have hinv : ∀ x, x ≠ 0 → e x⁻¹ = (e x)⁻¹ := by
    intro x hx
    apply eq_inv_of_mul_eq_one_right
    rw [← hm, mul_inv_cancel₀ hx, h1]
  have hsub : ∀ x y, x ≠ 0 → e (x - y) = e x - e y := by
    intro x y hx
    have : x - y = x * (1 - x⁻¹ * y) := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    rw [this, hm, hs, hm, hinv x hx, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ (hne x hx),
      one_mul]
  have hneg1 : e (-1) = -1 := by
    have hsq : e (-1) * e (-1) = 1 := by rw [← hm, mul_neg_one, neg_neg, h1]
    rcases mul_self_eq_one_iff.1 hsq with h | h
    · have hF : (-1 : F) = 1 := e.injective (h.trans h1.symm)
      have hz : e.symm (-1) * e.symm (-1) = 1 := by
        apply e.injective
        rw [hm, Equiv.apply_symm_apply, mul_neg_one, neg_neg, h1]
      have h' : e.symm (-1) = 1 := by
        rcases mul_self_eq_one_iff.1 hz with h' | h'
        · exact h'
        · rw [h', hF]
      have h2 := congrArg e h'
      rw [Equiv.apply_symm_apply, h1] at h2
      rw [h, h2]
    · exact h
  have hnegy : ∀ y, e (-y) = - e y := by
    intro y
    rw [← neg_one_mul, hm, hneg1, neg_one_mul]
  intro x y
  by_cases hx : x = 0
  · rw [hx, zero_add, h0, zero_add]
  · rw [← sub_neg_eq_add, hsub x (-y) hx, hnegy, sub_neg_eq_add]
