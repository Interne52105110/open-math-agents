import OMAStatements.S_mo_191668
import Mathlib

/-!
Inversion is an isometry: translating on the left by `a` and on the right by `b` sends the pair
`(a⁻¹, b⁻¹)` to `(b, a)`. If `x⁻¹ = a * x * b` for all `x`, then `x = 1` gives `b = a⁻¹`, so
inversion is conjugation by `a`, hence multiplicative; as inversion reverses products, the group
would be commutative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_191668.main := by
  intro G _ _ hl hr hnc
  constructor
  · refine Isometry.of_dist_eq fun a b => ?_
    have h1 := hl a a⁻¹ b⁻¹
    have h2 := hr (a * a⁻¹) (a * b⁻¹) b
    rw [mul_inv_cancel, one_mul, inv_mul_cancel_right] at h2
    rw [mul_inv_cancel] at h1
    rw [← h1, ← h2, dist_comm]
  · rintro ⟨a, b, h⟩
    obtain ⟨x, y, hxy⟩ := hnc
    have hab : a * b = 1 := by
      have h0 := h 1
      rw [inv_one, mul_one] at h0
      exact h0.symm
    have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
    subst hb
    apply hxy
    have e1 := h (y * x)
    have e2 := h x
    have e3 := h y
    have e4 : (y * x)⁻¹ = a * (x * y) * a⁻¹ := by
      rw [mul_inv_rev, e2, e3]
      group
    have e5 : a * (y * x) * a⁻¹ = a * (x * y) * a⁻¹ := e1.symm.trans e4
    exact (mul_left_cancel (mul_right_cancel e5)).symm
