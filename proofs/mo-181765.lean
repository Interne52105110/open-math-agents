import OMAStatements.S_mo_181765
import Mathlib

/-!
A point of the image is `y = a • x` with `x ∈ L`, and then `a⁻¹ • y = x` because `a ≠ 0`. The
equation `a • x + v (a • x) = a • (x + w x) = a • x + a • w x` is the same as
`v (a • x) = a • w x` after cancelling `a • x`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_181765.main := by
  intro E _ _ L w a ha v
  constructor
  · rintro h y ⟨x, hx, rfl⟩
    show v (a • x) = a • w (a⁻¹ • a • x)
    have h1 := h x hx
    rw [smul_add] at h1
    rw [inv_smul_smul₀ ha]
    exact add_left_cancel h1
  · intro h x hx
    have h1 : v (a • x) = a • w (a⁻¹ • a • x) := h (a • x) ⟨x, hx, rfl⟩
    rw [inv_smul_smul₀ ha] at h1
    rw [h1, smul_add]
