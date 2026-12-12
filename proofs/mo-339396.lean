import OMAStatements.S_mo_339396
import Mathlib

/-!
Expand the squared norm using positivity of the cross term, then apply the estimate to differences.
-/

theorem OMA.solution : type_of% @OMA.S_mo_339396.main := by
  intro H _ _ T _ hp
  have bound (x : H) : ‖x‖ ≤ ‖T x + x‖ := by
    rw [add_comm]
    have e := norm_add_sq (𝕜 := ℂ) x (T x)
    change ‖x + T x‖ ^ 2 = ‖x‖ ^ 2 + 2 * (inner ℂ x (T x)).re + ‖T x‖ ^ 2 at e
    nlinarith [hp x, norm_nonneg (x + T x), sq_nonneg ‖T x‖]
  refine ⟨bound, ?_⟩
  intro x y h
  change T x + x = T y + y at h
  have b := bound (x - y)
  rw [map_sub, sub_add_sub_comm, h, sub_self, norm_zero] at b
  exact sub_eq_zero.mp (norm_le_zero_iff.mp b)
