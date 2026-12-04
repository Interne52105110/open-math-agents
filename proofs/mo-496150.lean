import OMAStatements.S_mo_496150
import Mathlib

/-!
Write `k = -(a + n)`. If `v c = k`, take `u = (p ^ k)⁻¹ * c`: then `v u = -(k * 1) + k = 0` and
`c = p ^ k * u`. Conversely `v (p ^ k * u) = k * 1 + 0 = k`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_496150.main := by
  intro G _ v hv_mul hv_inv hv_pow p hp a n c
  constructor
  · intro hc
    refine ⟨(p ^ (-(a + n)))⁻¹ * c, ?_, ?_⟩
    · rw [hv_mul, hv_inv, hv_pow, hp, hc]
      ring
    · rw [mul_inv_cancel_left]
  · rintro ⟨u, hu, rfl⟩
    rw [hv_mul, hv_pow, hp, hu]
    ring
