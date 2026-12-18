import OMAStatements.S_mse_2069657
import Mathlib

/-!
Part one: clearing denominators, j * a(1-a) = 432 and (1-2a)^2 = 1 - 4a(1-a).
Part two: with s = sqrt(4k^2-1728^2) we have 0 ≤ s < -2k, so d k > 0; the quadratic
relation is a polynomial identity using s^2 = 4k^2-1728^2, and dividing by d k gives
the last identity.
-/

theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  refine ⟨?_, ?_⟩
  · intro a j hp h
    have h' := h
    rw [div_eq_div_iff hp (by norm_num)] at h'
    have hj : j ≠ 0 := by
      rintro rfl
      norm_num at h'
    rw [eq_div_iff hj]
    linear_combination 4 * h'
  · intro k hk
    have hs0 : 0 ≤ 4*k^2-1728^2 := by nlinarith
    have hs : Real.sqrt (4*k^2-1728^2) ^ 2 = 4*k^2-1728^2 := Real.sq_sqrt hs0
    have hlt : Real.sqrt (4*k^2-1728^2) < -2*k := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    have hD : OMA.S_mse_2069657.d k = -(2*k+Real.sqrt (4*k^2-1728^2))/1728 := rfl
    have hpos : 0 < OMA.S_mse_2069657.d k := by
      rw [hD]
      apply div_pos
      · linarith
      · norm_num
    have h2 : (OMA.S_mse_2069657.d k)^2 + (k/432) * OMA.S_mse_2069657.d k + 1 = 0 := by
      rw [hD]
      linear_combination (1/1728^2) * hs
    refine ⟨hpos, h2, ?_⟩
    have hne : OMA.S_mse_2069657.d k ≠ 0 := hpos.ne'
    linear_combination (OMA.S_mse_2069657.d k)⁻¹ * h2
      - (OMA.S_mse_2069657.d k + k/432) * mul_inv_cancel₀ hne
