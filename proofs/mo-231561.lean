import OMAStatements.S_mo_231561
import Mathlib

/-! With `t` the inverse of `2`: from `u ^ 2 = -3` take `v = (u - 1) * t`; from `v ^ 2 + v + 1 = 0`
take `u = 2 * v + 1`. Both checks are polynomial identities modulo the hypotheses. -/

theorem OMA.solution : type_of% @OMA.S_mo_231561.main := by
  intro K _ h2
  obtain ⟨t, ht⟩ : ∃ t : K, 2 * t = 1 := ⟨2⁻¹, mul_inv_cancel₀ h2⟩
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u - 1) * t, ?_⟩
    linear_combination t ^ 2 * hu + (-(u + 1) * t - 1) * ht
  · rintro ⟨v, hv⟩
    exact ⟨2 * v + 1, by linear_combination 4 * hv⟩
