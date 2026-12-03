import OMAStatements.S_mo_286515
import Mathlib

/-!
Intermediate value theorem on `[1, 2]`. Both polynomials take the value `-1` at `1`; at `2` the first
takes the value `1` and the second the value `2 ^ (k + 2) - 1 > 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  constructor
  · have hc : ContinuousOn (OMA.S_mo_286515.F k) (Set.Icc 1 2) := by
      unfold OMA.S_mo_286515.F
      fun_prop
    have h1 : OMA.S_mo_286515.F k 1 = -1 := by
      unfold OMA.S_mo_286515.F
      norm_num
    have h2 : OMA.S_mo_286515.F k 2 = 1 := by
      unfold OMA.S_mo_286515.F
      ring
    have h0 : (0 : ℝ) ∈ Set.Ioo (OMA.S_mo_286515.F k 1) (OMA.S_mo_286515.F k 2) := by
      rw [h1, h2]
      constructor <;> norm_num
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hc h0
    exact ⟨x, hx.1, hx.2, hfx⟩
  · have hc : ContinuousOn (OMA.S_mo_286515.G k) (Set.Icc 1 2) := by
      unfold OMA.S_mo_286515.G
      fun_prop
    have h1 : OMA.S_mo_286515.G k 1 = -1 := by
      unfold OMA.S_mo_286515.G
      norm_num
    have h2 : OMA.S_mo_286515.G k 2 = 2 ^ (k + 2) - 1 := by
      unfold OMA.S_mo_286515.G
      ring
    have h3 : (1 : ℝ) < 2 ^ (k + 2) := one_lt_pow₀ (by norm_num) (by omega)
    have h0 : (0 : ℝ) ∈ Set.Ioo (OMA.S_mo_286515.G k 1) (OMA.S_mo_286515.G k 2) := by
      rw [h1, h2]
      constructor
      · norm_num
      · linarith
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hc h0
    exact ⟨x, hx.1, hx.2, hfx⟩
