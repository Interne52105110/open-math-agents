import OMAStatements.S_mo_273014
import Mathlib

/-! With `s = √(1 - u²)` the radial square is `1/64 - s t / 4 + t²`. It equals `1/64` at `T = s / 4`,
is smaller for `0 < t < T`, and is at least `u² / 64 > 1/256` because `u > 3/5`. -/

theorem OMA.solution : type_of% @OMA.S_mo_273014.main := by
  refine ⟨Set.Ioo (3 / 5 : ℝ) (4 / 5 : ℝ), rfl, ?_, ?_⟩
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  · rintro u ⟨hu1, hu2⟩
    have hpos : 0 < 1 - u ^ 2 := by nlinarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (1 - u ^ 2) := ⟨_, rfl⟩
    have hs0 : 0 < s := by
      rw [hs]
      exact Real.sqrt_pos.mpr hpos
    have hs2 : s ^ 2 = 1 - u ^ 2 := by
      rw [hs]
      exact Real.sq_sqrt hpos.le
    have hu3 : 9 / 25 < u ^ 2 := by nlinarith
    refine ⟨s / 4, div_pos hs0 (by norm_num), ?_, ?_⟩
    · unfold OMA.S_mo_273014.radialSq
      rw [← hs]
      linear_combination (s ^ 2 / 16) * hs2
    · rintro t ⟨ht0, htT⟩
      unfold OMA.S_mo_273014.radialSq
      rw [← hs]
      have e : s ^ 2 * t ^ 2 + u ^ 2 * t ^ 2 = t ^ 2 := by linear_combination (t ^ 2) * hs2
      have hprod : 0 < t * (s / 4 - t) := mul_pos ht0 (sub_pos.mpr htT)
      constructor
      · nlinarith [sq_nonneg (t - s / 8)]
      · nlinarith
