import OMAStatements.S_mo_152938
import Mathlib

/-!
Witness `f y = y⁻¹`. It is smooth on `(0,1)`; near any `x ∈ (0,1)` it is bounded by `2/x` on a ball
of radius `< x/2`, so the integral over a small ball is at most `(2/x) * 2r`, small; and `y⁻¹` is not
interval integrable on `[0,1]`, so its L¹ norm on `(0,1)` is infinite.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_152938.main := by
  refine ⟨Inv.inv, ?_, ?_, ?_, ?_⟩
  · exact (contDiffOn_inv ℝ).mono (fun y hy => hy.1.ne')
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  · intro H hH x hx
    obtain ⟨hx0, _⟩ := hx
    refine ⟨min (x / 2) (H * x / 8), lt_min (by linarith) (by positivity), ?_⟩
    intro r hr hrδ
    have hr1 : r < x / 2 := lt_of_lt_of_le hrδ (min_le_left _ _)
    have hr2 : r < H * x / 8 := lt_of_lt_of_le hrδ (min_le_right _ _)
    have hb : ∀ y ∈ Metric.ball x r ∩ Ioo 0 1,
        ENNReal.ofReal ‖y⁻¹‖ ≤ ENNReal.ofReal (2 / x) := by
      intro y hy
      have hy' : |y - x| < r := by rw [← Real.dist_eq]; exact hy.1
      have hyx : x / 2 < y := by linarith [(abs_lt.mp hy').1]
      have hy0 : 0 < y := by linarith
      apply ENNReal.ofReal_le_ofReal
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy0)]
      calc y⁻¹ ≤ (x / 2)⁻¹ := inv_anti₀ (by positivity) hyx.le
        _ = 2 / x := inv_div _ _
    have hHx : 0 < H * x := mul_pos hH hx0
    calc ∫⁻ y in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal ‖y⁻¹‖
        ≤ ∫⁻ _ in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal (2 / x) :=
          setLIntegral_mono measurable_const hb
      _ = ENNReal.ofReal (2 / x) * volume (Metric.ball x r ∩ Ioo 0 1) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 / x) * volume (Metric.ball x r) := by
          gcongr
          exact inter_subset_left
      _ = ENNReal.ofReal (2 / x) * ENNReal.ofReal (2 * r) := by rw [Real.volume_ball]
      _ = ENNReal.ofReal (2 / x * (2 * r)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ < ENNReal.ofReal H := by
          rw [ENNReal.ofReal_lt_ofReal_iff hH, div_mul_eq_mul_div, div_lt_iff₀ hx0]
          linarith
  · by_contra hne
    have hfin : HasFiniteIntegral (fun y : ℝ => y⁻¹) (volume.restrict (Ioo 0 1)) :=
      (hasFiniteIntegral_iff_norm _).mpr (lt_top_iff_ne_top.mpr hne)
    have hint : IntegrableOn (fun y : ℝ => y⁻¹) (Ioo 0 1) :=
      ⟨measurable_inv.aestronglyMeasurable, hfin⟩
    have hii : IntervalIntegrable (fun y : ℝ => y⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint
    rcases intervalIntegrable_inv_iff.mp hii with h | h
    · exact zero_ne_one h
    · exact h left_mem_uIcc
