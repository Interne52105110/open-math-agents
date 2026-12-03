import OMAStatements.S_mo_496651
import Mathlib

/-!
If such a g existed, it is integrable on [0,1]. Subtracting the identity at t from the one at 1 gives
1 - t = integral of (min x 1 - min x t) g x, and the factor is 0 for x <= t and at most 1 - t otherwise,
so 1 <= integral of |g| over (t,1] for all t < 1. These integrals tend to the integral over the null
set {1}, which is 0: contradiction.
-/

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_496651.main := by
  rintro ⟨g, hg, hT⟩
  have hint : Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1)) := hg.integrable (by norm_num)
  have hI : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun x => min x s * g x) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro s hs
    refine hint.abs.mono' ((continuous_id.min continuous_const).aestronglyMeasurable.mul
      hint.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have h0 : 0 ≤ min x s := le_min hx.1 hs.1
    have h1 : min x s ≤ 1 := (min_le_right x s).trans hs.2
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, h1⟩)
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key : ∀ t : ℝ, 0 ≤ t → t < 1 →
      1 ≤ ∫ x in Set.Ioc t 1, |g x| ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro t ht0 ht1
    have htm : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1.le⟩
    have hsub : ∫ x in Set.Icc (0 : ℝ) 1, (min x 1 * g x - min x t * g x) = 1 - t := by
      rw [integral_sub (hI 1 hone) (hI t htm), hT 1 hone, hT t htm]
    have hb := norm_integral_le_of_norm_le
      ((hint.abs.const_mul (1 - t)).indicator (measurableSet_Ioc (a := t) (b := 1)))
      (f := fun x => min x 1 * g x - min x t * g x) ?_
    · rw [hsub, integral_indicator measurableSet_Ioc, integral_const_mul, Real.norm_eq_abs] at hb
      have := le_abs_self (1 - t)
      by_contra hlt
      rw [not_le] at hlt
      nlinarith
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [min_eq_left hx.2]
      by_cases hxt : t < x
      · rw [Set.indicator_of_mem (show x ∈ Set.Ioc t 1 from ⟨hxt, hx.2⟩), min_eq_right hxt.le,
          Real.norm_eq_abs, ← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith [hx.2]⟩)
          (abs_nonneg _)
      · rw [Set.indicator_of_notMem (fun h => hxt h.1), min_eq_left (le_of_not_gt hxt)]
        simp
  let s : ℕ → Set ℝ := fun n => Set.Ioc (1 - 1 / ((n : ℝ) + 1)) 1
  have hanti : Antitone s := by
    intro m n hmn x hx
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact ⟨by linarith [hx.1], hx.2⟩
  have hlim := tendsto_setIntegral_of_antitone (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    (f := fun x => |g x|) (fun n => measurableSet_Ioc) hanti ⟨0, hint.abs.integrableOn⟩
  have hnull : volume.restrict (Set.Icc (0 : ℝ) 1) (⋂ n, s n) = 0 := by
    refine measure_mono_null (t := ({1} : Set ℝ)) ?_
      (nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton))
    intro x hx
    rw [Set.mem_iInter] at hx
    have hx1 : x ≤ 1 := (hx 0).2
    rcases eq_or_lt_of_le hx1 with h | h
    · exact h
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      have := (hx n).1
      linarith
  rw [setIntegral_measure_zero _ hnull] at hlim
  have hge : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim (fun n => by
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact key _ (by linarith) (by linarith))
  linarith
