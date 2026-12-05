import OMAStatements.S_mo_498811
import Mathlib

/-!
The wave takes values in [1/4, 3/4], so the occupation measure of [0,1) is 1. The integral of the
cosine part over a whole number of periods vanishes, giving 1/2, while at the sample points k/N
the cosine equals 1, so each sample is 3/4.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_498811.main := by
  intro N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc0 : (2 * Real.pi * N : ℝ) ≠ 0 := (mul_pos (mul_pos two_pos Real.pi_pos) hN').ne'
  have hc : Continuous (OMA.S_mo_498811.wave N) := by
    show Continuous (fun t : ℝ => 1 / 2 + Real.cos ((2 * Real.pi * (N : ℝ)) * t) / 4)
    fun_prop
  have hr : ∀ t : ℝ, OMA.S_mo_498811.wave N t ∈ Ico (0 : ℝ) 1 := by
    intro t
    have h1 := Real.neg_one_le_cos (2 * Real.pi * (N : ℝ) * t)
    have h2 := Real.cos_le_one (2 * Real.pi * (N : ℝ) * t)
    simp only [OMA.S_mo_498811.wave, Set.mem_Ico]
    constructor <;> linarith
  have ho : OMA.S_mo_498811.occupation N (Ico 0 1) = 1 := by
    have hpre : OMA.S_mo_498811.wave N ⁻¹' Ico 0 1 = univ := Set.eq_univ_of_forall hr
    rw [OMA.S_mo_498811.occupation, Measure.map_apply hc.measurable measurableSet_Ico, hpre,
      Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
  have hsin : Real.sin (2 * Real.pi * (N : ℝ) * 1) = 0 := by
    rw [mul_one, show (2 * Real.pi * N : ℝ) = ((2 * N : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  have hi : ∫ t in (0 : ℝ)..1, OMA.S_mo_498811.wave N t = 1 / 2 := by
    show ∫ t in (0 : ℝ)..1, (1 / 2 + Real.cos ((2 * Real.pi * (N : ℝ)) * t) / 4) = 1 / 2
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left Real.cos hc0,
      integral_cos, hsin]
    simp
  have hm : ∫ x, x ∂OMA.S_mo_498811.occupation N = 1 / 2 := by
    rw [OMA.S_mo_498811.occupation, integral_map (f := fun x : ℝ => x) hc.aemeasurable
      aestronglyMeasurable_id,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact hi
  have hv : OMA.S_mo_498811.valueRule N = 1 / 2 := by
    rw [OMA.S_mo_498811.valueRule, ho, ENNReal.toReal_one, mul_one]
  have hterm : ∀ k ∈ Finset.range N, OMA.S_mo_498811.wave N ((k : ℝ) / N) = 3 / 4 := by
    intro k _
    rw [OMA.S_mo_498811.wave, show 2 * Real.pi * (N : ℝ) * ((k : ℝ) / N) = k * (2 * Real.pi) by
      linear_combination (2 * Real.pi * k) * mul_inv_cancel₀ hN'.ne', Real.cos_nat_mul_two_pi]
    norm_num
  have ht : OMA.S_mo_498811.timeRule N = 3 / 4 := by
    rw [OMA.S_mo_498811.timeRule, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hN'.ne'
  refine ⟨hc, hr, ho, hi, hm, hv, ht, ?_, ?_⟩
  · rw [hv, hi, sub_self, abs_zero]
  · rw [ht, hi, show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num, abs_of_pos (by norm_num)]
