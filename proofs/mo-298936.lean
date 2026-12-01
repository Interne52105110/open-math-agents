import OMAStatements.S_mo_298936

/-!
* The kernel `(t e^{-εt}, e^{-εt})` is differentiated directly.
* For `0 ≤ s ≤ t ≤ 1` both kernel components at `t - s` have absolute value at most `1`, so each
  component of the response is bounded by `∫₀ᵗ |f|`.
* The input is the indicator of `(0, 1]`, of total mass `1`.
* For `t > 1` the first component of the response is `∫₀¹ (t - s) e^{-ε(t-s)} ds`. With
  `ε = 1 / (2t)` the exponential is at least `1/2`, so the integral is at least `(t - 1) / 2`,
  which exceeds `K` for `t = 2|K| + 2`.
-/

open MeasureTheory
open OMA.S_mo_298936

namespace MO298936

theorem kernel_deriv (ε t : ℝ) :
    HasDerivAt (kernel ε) (-ε * (kernel ε t).1 + (kernel ε t).2, -ε * (kernel ε t).2) t := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-ε * y)) (Real.exp (-ε * t) * (-ε)) t := by
    have h := ((hasDerivAt_id t).const_mul (-ε)).exp
    simpa using h
  have h2 : HasDerivAt (fun y : ℝ => y * Real.exp (-ε * y))
      (1 * Real.exp (-ε * t) + t * (Real.exp (-ε * t) * (-ε))) t := (hasDerivAt_id t).mul h1
  have h3 : HasDerivAt (kernel ε)
      (1 * Real.exp (-ε * t) + t * (Real.exp (-ε * t) * (-ε)), Real.exp (-ε * t) * (-ε)) t :=
    h2.prodMk h1
  refine h3.congr_deriv ?_
  show (1 * Real.exp (-ε * t) + t * (Real.exp (-ε * t) * (-ε)), Real.exp (-ε * t) * (-ε))
    = (-ε * (t * Real.exp (-ε * t)) + Real.exp (-ε * t), -ε * Real.exp (-ε * t))
  rw [Prod.mk.injEq]
  constructor <;> ring

theorem comp_bound (f : ℝ → ℝ) (hf : Integrable f) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (k : ℝ → ℝ) (hk : ∀ u, 0 ≤ u → u ≤ 1 → |k u| ≤ 1) :
    ‖∫ s in (0 : ℝ)..t, f s * k (t - s)‖ ≤ ∫ s in (0 : ℝ)..t, |f s| := by
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1
    (Filter.Eventually.of_forall fun s hs => ?_) hf.abs.intervalIntegrable
  rw [Real.norm_eq_abs, abs_mul]
  have h := hk (t - s) (by linarith [hs.2]) (by linarith [hs.1, ht.2])
  calc |f s| * |k (t - s)| ≤ |f s| * 1 := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = |f s| := mul_one _

theorem k1_le (ε : ℝ) (hε : 0 < ε) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    |(kernel ε u).1| ≤ 1 := by
  show |u * Real.exp (-ε * u)| ≤ 1
  have he : Real.exp (-ε * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hp := Real.exp_pos (-ε * u)
  rw [abs_of_nonneg (by positivity)]
  nlinarith

theorem k2_le (ε : ℝ) (hε : 0 < ε) (u : ℝ) (h0 : 0 ≤ u) :
    |(kernel ε u).2| ≤ 1 := by
  show |Real.exp (-ε * u)| ≤ 1
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

theorem integrable_input : Integrable input :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

theorem integral_input : (∫ s in Set.Ioi (0 : ℝ), |input s|) = 1 := by
  have habs : (fun s => |input s|) = (Set.Ioc (0 : ℝ) 1).indicator fun _ => (1 : ℝ) := by
    funext s
    exact abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) s)
  rw [habs, integral_indicator_const _ measurableSet_Ioc,
    measureReal_restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr (fun x hx => hx.1), Real.volume_real_Ioc_of_le zero_le_one]
  simp

theorem big (K : ℝ) : ∃ ε t : ℝ, 0 < ε ∧ 1 < t ∧ K < ‖response ε input t‖ := by
  have hK := abs_nonneg K
  have hKle := le_abs_self K
  have ht1 : (1 : ℝ) < 2 * |K| + 2 := by linarith
  have ht0 : (0 : ℝ) < 2 * |K| + 2 := by linarith
  refine ⟨1 / (2 * (2 * |K| + 2)), 2 * |K| + 2, by positivity, ht1, ?_⟩
  have hcomp : (response (1 / (2 * (2 * |K| + 2))) input (2 * |K| + 2)).1
      = ∫ s in (0 : ℝ)..1, (2 * |K| + 2 - s) *
          Real.exp (-(1 / (2 * (2 * |K| + 2))) * (2 * |K| + 2 - s)) := by
    show ∫ s in (0 : ℝ)..(2 * |K| + 2), input s * ((2 * |K| + 2 - s) *
        Real.exp (-(1 / (2 * (2 * |K| + 2))) * (2 * |K| + 2 - s))) = _
    have hfun : (fun s : ℝ => input s * ((2 * |K| + 2 - s) *
        Real.exp (-(1 / (2 * (2 * |K| + 2))) * (2 * |K| + 2 - s))))
        = (Set.Ioc (0 : ℝ) 1).indicator (fun s => (2 * |K| + 2 - s) *
          Real.exp (-(1 / (2 * (2 * |K| + 2))) * (2 * |K| + 2 - s))) := by
      funext s
      unfold input
      by_cases hs : s ∈ Set.Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, one_mul]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, zero_mul]
    rw [hfun, intervalIntegral.integral_of_le ht0.le, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right ht1.le),
      ← intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous fun s : ℝ => (2 * |K| + 2 - s) *
      Real.exp (-(1 / (2 * (2 * |K| + 2))) * (2 * |K| + 2 - s)) := by fun_prop
  have hlow : (2 * |K| + 1) / 2 ≤ ∫ s in (0 : ℝ)..1, (2 * |K| + 2 - s) *
      Real.exp (-(1 / (2 * (2 * |K| + 2))) * (2 * |K| + 2 - s)) := by
    have hconst : (∫ _ in (0 : ℝ)..1, (2 * |K| + 1) / 2) = (2 * |K| + 1) / 2 := by simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hcont.intervalIntegrable 0 1) fun s hs => ?_
    have hexp := Real.add_one_le_exp (-(1 / (2 * (2 * |K| + 2))) * (2 * |K| + 2 - s))
    have hx : -(1 / (2 * (2 * |K| + 2))) * (2 * |K| + 2 - s) ≥ -(1 / 2) := by
      have h1 : (1 / (2 * (2 * |K| + 2))) * (2 * |K| + 2 - s) ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hs.1]
      linarith
    have hhalf : (1 : ℝ) / 2 ≤ Real.exp (-(1 / (2 * (2 * |K| + 2))) * (2 * |K| + 2 - s)) := by
      linarith
    have hts : 2 * |K| + 1 ≤ 2 * |K| + 2 - s := by linarith [hs.2]
    nlinarith
  have hnorm : (response (1 / (2 * (2 * |K| + 2))) input (2 * |K| + 2)).1
      ≤ ‖response (1 / (2 * (2 * |K| + 2))) input (2 * |K| + 2)‖ := by
    rw [Prod.norm_def]
    exact (le_abs_self _).trans (le_max_left _ _)
  rw [hcomp] at hnorm
  linarith

end MO298936

theorem OMA.solution : type_of% @OMA.S_mo_298936.main := by
  refine ⟨fun ε hε => ⟨by simp [kernel], fun t => MO298936.kernel_deriv ε t,
    fun f hf t ht => ?_⟩, MO298936.integrable_input, MO298936.integral_input, MO298936.big⟩
  rw [Prod.norm_def]
  exact max_le
    (MO298936.comp_bound f hf t ht (fun u => (kernel ε u).1)
      (fun u h0 h1 => MO298936.k1_le ε hε u h0 h1))
    (MO298936.comp_bound f hf t ht (fun u => (kernel ε u).2)
      (fun u h0 _ => MO298936.k2_le ε hε u h0))
