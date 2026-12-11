import OMAStatements.S_mo_143126
import Mathlib

/-!
The real part of the integrand is G x / x with
G x = exp (α / (1 + x²σ²)) * cos (xβ / (1 + x²σ²)) / (1 + x²σ²)^L, a continuous function.
For 0 < x ≤ δ = min (1/σ) (1/(|β|+1)) one has G x ≥ c = exp (-|α|) / 2 / 2^|L| > 0, so the
integral over [ε, δ] is at least c (log δ - log ε), which tends to infinity as ε → 0+.
-/

open Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_143126.main := by
  intro α β σ L hσ
  have hden : ∀ x : ℝ, 0 < 1 + x ^ 2 * σ ^ 2 := fun x => by positivity
  have hδ : 0 < min (1 / σ) (1 / (|β| + 1)) := lt_min (by positivity) (by positivity)
  have hP0 : (0 : ℝ) < 2 ^ |L| := by positivity
  have hc : 0 < Real.exp (-|α|) * (1 / 2) / 2 ^ |L| := by positivity
  refine ⟨min (1 / σ) (1 / (|β| + 1)), hδ, ?_⟩
  have hform : ∀ x : ℝ, (OMA.S_mo_143126.integrand α β σ L x).re =
      Real.exp (α / (1 + x ^ 2 * σ ^ 2)) * Real.cos (-(x * β) / (1 + x ^ 2 * σ ^ 2)) /
        Real.rpow (1 + x ^ 2 * σ ^ 2) L / x := by
    intro x
    have hre : ((α : ℂ) - (x : ℂ) * β * Complex.I).re = α := by simp
    have him : ((α : ℂ) - (x : ℂ) * β * Complex.I).im = -(x * β) := by simp
    unfold OMA.S_mo_143126.integrand OMA.S_mo_143126.numerator
    rw [Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.exp_re, Complex.div_ofReal_re,
      Complex.div_ofReal_im, hre, him]
  have hGc : Continuous fun x : ℝ =>
      Real.exp (α / (1 + x ^ 2 * σ ^ 2)) * Real.cos (-(x * β) / (1 + x ^ 2 * σ ^ 2)) /
        Real.rpow (1 + x ^ 2 * σ ^ 2) L := by
    have hd : Continuous fun x : ℝ => 1 + x ^ 2 * σ ^ 2 := by fun_prop
    have hn : Continuous fun x : ℝ => -(x * β) := by fun_prop
    have ha : Continuous fun x : ℝ => α / (1 + x ^ 2 * σ ^ 2) :=
      continuous_const.div hd (fun x => (hden x).ne')
    have hb : Continuous fun x : ℝ => -(x * β) / (1 + x ^ 2 * σ ^ 2) :=
      hn.div hd (fun x => (hden x).ne')
    have c1 : Continuous fun x : ℝ => Real.exp (α / (1 + x ^ 2 * σ ^ 2)) :=
      Real.continuous_exp.comp ha
    have c2 : Continuous fun x : ℝ => Real.cos (-(x * β) / (1 + x ^ 2 * σ ^ 2)) :=
      Real.continuous_cos.comp hb
    have c3 : Continuous fun x : ℝ => Real.rpow (1 + x ^ 2 * σ ^ 2) L :=
      hd.rpow_const (fun x => Or.inl (hden x).ne')
    exact (c1.mul c2).div c3 (fun x => (Real.rpow_pos_of_pos (hden x) L).ne')
  have hGlow : ∀ x : ℝ, 0 < x → x ≤ min (1 / σ) (1 / (|β| + 1)) →
      Real.exp (-|α|) * (1 / 2) / 2 ^ |L| ≤
        Real.exp (α / (1 + x ^ 2 * σ ^ 2)) * Real.cos (-(x * β) / (1 + x ^ 2 * σ ^ 2)) /
          Real.rpow (1 + x ^ 2 * σ ^ 2) L := by
    intro x hx hxδ
    have hx1 : x ≤ 1 / σ := hxδ.trans (min_le_left _ _)
    have hx2 : x ≤ 1 / (|β| + 1) := hxδ.trans (min_le_right _ _)
    have hβ1 : 0 < |β| + 1 := by positivity
    have hxσ : x * σ ≤ 1 := by rwa [le_div_iff₀ hσ] at hx1
    have hxβ : x * (|β| + 1) ≤ 1 := by rwa [le_div_iff₀ hβ1] at hx2
    have hs1 : x ^ 2 * σ ^ 2 ≤ 1 := by
      have h : x ^ 2 * σ ^ 2 = (x * σ) ^ 2 := by ring
      rw [h]
      exact pow_le_one₀ (mul_nonneg hx.le hσ.le) hxσ
    have hs0 : 0 ≤ x ^ 2 * σ ^ 2 := by positivity
    have h1s : (1 : ℝ) ≤ 1 + x ^ 2 * σ ^ 2 := by linarith
    have hθ : |-(x * β) / (1 + x ^ 2 * σ ^ 2)| ≤ 1 := by
      rw [abs_div, abs_neg, abs_mul, abs_of_pos hx, abs_of_pos (hden x)]
      have h7 : x * |β| ≤ 1 := by nlinarith [abs_nonneg β]
      exact (div_le_self (mul_nonneg hx.le (abs_nonneg β)) h1s).trans h7
    have hcos : 1 / 2 ≤ Real.cos (-(x * β) / (1 + x ^ 2 * σ ^ 2)) := by
      have h8 := Real.one_sub_sq_div_two_le_cos (x := -(x * β) / (1 + x ^ 2 * σ ^ 2))
      have h9 : (-(x * β) / (1 + x ^ 2 * σ ^ 2)) ^ 2 ≤ 1 := by
        rw [← sq_abs (-(x * β) / (1 + x ^ 2 * σ ^ 2))]
        exact pow_le_one₀ (abs_nonneg _) hθ
      linarith
    have hexp : Real.exp (-|α|) ≤ Real.exp (α / (1 + x ^ 2 * σ ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have h10 : |α / (1 + x ^ 2 * σ ^ 2)| ≤ |α| := by
        rw [abs_div, abs_of_pos (hden x)]
        exact div_le_self (abs_nonneg α) h1s
      exact (abs_le.mp h10).1
    have hpow : Real.rpow (1 + x ^ 2 * σ ^ 2) L ≤ 2 ^ |L| := by
      have h11 : (1 + x ^ 2 * σ ^ 2) ^ L ≤ (1 + x ^ 2 * σ ^ 2) ^ |L| :=
        Real.rpow_le_rpow_of_exponent_le h1s (le_abs_self L)
      have h12 : (1 + x ^ 2 * σ ^ 2) ^ |L| ≤ (2 : ℝ) ^ |L| :=
        Real.rpow_le_rpow (hden x).le (by linarith) (abs_nonneg L)
      exact h11.trans h12
    have hpp : 0 < Real.rpow (1 + x ^ 2 * σ ^ 2) L := Real.rpow_pos_of_pos (hden x) L
    rw [le_div_iff₀ hpp]
    calc Real.exp (-|α|) * (1 / 2) / 2 ^ |L| * Real.rpow (1 + x ^ 2 * σ ^ 2) L
        ≤ Real.exp (-|α|) * (1 / 2) / 2 ^ |L| * 2 ^ |L| :=
          mul_le_mul_of_nonneg_left hpow hc.le
      _ = Real.exp (-|α|) * (1 / 2) := div_mul_cancel₀ _ hP0.ne'
      _ ≤ _ := mul_le_mul hexp hcos (by norm_num) (Real.exp_pos _).le
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [Ioo_mem_nhdsGT hδ, Filter.tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero
    (Real.log (min (1 / σ) (1 / (|β| + 1))) - b / (Real.exp (-|α|) * (1 / 2) / 2 ^ |L|))]
    with ε hε hb
  have hint1 : IntervalIntegrable (fun x : ℝ => Real.exp (-|α|) * (1 / 2) / 2 ^ |L| * x⁻¹)
      MeasureTheory.volume ε (min (1 / σ) (1 / (|β| + 1))) :=
    ContinuousOn.intervalIntegrable_of_Icc hε.2.le
      (continuousOn_const.mul (continuousOn_inv₀.mono
        (fun x hx => (hε.1.trans_le hx.1).ne')))
  have hint2 : IntervalIntegrable (fun x : ℝ => (OMA.S_mo_143126.integrand α β σ L x).re)
      MeasureTheory.volume ε (min (1 / σ) (1 / (|β| + 1))) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hε.2.le
    rw [funext hform]
    exact hGc.continuousOn.div continuousOn_id (fun x hx => (hε.1.trans_le hx.1).ne')
  have hmono := intervalIntegral.integral_mono_on hε.2.le hint1 hint2 (fun x hx => by
    rw [hform x, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hGlow x (hε.1.trans_le hx.1) hx.2)
      (inv_nonneg.mpr (hε.1.trans_le hx.1).le))
  have hval : ∫ x in ε..(min (1 / σ) (1 / (|β| + 1))),
      Real.exp (-|α|) * (1 / 2) / 2 ^ |L| * x⁻¹ =
      Real.exp (-|α|) * (1 / 2) / 2 ^ |L| *
        (Real.log (min (1 / σ) (1 / (|β| + 1))) - Real.log ε) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε.1 hδ,
      Real.log_div hδ.ne' hε.1.ne']
  have h5 : b / (Real.exp (-|α|) * (1 / 2) / 2 ^ |L|) ≤
      Real.log (min (1 / σ) (1 / (|β| + 1))) - Real.log ε := by linarith
  have h6 := (div_le_iff₀' hc).mp h5
  exact (h6.trans_eq hval.symm).trans hmono
