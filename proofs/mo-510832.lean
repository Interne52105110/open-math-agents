import OMAStatements.S_mo_510832
import Mathlib

/-!
Write the powers as exponentials and substitute the logarithm in both
integrals. Expand the correlation into a double sum. At distinct
frequencies the primitive is bounded, so only the diagonal survives.
-/

open OMA.S_mo_510832 Filter MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_510832.main := by
  have root (x : ℝ) (hx : 0 < x) :
      (Real.sqrt x : ℂ) = Complex.exp ((Real.log x : ℂ) * (1/2)) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le]
    norm_num
  have pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : ℝ) (hx : x ∈ Set.uIcc a b) :
      0 < x := lt_of_lt_of_le (lt_min ha hb) hx.1
  have sublog {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (f : ℝ → E)
      (hf : ContinuousOn f (Real.log '' Set.uIcc a b)) :
      (∫ u in Real.log a..Real.log b, f u) = ∫ x in a..b, x⁻¹ • f (Real.log x) := by
    exact (intervalIntegral.integral_deriv_smul_comp' (f := Real.log) (f' := fun x => x⁻¹)
      (fun x hx => Real.hasDerivAt_log (pos a b ha hb x hx).ne')
      (continuousOn_id.inv₀ (fun x hx => (pos a b ha hb x hx).ne')) hf).symm
  have maps (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      Set.MapsTo Real.exp (Real.log '' Set.uIcc a b) (Set.uIcc a b) := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [Real.exp_log (pos a b ha hb x hx)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x γ hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le, root x hx, ← Complex.exp_sub]
    congr 1
    ring
  · intro α γ
    have mode (u : ℝ) : ‖critMode α γ u‖ = Real.exp ((1/2 - α)*u) := by
      simp [critMode, Complex.norm_exp]
    have unit : α = 1/2 → ∀ u, ‖critMode α γ u‖ = 1 := by
      intro h u
      rw [mode, h, sub_self, zero_mul, Real.exp_zero]
    have bound : (∃ M, ∀ u, ‖critMode α γ u‖ ≤ M) → α = 1/2 := by
      rintro ⟨M, h⟩
      by_contra hn
      specialize h (M / (1/2 - α))
      rw [mode, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hn))] at h
      linarith [Real.add_one_le_exp M]
    exact ⟨⟨fun h => bound ⟨1, fun u => (h u).le⟩, unit⟩,
      ⟨bound, fun h => ⟨1, fun u => (unit h u).le⟩⟩⟩
  · intro f a b ha hb hf
    refine (sublog a b ha hb (fun u => f (Real.exp u))
      (hf.comp Real.continuous_exp.continuousOn (maps a b ha hb))).trans ?_
    apply intervalIntegral.integral_congr
    intro x hx
    simp [Real.exp_log (pos a b ha hb x hx), div_eq_mul_inv, mul_comm]
  · intro g t a b ha hb hg
    refine (sublog a b ha hb (fun u => g (Real.exp u) / (Real.sqrt (Real.exp u) : ℂ) *
      Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) ?_).trans ?_
    · apply ContinuousOn.mul
      · exact (hg.comp Real.continuous_exp.continuousOn (maps a b ha hb)).div
          (by fun_prop) (fun u _ => Complex.ofReal_ne_zero.mpr
            (Real.sqrt_pos.2 (Real.exp_pos u)).ne')
      · fun_prop
    apply intervalIntegral.integral_congr
    intro x hx
    have h := pos a b ha hb x hx
    dsimp only
    rw [Real.exp_log h, root x h, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.ne'),
      ← Complex.ofReal_log h.le, Complex.real_smul, Complex.ofReal_inv,
      show (Real.log x : ℂ) * (-(1/2) - Complex.I * t) =
        -Complex.I * t * Real.log x - Real.log x * (1/2 : ℂ) by ring, Complex.exp_sub]
    ring
  · intro x γ hx
    convert (((Real.hasDerivAt_log hx.ne').ofReal_comp.const_mul
      (Complex.I * (γ : ℂ))).cexp) using 1
    rw [Complex.ofReal_inv]
    ring
  · intro S τ
    let w (a : ℝ) := Complex.I * (a : ℂ)
    let d (a : ℝ) := (1/2 : ℂ) + w a
    let C (a b : ℝ) := Complex.exp (w a * τ) / (d a * starRingEnd ℂ (d b))
    let E (a b u : ℝ) := Complex.exp ((w a - w b) * u)
    let m (T : ℝ) := ((2 * T : ℝ) : ℂ)⁻¹
    have expand (u : ℝ) : explicitSum S (u + τ) * starRingEnd ℂ (explicitSum S u) =
        ∑ a ∈ S, ∑ b ∈ S, C a b * E a b u := by
      unfold explicitSum
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      change Complex.exp (w a * ↑(u + τ)) / d a *
        starRingEnd ℂ (Complex.exp (w b * u) / d b) = _
      rw [map_div₀, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        show starRingEnd ℂ (w b) = -w b by simp [w], div_mul_div_comm,
        ← Complex.exp_add, Complex.ofReal_add]
      unfold C E
      rw [div_mul_eq_mul_div, ← Complex.exp_add]
      congr 2
      ring
    have split (T : ℝ) : autocorr (explicitSum S) T τ =
        ∑ a ∈ S, ∑ b ∈ S, C a b * (m T * ∫ u in -T..T, E a b u) := by
      unfold autocorr
      simp_rw [expand]
      have hc (a b : ℝ) : Continuous (fun u => C a b * E a b u) := by
        unfold E
        fun_prop
      rw [intervalIntegral.integral_finsetSum (fun a _ =>
        (continuous_finsetSum S (fun b _ => hc a b)).intervalIntegrable _ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun b _ =>
        (hc a b).intervalIntegrable _ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_left_comm _ _ _
    simp_rw [split]
    apply tendsto_finsetSum
    intro a ha
    have diag : C a a = Complex.exp (Complex.I * (a : ℂ) * τ) /
        ((1/4 : ℂ) + (a : ℂ)^2) := by
      unfold C d w
      congr 1
      simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      linear_combination -(a : ℂ)^2 * Complex.I_sq
    rw [← diag, ← Finset.sum_ite_eq_of_mem S a (fun b => C a b) ha]
    apply tendsto_finsetSum
    intro b _
    by_cases hab : a = b
    · subst b
      rw [if_pos rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      simp only [E, sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
        Complex.real_smul, mul_one, m]
      have hne : ((2*T : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos two_pos hT).ne'
      rw [show T - -T = 2*T by ring, inv_mul_cancel₀ hne, mul_one]
    rw [if_neg hab]
    have hn : w a - w b ≠ 0 := by
      rw [sub_ne_zero]
      exact fun he => hab (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero he))
    have van (s : ℝ → ℝ) :
        Tendsto (fun T => m T * E a b (s T)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have he (u : ℝ) : ‖E a b u‖ = 1 := by simp [E, w, Complex.norm_exp]
      simp only [norm_mul, he, mul_one, m, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      apply tendsto_inv_atTop_zero.comp
      exact tendsto_abs_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < |2|)
    have h := ((van (fun T => T)).sub (van (fun T => -T))).div_const (w a - w b)
    have h' := h.const_mul (C a b)
    simp only [sub_zero, zero_div, mul_zero] at h'
    apply h'.congr'
    filter_upwards with T
    unfold E
    rw [integral_exp_mul_complex hn, ← mul_sub, mul_div_assoc]
