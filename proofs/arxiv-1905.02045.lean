import OMAStatements.S_arxiv_1905_02045
import Mathlib

/-!
Proof idea: put F(t) = (1/(2π)) log(1 - ω⁻¹ e^{-2πt}). For t ≥ 0 the point 1 - ω⁻¹ e^{-2πt}
lies in the slit plane (otherwise ω would be a real number in (0, 1]), so F is differentiable
with derivative 1/(ω e^{2πt} - 1), and F(t) → log 1 = 0 at infinity. The integrand is bounded by
C e^{-2πt} (C = 1 / min over s ∈ [0,1] of |ω - s|), hence integrable, and the fundamental theorem
of calculus on [0, ∞) gives the integral as 0 - F(0) = -(1/(2π)) log(1 - ω⁻¹).
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02045.main := by
  intro ω hω
  have hω0 : ω ≠ 0 := by simpa using hω 0 zero_le_one
  have hslit : ∀ s : ℝ, 0 < s → s ≤ 1 → (1 : ℂ) - ω⁻¹ * (s : ℂ) ∈ Complex.slitPlane := by
    intro s hs0 hs1
    rw [Complex.mem_slitPlane_iff]
    by_contra hcon
    simp only [not_or, not_lt, ne_eq, not_not] at hcon
    obtain ⟨hre, him⟩ := hcon
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at hre him
    have hu : ω⁻¹ * (s : ℂ) = (((ω⁻¹ * (s : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext (by simp only [Complex.ofReal_re]) (by simp only [Complex.ofReal_im]; linarith)
    have ha : (1 : ℝ) ≤ (ω⁻¹ * (s : ℂ)).re := by linarith
    have ha0 : (0 : ℝ) < (ω⁻¹ * (s : ℂ)).re := by linarith
    apply hω (s / (ω⁻¹ * (s : ℂ)).re) ((div_le_one₀ ha0).2 (hs1.trans ha))
    have hc : (((ω⁻¹ * (s : ℂ)).re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    rw [Complex.ofReal_div, eq_div_iff hc, ← hu, ← mul_assoc, mul_inv_cancel₀ hω0, one_mul]
  have hden : ∀ t : ℝ, 0 ≤ t → ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1 ≠ 0 := by
    intro t ht h
    apply hω (Real.exp (2 * Real.pi * t))⁻¹
      (inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity)))
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_left (by linear_combination h)
  obtain ⟨s0, hs0, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_isMinOn
    (Set.nonempty_Icc.2 zero_le_one) (f := fun s : ℝ => ‖ω - (s : ℂ)‖) (by fun_prop)
  have hd : 0 < ‖ω - (s0 : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 (hω s0 hs0.2))
  have hnorm : ∀ t : ℝ, 0 < t → ‖1 / (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1)‖ ≤
      ‖ω - (s0 : ℂ)‖⁻¹ * Real.exp (-(2 * Real.pi) * t) := by
    intro t ht
    have he : 0 < Real.exp (2 * Real.pi * t) := Real.exp_pos _
    have hinv : Real.exp (-(2 * Real.pi) * t) = (Real.exp (2 * Real.pi * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hmem : (Real.exp (2 * Real.pi * t))⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.2 he.le, inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity))⟩
    have h1 := isMinOn_iff.1 hmin _ hmem
    have hfac : ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1 =
        (Real.exp (2 * Real.pi * t) : ℂ) * (ω - (((Real.exp (2 * Real.pi * t))⁻¹ : ℝ) : ℂ)) := by
      have hc : (Real.exp (2 * Real.pi * t) : ℂ) ≠ 0 := by exact_mod_cast he.ne'
      rw [Complex.ofReal_inv, mul_sub, mul_inv_cancel₀ hc]
      ring
    rw [hfac, hinv, norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg he.le,
      one_div, mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hd h1) (inv_nonneg.2 he.le)
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => 1 / (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1)) (Set.Ioi 0) := by
    refine MeasureTheory.Integrable.mono'
      (MeasureTheory.Integrable.const_mul (exp_neg_integrableOn_Ioi 0 Real.two_pi_pos)
        ‖ω - (s0 : ℂ)‖⁻¹) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact continuousOn_const.div (by fun_prop) (fun t ht => hden t (le_of_lt ht))
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
        (Filter.Eventually.of_forall (fun t ht => ?_))
      exact hnorm t ht
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt
      (fun t : ℝ => (1 / (2 * (Real.pi : ℂ))) *
        Complex.log (1 - ω⁻¹ * (Real.exp (-(2 * Real.pi) * t) : ℂ)))
      (1 / (ω * (Real.exp (2 * Real.pi * t) : ℂ) - 1)) t := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    have he : 0 < Real.exp (2 * Real.pi * t) := Real.exp_pos _
    have hinv : Real.exp (-(2 * Real.pi) * t) = (Real.exp (2 * Real.pi * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hs := hslit (Real.exp (-(2 * Real.pi) * t)) (Real.exp_pos _)
      (by rw [hinv]; exact inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity)))
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(2 * Real.pi) * x))
        (Real.exp (-(2 * Real.pi) * t) * (-(2 * Real.pi) * 1)) t :=
      ((hasDerivAt_id' t).const_mul (-(2 * Real.pi))).exp
    have h3 := (((h1.ofReal_comp.const_mul ω⁻¹).const_sub 1).clog_real hs).const_mul
      (1 / (2 * (Real.pi : ℂ)))
    refine h3.congr_deriv ?_
    have hc : (Real.exp (2 * Real.pi * t) : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hd0 := hden t ht0
    have hs0 := Complex.slitPlane_ne_zero hs
    rw [hinv, Complex.ofReal_inv] at hs0
    rw [hinv]
    push_cast
    field_simp
  have hlim : Tendsto (fun t : ℝ => (1 / (2 * (Real.pi : ℂ))) *
      Complex.log (1 - ω⁻¹ * (Real.exp (-(2 * Real.pi) * t) : ℂ))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(2 * Real.pi) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
    have hc : Tendsto (fun t : ℝ => (1 : ℂ) - ω⁻¹ * (Real.exp (-(2 * Real.pi) * t) : ℂ))
        atTop (𝓝 1) := by
      have := (((Complex.continuous_ofReal.tendsto 0).comp hexp).const_mul ω⁻¹).const_sub 1
      simpa using this
    have hl := ((continuousAt_clog (by simp : (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp
      hc).const_mul (1 / (2 * (Real.pi : ℂ)))
    simpa using hl
  refine (MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim).trans ?_
  simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
  ring
