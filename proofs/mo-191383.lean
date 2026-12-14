import OMAStatements.S_mo_191383
import Mathlib

/-!
Complete the square to bound the energy by integrating the derivative
of the negative squared mode. For the exponential this is equality.
Rescale the sine and cosine integrals to the interval from zero to pi.
-/

open OMA.S_mo_191383 in
open MeasureTheory Filter Set Real intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_191383.main := by
  have modes (R : ℝ) (hr : 0 < R) :
      dirichletMode R 0 = 0 ∧ dirichletMode R R = 0 ∧
      (∫ t in (0 : ℝ)..R, dirichletMode R t ^ 2) = R / 2 ∧
      (∫ t in (0 : ℝ)..R, deriv (dirichletMode R) t ^ 2) = π ^ 2 / (2 * R) := by
    let c := π / R
    have hc : c ≠ 0 := div_ne_zero pi_ne_zero hr.ne'
    have hR : c * R = π := div_mul_cancel₀ _ hr.ne'
    have he : dirichletMode R = fun t => sin (c * t) := by
      funext t
      unfold dirichletMode c
      rw [div_mul_eq_mul_div]
    have hd : deriv (dirichletMode R) = fun t => cos (c * t) * c := by
      rw [he]
      funext t
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul c).sin.deriv
    rw [hd, he]
    refine ⟨by simp, by simp [hR], ?_, ?_⟩
    · rw [integral_comp_mul_left (fun x => sin x ^ 2) hc, mul_zero, hR, integral_sin_sq,
        sin_zero, sin_pi, smul_eq_mul]
      unfold c
      field_simp
      ring
    · simp_rw [mul_pow]
      rw [intervalIntegral.integral_mul_const, integral_comp_mul_left (fun x => cos x ^ 2) hc,
        mul_zero, hR, integral_cos_sq, sin_zero, sin_pi, smul_eq_mul]
      unfold c
      field_simp
      ring
  refine ⟨?_, ?_, modes, ?_⟩
  · intro μ u v _ hd hv hu hi
    let F (t : ℝ) := -μ * u t ^ 2
    let f (t : ℝ) := -μ * (2 * u t * v t)
    have hF (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivAt F (f t) t := by
      simpa [F, f] using ((hd t ht).pow 2).const_mul (-μ)
    have hl : Tendsto F atTop (nhds 0) := by
      simpa [F] using (hu.pow 2).const_mul (-μ)
    have hf (t : ℝ) : f t ≤ v t ^ 2 + μ ^ 2 * u t ^ 2 := by
      unfold f
      nlinarith only [sq_nonneg (v t + μ * u t)]
    have hc : ContinuousOn u (Ici 0) :=
      fun t ht => (hd t ht).continuousAt.continuousWithinAt
    have hcf : ContinuousOn f (Ici 0) :=
      continuousOn_const.mul ((continuousOn_const.mul hc).mul hv)
    have hint : IntegrableOn f (Ioi 0) := by
      apply Integrable.mono' hi ((hcf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs]
      refine abs_le.mpr ⟨?_, hf t⟩
      unfold f
      nlinarith only [sq_nonneg (v t - μ * u t)]
    have eq := integral_Ioi_of_hasDerivAt_of_tendsto' hF hint hl
    have hle := MeasureTheory.integral_mono hint hi hf
    rw [eq] at hle
    simpa [F] using hle
  · intro μ g hμ
    let u := poissonMode μ g
    have h0 : u 0 = g := by simp [u, poissonMode]
    have hd (t : ℝ) : HasDerivAt u (-μ * u t) t := by
      have h := (((hasDerivAt_id' t).const_mul (-μ)).exp.const_mul g)
      rw [show -μ * u t = g * (Real.exp (-μ * t) * (-μ * 1)) by unfold u poissonMode; ring]
      exact h
    have hu : Tendsto u atTop (nhds 0) := by
      have ht : Tendsto (fun t : ℝ => -μ * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hμ)
      unfold u poissonMode
      have h := (Real.tendsto_exp_atBot.comp ht).const_mul g
      rw [mul_zero] at h
      exact h
    have hl : Tendsto (fun t => -μ * u t ^ 2) atTop (nhds 0) := by
      simpa using (hu.pow 2).const_mul (-μ)
    have hF (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) : HasDerivAt (fun x => -μ * u x ^ 2)
        (deriv u t ^ 2 + μ ^ 2 * u t ^ 2) t := by
      rw [(hd t).deriv]
      have h := ((hd t).pow 2).const_mul (-μ)
      rw [show (-μ * u t) ^ 2 + μ ^ 2 * u t ^ 2 =
        -μ * (↑(2 : ℕ) * u t ^ (2 - 1) * (-μ * u t)) by norm_num; ring]
      exact h
    refine ⟨h0, ?_⟩
    simpa only [h0, zero_sub, neg_mul, neg_neg] using
      integral_Ioi_of_hasDerivAt_of_nonneg' hF (fun _ _ => by positivity) hl
  · intro C hC
    obtain ⟨R, hR⟩ := exists_gt (max (π ^ 2 / C) 1)
    have h1 := (le_max_right _ _).trans_lt hR
    have hr : 0 < R := by linarith
    have hp := (div_lt_iff₀ hC).mp ((le_max_left _ _).trans_lt hR)
    refine ⟨R, hr, ?_⟩
    rw [(modes R hr).2.2.1, (modes R hr).2.2.2, div_lt_iff₀ (by positivity)]
    nlinarith only [hp, mul_pos (mul_pos hC hr) (sub_pos.mpr h1)]
