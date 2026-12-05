import OMAStatements.S_mo_398222
import Mathlib

/-!
Part 2: y = A sin t, p = A cos t are constant in space, so the energy terms vanish and the
moments are A sin t * ∫ v and A cos t * ∫ v, whose derivatives are the required ones.
Part 1: testing with v = 1 gives moments m_y, m_p with m_y' = m_p, m_p' = -m_y on (0, π/2),
m_y(0) = 0 and m_p(π/2) = vol Ω > 0. The function m_y cos - m_p sin has zero derivative, so by
the mean value theorem its values at 0 and π/2 agree: 0 = -vol Ω, a contradiction.
-/

open OMA.S_mo_398222 Real Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_398222.main := by
  intro n _ Ω hΩo hΩne hΩb d _ T f g
  refine ⟨?_, fun A => ?_⟩
  · rintro ⟨y, p, h0, -, hsol⟩
    obtain ⟨hcy, hcp, hder⟩ := hsol (fun _ => 1) contDiff_const
    have hE0 : ∀ u : Space n → ℝ, energy Ω u (fun _ => 1) = 0 := by
      intro u
      simp [energy]
    have hy' : ∀ t ∈ Ioo 0 T, HasDerivAt (moment Ω y (fun _ => 1))
        (moment Ω p (fun _ => 1) t) t := by
      intro t ht
      have h1 := (hder t ht).1
      rw [hE0, mul_zero, sub_zero] at h1
      exact h1
    have hp' : ∀ t ∈ Ioo 0 T, HasDerivAt (moment Ω p (fun _ => 1))
        (-moment Ω y (fun _ => 1) t) t := by
      intro t ht
      have h1 := (hder t ht).2
      rw [hE0, mul_zero, add_zero] at h1
      refine h1.congr_deriv ?_
      simp only [moment, g, mul_one, integral_neg]
    have hT : (0 : ℝ) < T := by
      show (0 : ℝ) < π / 2
      positivity
    have hEc : ContinuousOn (fun s => moment Ω y (fun _ => 1) s * cos s -
        moment Ω p (fun _ => 1) s * sin s) (Icc 0 T) :=
      (hcy.mul continuous_cos.continuousOn).sub (hcp.mul continuous_sin.continuousOn)
    have hEd : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => moment Ω y (fun _ => 1) s * cos s -
        moment Ω p (fun _ => 1) s * sin s) 0 s := by
      intro s hs
      refine (((hy' s hs).mul (hasDerivAt_cos s)).sub
        ((hp' s hs).mul (hasDerivAt_sin s))).congr_deriv ?_
      ring
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope _ (fun _ => (0 : ℝ)) hT hEc hEd
    have hy0 : moment Ω y (fun _ => 1) 0 = 0 := by
      unfold moment
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [(h0 x hx).1]
    have hpT : moment Ω p (fun _ => 1) T = volume.real Ω := by
      unfold moment
      rw [setIntegral_congr_fun hΩo.measurableSet (g := fun _ => (1 : ℝ))
        (fun x hx => by simp [(h0 x hx).2]), setIntegral_const, smul_eq_mul, mul_one]
    have hvol : 0 < volume.real Ω :=
      ENNReal.toReal_pos (hΩo.measure_pos volume hΩne).ne' hΩb.measure_lt_top.ne
    have hcT : cos T = 0 := cos_pi_div_two
    have hsT : sin T = 1 := sin_pi_div_two
    have hTne : T - 0 ≠ 0 := by
      rw [sub_zero]
      exact hT.ne'
    rw [eq_div_iff hTne] at hc
    simp only [hy0, hpT, hcT, hsT, cos_zero, sin_zero] at hc
    linarith
  · unfold NeumannSolution
    refine ⟨fun x _ => ⟨by simp, by simp [T]⟩, fun t _ => ⟨contDiffOn_const, contDiffOn_const⟩,
      fun v _ => ?_⟩
    have hE : ∀ c : ℝ, energy Ω (fun _ => c) v = 0 := by
      intro c
      simp [energy]
    have hm : ∀ h : ℝ → ℝ, moment Ω (fun t _ => A * h t) v =
        fun t => (A * ∫ x in Ω, v x) * h t := by
      intro h
      funext t
      simp only [moment]
      rw [integral_const_mul]
      ring
    refine ⟨?_, ?_, fun t _ => ⟨?_, ?_⟩⟩
    · rw [hm sin]
      exact (continuous_const.mul continuous_sin).continuousOn
    · rw [hm cos]
      exact (continuous_const.mul continuous_cos).continuousOn
    · rw [hm sin, hE, mul_zero, sub_zero]
      refine ((hasDerivAt_sin t).const_mul (A * ∫ x in Ω, v x)).congr_deriv ?_
      exact (by ring : (A * ∫ x in Ω, v x) * cos t = A * cos t * ∫ x in Ω, v x).trans
        (integral_const_mul (μ := volume.restrict Ω) (A * cos t) v).symm
    · rw [hm cos, hE, mul_zero, add_zero]
      refine ((hasDerivAt_cos t).const_mul (A * ∫ x in Ω, v x)).congr_deriv ?_
      exact (by ring : (A * ∫ x in Ω, v x) * -sin t = -(A * sin t) * ∫ x in Ω, v x).trans
        (integral_const_mul (μ := volume.restrict Ω) (-(A * sin t)) v).symm
