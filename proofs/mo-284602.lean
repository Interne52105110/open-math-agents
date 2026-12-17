import OMAStatements.S_mo_284602
import Mathlib

/-!
The cusp function fills the puncture using boundedness. Pull back the
Taylor series on the disk and recover the value at zero by taking limits.
-/

open OMA.S_mo_284602 Filter Function.Periodic in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_284602.main := by
  have pos : ∀ᶠ z : ℂ in comap Complex.im atTop, 0 < z.im :=
    tendsto_comap.eventually (eventually_gt_atTop 0)
  have mem (z : ℂ) (hz : 0 < z.im) : qParam 1 z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_qParam_lt_one one_pos hz
  have inv (q : ℂ) (hq : q ∈ Metric.ball (0 : ℂ) 1) (hne : q ≠ 0) :
      ∃ z : ℂ, 0 < z.im ∧ qParam 1 z = q := by
    have e := qParam_right_inv (h := 1) one_ne_zero hne
    refine ⟨_, (norm_qParam_lt_iff one_pos 0 _).mp ?_, e⟩
    rw [e]
    simpa [Metric.mem_ball] using hq
  have lim (F : ℂ → ℂ) (h : DifferentiableOn ℂ F (Metric.ball 0 1)) :
      Tendsto (F ∘ qParam 1) (comap Complex.im atTop) (𝓝 (F 0)) :=
    (h.differentiableAt (Metric.ball_mem_nhds _ one_pos)).continuousAt.tendsto.comp
      ((qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds)
  constructor
  · intro f
    constructor
    · rintro ⟨hp,hd,hb⟩
      refine ⟨cuspFunction 1 f, ?_, funext fun z => (eq_cuspFunction one_ne_zero hp z).symm⟩
      intro q hq
      apply DifferentiableAt.differentiableWithinAt
      by_cases h : q = 0
      · subst q
        exact differentiableAt_cuspFunction_zero one_pos hp
          (pos.mono fun z hz => hd z hz) hb
      obtain ⟨z,hz,rfl⟩ := inv q hq h
      exact differentiableAt_cuspFunction one_ne_zero hp (hd z hz)
    · rintro ⟨F,hF,rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro z
        simp [qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]
      · intro z hz
        exact (hF.differentiableAt (Metric.isOpen_ball.mem_nhds (mem z hz))).comp z
          (differentiable_qParam z)
      · have d : ZeroAtFilter (comap Complex.im atTop)
            ((F ∘ qParam 1) - Function.const ℂ (F 0)) := by
          simpa [ZeroAtFilter, Pi.sub_def, Function.const_def] using
            (lim F hF).sub (tendsto_const_nhds (x := F 0))
        simpa using d.boundedAtFilter.add (const_boundedAtFilter _ (F 0))
  · intro F hF
    refine ⟨lim F hF, ?_, ?_⟩
    · intro z hz
      simpa only [sub_zero, smul_eq_mul, mul_assoc] using
        Complex.hasSum_taylorSeries_on_ball hF (mem z hz)
    · intro G hG h q hq
      by_cases h0 : q = 0
      · subst q
        have he : F =ᶠ[𝓝[≠] (0 : ℂ)] G := by
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)]
            with w hw hw'
          obtain ⟨z,hz,rfl⟩ := inv w hw' hw
          exact h z hz
        have cont (H : ℂ → ℂ) (d : DifferentiableOn ℂ H (Metric.ball 0 1)) :
            Tendsto H (𝓝[≠] 0) (𝓝 (H 0)) :=
          (d.differentiableAt (Metric.ball_mem_nhds _ one_pos)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        exact tendsto_nhds_unique ((cont F hF).congr' he) (cont G hG)
      obtain ⟨z,hz,rfl⟩ := inv q hq h0
      exact h z hz

