import OMAStatements.S_mo_466297
import Mathlib

/-!
Use the straight segment as a competitor. For every other curve, the norm
of its integrated velocity is bounded by the integral of the speed.
-/

open Set MeasureTheory intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_466297.main := by
  intro E _ _ _ r a b g _ ha hab hg hc y z hy hz
  let v := z - y
  let f := fun t : ℝ => y + t • v
  have hf (t : ℝ) : HasDerivAt f v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
  have hball (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖f t‖ < r := by
    have H := convex_ball (0 : E) r
      (show y ∈ Metric.ball (0 : E) r by simpa using hy)
      (show z ∈ Metric.ball (0 : E) r by simpa using hz)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [Metric.mem_ball, dist_zero_right] at H
    rwa [show f t = (1 - t) • y + t • z by unfold f v; module]
  have cf : ContinuousOn (fun t => Real.sqrt (g (f t) v)) (Icc 0 1) :=
    ((hc v).comp (fun t _ => (hf t).continuousAt.continuousWithinAt) hball).sqrt
  let S := {L : ℝ | ∃ (γ γ' : ℝ → E),
          γ 0 = y ∧ γ 1 = z ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ < r) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t) ∧
          ContinuousOn γ' (Icc 0 1) ∧
          ContinuousOn (fun t => Real.sqrt (g (γ t) (γ' t))) (Icc 0 1) ∧
          L = ∫ t in (0 : ℝ)..1, Real.sqrt (g (γ t) (γ' t))}
  let L := ∫ t in (0 : ℝ)..1, Real.sqrt (g (f t) v)
  have hL : L ∈ S := ⟨f, fun _ => v, by simp [f], by simp [f, v], hball,
    fun t _ => hf t, continuousOn_const, cf, rfl⟩
  have hi {F : Type} [NormedAddCommGroup F] {w : ℝ → F} (h : ContinuousOn w (Icc 0 1)) :
      IntervalIntegrable w volume 0 1 := by
    rw [← uIcc_of_le zero_le_one] at h
    exact h.intervalIntegrable
  rw [norm_sub_rev]
  have low : a * ‖z - y‖ ∈ lowerBounds S := by
    rintro _ ⟨γ, w, h0, h1, hm, hd, cw, cg, rfl⟩
    rw [← uIcc_of_le zero_le_one] at hd
    have he := integral_eq_sub_of_hasDerivAt hd (hi cw)
    rw [h0, h1] at he
    rw [← he]
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm zero_le_one) ha.le).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on zero_le_one (hi (continuousOn_const.mul cw.norm)) (hi cg)
    intro t ht
    have h := (hg _ (hm t ht) (w t)).1
    rw [← mul_pow] at h
    exact (Real.sqrt_sq (by positivity : 0 ≤ a * ‖w t‖)).symm.le.trans (Real.sqrt_le_sqrt h)
  refine ⟨le_csInf ⟨L, hL⟩ low, (csInf_le ⟨_, low⟩ hL).trans ?_⟩
  have hb := ha.trans_le hab
  have h := integral_mono_on zero_le_one (hi cf)
    (hi (continuousOn_const (c := b * ‖v‖))) (by
      intro t ht
      have h := (hg _ (hball t ht) v).2
      rw [← mul_pow] at h
      exact (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq (by positivity : 0 ≤ b * ‖v‖)).le)
  simpa [L, v] using h
