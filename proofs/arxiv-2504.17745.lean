import OMAStatements.S_arxiv_2504_17745
import Mathlib

/-!
With S = low + high, S' ≤ -c S + c low. The function
G s = e^{c (s - t)} S s - c ∫_0^s e^{c (x - t)} low x dx has G' ≤ 0 on (0, t) and is continuous
on [0, t], so G t ≤ G 0, which together with low t ≥ 0 gives the first bound. For the second,
low ≤ M := sSup (low '' (0, t)) on (0, t), M ≥ 0, and c ∫_0^t e^{c (s - t)} ds = 1 - e^{-c t}.
-/

open Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_17745.main := by
  intro low high c t hc ht hlow hhigh hl0 hd hS
  have hecont : Continuous fun s => Real.exp (c * (s - t)) := by fun_prop
  have hint_c : ContinuousOn (fun s => Real.exp (c * (s - t)) * low s) (Icc 0 t) :=
    hecont.continuousOn.mul hlow
  have hcU : ContinuousOn (fun s => Real.exp (c * (s - t)) * low s) (uIcc 0 t) := by
    rw [uIcc_of_le ht.le]
    exact hint_c
  have hIntOn : IntegrableOn (fun s => Real.exp (c * (s - t)) * low s) (uIcc 0 t) := by
    rw [uIcc_of_le ht.le]
    exact hint_c.integrableOn_Icc
  have hP := intervalIntegral.continuousOn_primitive_interval hIntOn
  rw [uIcc_of_le ht.le] at hP
  have hGc : ContinuousOn (fun s => Real.exp (c * (s - t)) * (low s + high s) -
      c * ∫ x in 0..s, Real.exp (c * (x - t)) * low x) (Icc 0 t) :=
    (hecont.continuousOn.mul (hlow.add hhigh)).sub (continuousOn_const.mul hP)
  have hG : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s => Real.exp (c * (s - t)) * (low s + high s) -
      c * ∫ x in 0..s, Real.exp (c * (x - t)) * low x)
      (Real.exp (c * (s - t)) * (c * 1) * (low s + high s) +
        Real.exp (c * (s - t)) * deriv (fun u => low u + high u) s -
        c * (Real.exp (c * (s - t)) * low s)) s := by
    intro s hs
    have he : HasDerivAt (fun s => Real.exp (c * (s - t))) (Real.exp (c * (s - t)) * (c * 1)) s :=
      (((hasDerivAt_id' s).sub_const t).const_mul c).exp
    have hSd := (hd s hs).hasDerivAt
    have hII : IntervalIntegrable (fun s => Real.exp (c * (s - t)) * low s) volume 0 s := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs.1.le]
      exact hint_c.mono (Icc_subset_Icc le_rfl hs.2.le)
    have hPd := intervalIntegral.integral_hasDerivAt_right hII
      ((hint_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hint_c.continuousAt (Icc_mem_nhds hs.1 hs.2))
    exact (he.mul hSd).sub (hPd.const_mul c)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hGc
    (by
      rw [interior_Icc]
      exact fun s hs => (hG s hs).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Icc]
      intro s hs
      rw [(hG s hs).deriv]
      have := mul_le_mul_of_nonneg_left (hS s hs) (Real.exp_pos (c * (s - t))).le
      linarith)
  have hGt : Real.exp (c * (t - t)) * (low t + high t) -
      c * (∫ x in 0..t, Real.exp (c * (x - t)) * low x) ≤
      Real.exp (c * (0 - t)) * (low 0 + high 0) -
      c * ∫ x in 0..0, Real.exp (c * (x - t)) * low x :=
    hanti (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht.le
  rw [sub_self, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, mul_zero,
    sub_zero, zero_sub, mul_neg] at hGt
  have hlt := hl0 t (right_mem_Icc.2 ht.le)
  refine ⟨by linarith, ?_⟩
  have hbdd : BddAbove (low '' Ioo 0 t) :=
    (isCompact_Icc.bddAbove_image hlow).mono (image_mono Ioo_subset_Icc_self)
  have hle : ∀ s ∈ Ioo 0 t, low s ≤ sSup (low '' Ioo 0 t) :=
    fun s hs => le_csSup hbdd (mem_image_of_mem low hs)
  have hM0 : 0 ≤ sSup (low '' Ioo 0 t) :=
    le_trans (hl0 (t / 2) ⟨by linarith, by linarith⟩) (hle (t / 2) ⟨by linarith, by linarith⟩)
  have hd2 : ∀ x ∈ uIcc 0 t, HasDerivAt (fun x => Real.exp (c * (x - t)) / c)
      (Real.exp (c * (x - t))) x := fun x _ =>
    ((((hasDerivAt_id' x).sub_const t).const_mul c).exp.div_const c).congr_deriv
      (by rw [mul_one, mul_div_assoc, div_self hc.ne', mul_one])
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hecont.intervalIntegrable 0 t)
  rw [sub_self, mul_zero, Real.exp_zero, zero_sub, mul_neg] at hI
  have hmono : ∫ s in 0..t, Real.exp (c * (s - t)) * low s ≤
      ∫ s in 0..t, Real.exp (c * (s - t)) * sSup (low '' Ioo 0 t) :=
    intervalIntegral.integral_mono_on_of_le_Ioo ht.le (hcU.intervalIntegrable (μ := volume))
    ((hecont.mul continuous_const).intervalIntegrable 0 t)
    (fun s hs => mul_le_mul_of_nonneg_left (hle s hs) (Real.exp_pos (c * (s - t))).le)
  rw [intervalIntegral.integral_mul_const, hI] at hmono
  have h3 := mul_le_mul_of_nonneg_left hmono hc.le
  have h4 : c * ((1 / c - Real.exp (-(c * t)) / c) * sSup (low '' Ioo 0 t)) =
      sSup (low '' Ioo 0 t) - Real.exp (-(c * t)) * sSup (low '' Ioo 0 t) := by
    linear_combination (1 - Real.exp (-(c * t))) * sSup (low '' Ioo 0 t) *
      (mul_inv_cancel₀ hc.ne')
  have h5 : 0 ≤ Real.exp (-(c * t)) * sSup (low '' Ioo 0 t) :=
    mul_nonneg (Real.exp_pos _).le hM0
  linarith
