import OMAStatements.S_mo_458780
import Mathlib

/-!
The modulus ω is nonnegative, bounded and monotone. For 0 < r < 1,
∫_{(0,√r]} ω(t)/t ≥ ∫_{(r,√r]} ω(r)/t = ω(r) (log √r - log r) = ω(r) log(1/r) / 2.
The bound on increments follows since |f x - f y| ≤ ω(r). The limit follows by squeezing
0 ≤ ω(r) log(1/r) ≤ 2 F(√r), with F(u) = ∫_{(0,u]} ω(t)/t continuous at 0 and F(0) = 0.
-/

open Filter Topology Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_458780.main := by
  intro X _ s f ⟨M, hM⟩ hint
  have hbdd : ∀ r, BddAbove (insert (0 : ℝ)
      {a | ∃ x ∈ s, ∃ y ∈ s, dist x y ≤ r ∧ a = |f x - f y|}) := fun r => ⟨max 0 (2 * M), by
    rintro a (rfl | ⟨x, hx, y, hy, -, rfl⟩)
    · exact le_max_left _ _
    · obtain ⟨h1, h2⟩ := abs_le.1 (hM x hx)
      obtain ⟨h3, h4⟩ := abs_le.1 (hM y hy)
      exact le_max_of_le_right (abs_le.2 ⟨by linarith, by linarith⟩)⟩
  have hnn : ∀ r, 0 ≤ OMA.S_mo_458780.modulus s f r := fun r => by
    unfold OMA.S_mo_458780.modulus
    exact le_csSup (hbdd r) (mem_insert _ _)
  have hle : ∀ r, ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ r → |f x - f y| ≤ OMA.S_mo_458780.modulus s f r :=
    fun r x hx y hy h => by
      unfold OMA.S_mo_458780.modulus
      exact le_csSup (hbdd r) (mem_insert_of_mem _ ⟨x, hx, y, hy, h, rfl⟩)
  have hmono : ∀ r r', r ≤ r' →
      OMA.S_mo_458780.modulus s f r ≤ OMA.S_mo_458780.modulus s f r' := fun r r' h => by
    unfold OMA.S_mo_458780.modulus
    exact csSup_le_csSup (hbdd r') (insert_nonempty _ _)
      (insert_subset_insert fun a ⟨x, hx, y, hy, hd, ha⟩ => ⟨x, hx, y, hy, hd.trans h, ha⟩)
  have hp1 : ∀ r : ℝ, 0 < r → r < 1 →
      OMA.S_mo_458780.modulus s f r * Real.log (1 / r) ≤
        2 * ∫ t in Ioc (0 : ℝ) (Real.sqrt r), OMA.S_mo_458780.modulus s f t / t := by
    intro r hr hr1
    have hq : 0 < √r := Real.sqrt_pos.2 hr
    have hq1 : √r ≤ 1 := Real.sqrt_le_one.2 hr1.le
    have hrq : r < √r := (Real.lt_sqrt hr.le).2 (by nlinarith)
    have hIq : IntegrableOn (fun t => OMA.S_mo_458780.modulus s f t / t) (Ioc 0 √r) :=
      hint.mono_set (Ioc_subset_Ioc le_rfl hq1)
    have hc : IntegrableOn (fun t => OMA.S_mo_458780.modulus s f r / t) (Ioc r √r) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      exact continuousOn_const.div continuousOn_id fun t ht => (hr.trans_le ht.1).ne'
    have s1 : ∫ t in Ioc r √r, OMA.S_mo_458780.modulus s f t / t
        ≤ ∫ t in Ioc 0 √r, OMA.S_mo_458780.modulus s f t / t :=
      setIntegral_mono_set hIq ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        div_nonneg (hnn t) ht.1.le) (Ioc_subset_Ioc_left hr.le).eventuallyLE
    have s2 : ∫ t in Ioc r √r, OMA.S_mo_458780.modulus s f r / t
        ≤ ∫ t in Ioc r √r, OMA.S_mo_458780.modulus s f t / t :=
      setIntegral_mono_on hc (hIq.mono_set (Ioc_subset_Ioc_left hr.le)) measurableSet_Ioc
        fun t ht => div_le_div_of_nonneg_right (hmono r t ht.1.le) (hr.trans ht.1).le
    have s3 : ∫ t in Ioc r √r, OMA.S_mo_458780.modulus s f r / t
        = OMA.S_mo_458780.modulus s f r * (Real.log √r - Real.log r) := by
      rw [← intervalIntegral.integral_of_le hrq.le]
      simp only [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr hq,
        Real.log_div hq.ne' hr.ne']
    have hl : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
    have hs : Real.log √r = Real.log r / 2 := Real.log_sqrt hr.le
    have key : OMA.S_mo_458780.modulus s f r * Real.log (1 / r)
        = 2 * (OMA.S_mo_458780.modulus s f r * (Real.log √r - Real.log r)) := by
      rw [hl, hs]
      ring
    rw [key]
    linarith
  refine ⟨hp1, ?_, ?_⟩
  · have hIcc : IntegrableOn (fun t => OMA.S_mo_458780.modulus s f t / t) (Icc 0 1) :=
      (integrableOn_Icc_iff_integrableOn_Ioc enorm_ne_top).2 hint
    have hc0 := (intervalIntegral.continuousOn_primitive hIcc 0 ⟨le_rfl, zero_le_one⟩).tendsto
    simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure] at hc0
    have hsq : Tendsto (fun r : ℝ => √r) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Real.continuous_sqrt.tendsto 0
        rw [Real.sqrt_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
        exact ⟨Real.sqrt_nonneg r, Real.sqrt_le_one.2 hr.2.le⟩
    have h2 : Tendsto (fun r => 2 * ∫ t in Ioc (0 : ℝ) (Real.sqrt r),
        OMA.S_mo_458780.modulus s f t / t) (𝓝[>] 0) (𝓝 0) := by
      have := (hc0.comp hsq).const_mul 2
      rw [mul_zero] at this
      exact this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      exact mul_nonneg (hnn r) (Real.log_pos (one_lt_one_div hr.1 hr.2)).le
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      exact hp1 r hr.1 hr.2
  · intro r hr hr1 x hx y hy hd
    have hlog : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hr hr1)
    exact (mul_le_mul_of_nonneg_right (hle r x hx y hy hd) hlog.le).trans (hp1 r hr hr1)
