import OMAStatements.S_mo_277841
import Mathlib

/-!
The family jumps at the origin: `P 0` is the uniform law on `[0,1]` and `P t` is the uniform law
on `[2,3]` for `t ≠ 0`. Then `t ↦ D (P t) (P 0)` equals `0` at `0` and the nonzero constant
`D (P 1) (P 0)` elsewhere, so it is neither continuous at `0` nor has a second-order expansion.
-/

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_277841.main := by
  have hnull : ∀ a b : ℝ, 0 ≤ a → b ≤ 3 →
      volume.restrict (Set.Icc a b) (Set.Icc (0 : ℝ) 3)ᶜ = 0 := by
    intro a b ha hb
    rw [Measure.restrict_apply measurableSet_Icc.compl]
    refine measure_mono_null (fun x hx => ?_) measure_empty
    have h1 : a ≤ x := hx.2.1
    have h2 : x ≤ b := hx.2.2
    exact (hx.1 ⟨by linarith, by linarith⟩).elim
  have hprob0 : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]; norm_num⟩
  have hprob1 : IsProbabilityMeasure (volume.restrict (Set.Icc (2 : ℝ) 3)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]; norm_num⟩
  have h2 : volume.restrict (Set.Icc (2 : ℝ) 3) (Set.Icc 0 1) = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc]
    refine measure_mono_null (fun x hx => ?_) measure_empty
    have h1 : x ≤ 1 := hx.1.2
    have h2 : 2 ≤ x := hx.2.1
    exact (by linarith : False).elim
  have h3 : volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Icc 0 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]; norm_num
  obtain ⟨P, hP0, hPne⟩ : ∃ P : ℝ → Measure ℝ, P 0 = volume.restrict (Set.Icc 0 1) ∧
      ∀ t ≠ 0, P t = volume.restrict (Set.Icc 2 3) :=
    ⟨fun t => if t = 0 then volume.restrict (Set.Icc 0 1) else volume.restrict (Set.Icc 2 3),
      if_pos rfl, fun t ht => if_neg ht⟩
  have hP1 : P 1 = volume.restrict (Set.Icc 2 3) := hPne 1 one_ne_zero
  refine ⟨P, fun t => ?_, ?_, fun D hD0 hD1 => ?_⟩
  · rcases eq_or_ne t 0 with ht | ht
    · rw [ht, hP0]
      exact ⟨hprob0, Measure.absolutelyContinuous_of_le Measure.restrict_le_self,
        hnull 0 1 le_rfl (by norm_num)⟩
    · rw [hPne t ht]
      exact ⟨hprob1, Measure.absolutelyContinuous_of_le Measure.restrict_le_self,
        hnull 2 3 (by norm_num) le_rfl⟩
  · rw [hP1, hP0]
    intro h
    rw [← h, h2] at h3
    exact zero_ne_one h3
  · have hF : ∀ᶠ t in 𝓝[≠] (0 : ℝ), D (P t) (P 0) = D (P 1) (P 0) :=
      eventually_nhdsWithin_of_forall fun t ht => by rw [hPne t ht, hP1]
    refine ⟨fun hc => ?_, ?_⟩
    · have h1 : Tendsto (fun _ : ℝ => D (P 1) (P 0)) (𝓝[≠] (0 : ℝ)) (𝓝 (D (P 0) (P 0))) :=
        (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' hF
      exact hD1 ((tendsto_nhds_unique tendsto_const_nhds h1).trans hD0)
    · rintro ⟨a, b, h⟩
      have hg : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) :=
        (continuous_pow 2).tendsto' 0 0 (by norm_num)
      have h4 : Tendsto (fun t : ℝ => D (P 1) (P 0) - D (P 0) (P 0) - (a * t + b * t ^ 2))
          (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
        ((h.trans_tendsto hg).mono_left nhdsWithin_le_nhds).congr'
          (hF.mono fun t ht => by simp only [ht])
      have h5 : Tendsto (fun t : ℝ => D (P 1) (P 0) - D (P 0) (P 0) - (a * t + b * t ^ 2))
          (𝓝[≠] (0 : ℝ))
          (𝓝 (D (P 1) (P 0) - D (P 0) (P 0) - (a * 0 + b * 0 ^ 2))) :=
        ((by fun_prop : Continuous fun t : ℝ =>
          D (P 1) (P 0) - D (P 0) (P 0) - (a * t + b * t ^ 2)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have hu := tendsto_nhds_unique h5 h4
      rw [hD0] at hu
      exact hD1 (by linarith)
