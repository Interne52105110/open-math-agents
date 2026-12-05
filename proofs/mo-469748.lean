import OMAStatements.S_mo_469748
import Mathlib

/-!
Parts 1 and 2 are direct computations (`1 - w t = exp t * w t`).
Part 3: a coupling must move at least the mass `w s - w t` from `[0,1]` to `[2,3]`, at cost `≥ 1`.
Part 4: by part 3, `(∫_s^t m)^2 ≥ (t - s)/16`, so splitting `[1/4,3/4]` into `N` pieces gives
`(∫ m)^2 ≥ N/32` for every `N`, which is absurd.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_469748.main := by
  have hbw : ∀ s : ℝ, 0 < OMA.S_mo_469748.bandWeight s ∧ OMA.S_mo_469748.bandWeight s < 1 := by
    intro s
    unfold OMA.S_mo_469748.bandWeight
    have h1 : 1 < 1 + Real.exp s := by linarith [Real.exp_pos s]
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ h1⟩
  have hkey : ∀ s : ℝ, 1 - OMA.S_mo_469748.bandWeight s =
      Real.exp s * OMA.S_mo_469748.bandWeight s := by
    intro s
    unfold OMA.S_mo_469748.bandWeight
    have h : (1 + Real.exp s) ≠ 0 := by positivity
    linear_combination (-1 : ℝ) * mul_inv_cancel₀ h
  have mL : MeasurableSet OMA.S_mo_469748.leftBand := measurableSet_Icc
  have mR : MeasurableSet OMA.S_mo_469748.rightBand := measurableSet_Icc
  have hL1 : volume OMA.S_mo_469748.leftBand = 1 := by
    simp [OMA.S_mo_469748.leftBand, Real.volume_Icc]
  have hR1 : volume OMA.S_mo_469748.rightBand = 1 := by
    rw [OMA.S_mo_469748.rightBand, Real.volume_Icc]
    norm_num
  have hLsub : OMA.S_mo_469748.leftBand ⊆ OMA.S_mo_469748.rightBandᶜ := by
    intro z hz hz'
    have a : z ∈ Icc (0:ℝ) 1 := hz
    have b : z ∈ Icc (2:ℝ) 3 := hz'
    linarith [a.2, b.1]
  have hLR : OMA.S_mo_469748.leftBand ∩ OMA.S_mo_469748.rightBand = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z hz => hLsub hz.1 hz.2
  have hmuL : ∀ s : ℝ, OMA.S_mo_469748.interpolant s OMA.S_mo_469748.leftBand =
      ENNReal.ofReal (OMA.S_mo_469748.bandWeight s) := by
    intro s
    simp only [OMA.S_mo_469748.interpolant, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply mL]
    rw [inter_self, hLR, measure_empty, hL1, mul_one, mul_zero, add_zero]
  have hmuRc : ∀ t : ℝ, OMA.S_mo_469748.interpolant t OMA.S_mo_469748.rightBandᶜ =
      ENNReal.ofReal (OMA.S_mo_469748.bandWeight t) := by
    intro t
    simp only [OMA.S_mo_469748.interpolant, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply mR.compl]
    rw [Set.inter_eq_right.mpr hLsub, compl_inter_self, measure_empty, hL1, mul_one, mul_zero,
      add_zero]
  have h3 : ∀ s t : ℝ, s ≤ t → ENNReal.ofReal (OMA.S_mo_469748.bandWeight s -
      OMA.S_mo_469748.bandWeight t) ≤ OMA.S_mo_469748.transportSq
        (OMA.S_mo_469748.interpolant s) (OMA.S_mo_469748.interpolant t) := by
    intro s t _
    apply le_sInf
    rintro c ⟨π, h1, h2, rfl⟩
    have hA : π (OMA.S_mo_469748.leftBand ×ˢ (univ : Set ℝ)) =
        ENNReal.ofReal (OMA.S_mo_469748.bandWeight s) := by
      rw [← hmuL s, ← h1, Measure.map_apply measurable_fst mL, Set.prod_univ]
    have hB : π ((univ : Set ℝ) ×ˢ OMA.S_mo_469748.rightBandᶜ) =
        ENNReal.ofReal (OMA.S_mo_469748.bandWeight t) := by
      rw [← hmuRc t, ← h2, Measure.map_apply measurable_snd mR.compl, Set.univ_prod]
    have hsub : OMA.S_mo_469748.leftBand ×ˢ (univ : Set ℝ) ⊆
        (OMA.S_mo_469748.leftBand ×ˢ OMA.S_mo_469748.rightBand) ∪
          ((univ : Set ℝ) ×ˢ OMA.S_mo_469748.rightBandᶜ) := by
      rintro ⟨a, b⟩ ⟨ha, -⟩
      by_cases hb : b ∈ OMA.S_mo_469748.rightBand
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨mem_univ a, hb⟩
    have hC : π (OMA.S_mo_469748.leftBand ×ˢ OMA.S_mo_469748.rightBand) ≤
        ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂π := by
      rw [← lintegral_indicator_one (mL.prod mR)]
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ OMA.S_mo_469748.leftBand ×ˢ OMA.S_mo_469748.rightBand
      · rw [indicator_of_mem hz, Pi.one_apply, ENNReal.one_le_ofReal]
        have a1 : z.1 ∈ Icc (0:ℝ) 1 := hz.1
        have a2 : z.2 ∈ Icc (2:ℝ) 3 := hz.2
        nlinarith [a1.2, a2.1]
      · rw [indicator_of_notMem hz]
        exact zero_le
    have hD := (measure_mono (μ := π) hsub).trans (measure_union_le (μ := π) _ _)
    rw [hA, hB] at hD
    rw [ENNReal.ofReal_sub _ (hbw t).1.le, tsub_le_iff_right]
    exact hD.trans (add_le_add hC le_rfl)
  have hdiff : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      (t - s) / 16 ≤ OMA.S_mo_469748.bandWeight s - OMA.S_mo_469748.bandWeight t := by
    intro s t hs hst ht
    unfold OMA.S_mo_469748.bandWeight
    have es : 1 ≤ Real.exp s := Real.one_le_exp hs
    have et : Real.exp t ≤ 3 :=
      (Real.exp_le_exp.mpr ht).trans (by linarith [Real.exp_one_lt_d9])
    have est : Real.exp s ≤ Real.exp t := Real.exp_le_exp.mpr hst
    have e : Real.exp t = Real.exp s * Real.exp (t - s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hgrow : Real.exp s * (t - s + 1) ≤ Real.exp t := by
      rw [e]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - s)) (by positivity)
    have hP : (1 + Real.exp s) * (1 + Real.exp t) ≤ 16 := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 3 - Real.exp s)
        (by linarith : (0:ℝ) ≤ 1 + Real.exp t)]
    rw [inv_sub_inv (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hst),
      mul_nonneg (sub_nonneg.mpr es) (sub_nonneg.mpr hst)]
  refine ⟨?_, ?_, h3, ?_⟩
  · intro t x _ ht1
    by_cases hL : x ∈ OMA.S_mo_469748.leftBand
    · simp only [OMA.S_mo_469748.density, if_pos hL]
      ring
    · by_cases hR : x ∈ OMA.S_mo_469748.rightBand
      · simp only [OMA.S_mo_469748.density, if_neg hL, if_pos hR]
        rw [hkey 0, hkey 1, hkey t, Real.mul_rpow (Real.exp_pos 1).le (hbw 1).1.le,
          Real.exp_one_rpow, Real.exp_zero, one_mul]
        ring
      · simp only [OMA.S_mo_469748.density, if_neg hL, if_neg hR]
        rw [Real.zero_rpow (sub_pos.mpr ht1).ne']
        ring
  · intro t
    refine ⟨⟨?_⟩, ?_⟩
    · simp only [OMA.S_mo_469748.interpolant, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply_univ, hL1, hR1, mul_one]
      rw [← ENNReal.ofReal_add (hbw t).1.le (by linarith [(hbw t).2]), add_sub_cancel,
        ENNReal.ofReal_one]
    · simp only [OMA.S_mo_469748.interpolant, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Icc.compl]
      have e1 : (Icc (0:ℝ) 3)ᶜ ∩ OMA.S_mo_469748.leftBand = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
        have h2 : z ∈ Icc (0:ℝ) 1 := hz.2
        exact hz.1 ⟨h2.1, by linarith [h2.2]⟩
      have e2 : (Icc (0:ℝ) 3)ᶜ ∩ OMA.S_mo_469748.rightBand = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
        have h2 : z ∈ Icc (2:ℝ) 3 := hz.2
        exact hz.1 ⟨by linarith [h2.1], h2.2⟩
      rw [e1, e2, measure_empty, mul_zero, mul_zero, add_zero]
  · rintro ⟨m, hm, hmain⟩
    have hlow : ∀ s t : ℝ, 0 < s → s < t → t < 1 → (t - s) / 16 ≤ (∫ u in s..t, m u) ^ 2 := by
      intro s t hs hst ht
      have h := (h3 s t hst.le).trans (hmain s t hs hst ht).2
      rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h
      linarith [hdiff s t hs.le hst.le ht.le]
    obtain ⟨N, hN⟩ := exists_nat_gt (32 * (∫ u in (1/4 : ℝ)..(3/4), m u) ^ 2)
    have hNpos : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
    have h2N : (2 * (N:ℝ)) ≠ 0 := (mul_pos two_pos hNpos).ne'
    let a : ℕ → ℝ := fun k => 1/4 + k / (2 * N)
    have ha0 : a 0 = 1/4 := by simp [a]
    have haN : a N = 3/4 := by
      have : (N:ℝ) / (2 * N) = 1/2 := by
        rw [div_eq_iff h2N]
        ring
      simp only [a, this]
      norm_num
    have hstep : ∀ k : ℕ, a (k+1) - a k = 1 / (2 * N) := by
      intro k
      simp only [a, Nat.cast_add, Nat.cast_one]
      ring
    have hapos : ∀ k : ℕ, 1/4 ≤ a k := by
      intro k
      simp only [a]
      have : (0:ℝ) ≤ k / (2 * N) := by positivity
      linarith
    have hale : ∀ k : ℕ, k ≤ N → a k ≤ 3/4 := by
      intro k hk
      rw [← haN]
      simp only [a]
      have hk' : (k:ℝ) ≤ N := by exact_mod_cast hk
      have := div_le_div_of_nonneg_right hk' (by positivity : (0:ℝ) ≤ 2 * N)
      linarith
    have hint : ∀ k < N, IntervalIntegrable m volume (a k) (a (k+1)) := by
      intro k hk
      refine hm.mono_set (Set.uIcc_subset_uIcc ?_ ?_)
      · exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hapos k], by linarith [hale k hk.le]⟩)
      · exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hapos (k+1)], by linarith [hale (k+1) hk]⟩)
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
    rw [ha0, haN] at hsum
    set r := Real.sqrt ((1 / (2 * N)) / 16) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = (1 / (2 * N)) / 16 := Real.sq_sqrt (by positivity)
    have hI : ∀ k < N, r ≤ ∫ u in a k..a (k+1), m u := by
      intro k hk
      have hk0 : 0 < a k := by linarith [hapos k]
      have hk1 : a (k+1) < 1 := by linarith [hale (k+1) hk]
      have hlt : a k < a (k+1) := by
        have := hstep k
        have : 0 < 1 / (2 * (N:ℝ)) := by positivity
        linarith
      have hl := hlow _ _ hk0 hlt hk1
      rw [hstep k] at hl
      have hnn := (hmain _ _ hk0 hlt hk1).1
      calc r ≤ Real.sqrt ((∫ u in a k..a (k+1), m u) ^ 2) := Real.sqrt_le_sqrt hl
        _ = ∫ u in a k..a (k+1), m u := Real.sqrt_sq hnn
    have hge : (N:ℝ) * r ≤ ∫ u in (1/4 : ℝ)..(3/4), m u := by
      rw [← hsum]
      calc (N:ℝ) * r = ∑ _k ∈ Finset.range N, r := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun k hk => hI k (Finset.mem_range.mp hk)
    have e : 32 * ((N:ℝ) * r) ^ 2 = N := by
      calc 32 * ((N:ℝ) * r) ^ 2 = 32 * ((N:ℝ) ^ 2 * ((1 / (2 * N)) / 16)) := by
            rw [mul_pow, hr2]
        _ = N * (N * (N:ℝ)⁻¹) := by ring
        _ = N := by rw [mul_inv_cancel₀ hNpos.ne', mul_one]
    have hNr : 0 ≤ (N:ℝ) * r := mul_nonneg hNpos.le hr0
    nlinarith [mul_le_mul hge hge hNr (hNr.trans hge)]
