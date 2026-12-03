import OMAStatements.S_mo_39098
import Mathlib

/-!
Both relaxations fail. A compact set of `C(I, ℝ)` is uniformly equicontinuous, so a tight
sequence cannot contain paths with jumps of size one on shorter and shorter intervals.
For `QA` take Dirac masses at thin tents of height one near `0`: for fixed `t₁, t₂` the
tents eventually vanish at both points. For `QB` take the uniform mixture of `N` ramps,
each rising by one on an interval of length `1/N`: the first moment is exactly `|t₂ - t₁|`.
-/

open MeasureTheory unitInterval in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_39098.main) := by
  let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  have hB : BorelSpace C(I, ℝ) := ⟨rfl⟩
  have hev : ∀ t : I, Measurable fun f : C(I, ℝ) => f t :=
    fun t => (continuous_eval_const t).measurable
  -- Lemma E: compact sets are uniformly equicontinuous at scale one
  have hE : ∀ K : Set C(I, ℝ), IsCompact K → ∃ δ > 0, ∀ f ∈ K, ∀ s t : I,
      |(s : ℝ) - t| < δ → |f s - f t| < 1 := by
    intro K hK
    by_contra hcon
    have hc : ∀ n : ℕ, ∃ f ∈ K, ∃ s t : I,
        |(s : ℝ) - t| < 1 / ((n : ℝ) + 1) ∧ 1 ≤ |f s - f t| := by
      intro n
      by_contra hn
      apply hcon
      refine ⟨1 / ((n : ℝ) + 1), by positivity, fun f hf s t hst => ?_⟩
      by_contra h1
      exact hn ⟨f, hf, s, t, hst, not_lt.mp h1⟩
    choose f hfK s t hst hft using hc
    obtain ⟨g, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hfK
    have hgu := CompactSpace.uniformContinuous_of_continuous g.continuous
    rw [Metric.uniformContinuous_iff] at hgu
    obtain ⟨η, hη, hgη⟩ := hgu (1 / 3) (by norm_num)
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨M, hM⟩ := hlim (1 / 3) (by norm_num)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
    have hk1 : dist (f (φ (max M m))) g < 1 / 3 := hM (max M m) (le_max_left _ _)
    have hk2 : 1 / ((φ (max M m) : ℝ) + 1) < η := by
      have hmk : (m : ℝ) ≤ φ (max M m) :=
        Nat.cast_le.mpr ((le_max_right M m).trans (hφ.id_le _))
      calc 1 / ((φ (max M m) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
        _ < η := hm
    have e1 : |f (φ (max M m)) (s (φ (max M m))) - g (s (φ (max M m)))| < 1 / 3 := by
      have := (ContinuousMap.dist_apply_le_dist (f := f (φ (max M m))) (g := g)
        (s (φ (max M m)))).trans_lt hk1
      rwa [Real.dist_eq] at this
    have e2 : |f (φ (max M m)) (t (φ (max M m))) - g (t (φ (max M m)))| < 1 / 3 := by
      have := (ContinuousMap.dist_apply_le_dist (f := f (φ (max M m))) (g := g)
        (t (φ (max M m)))).trans_lt hk1
      rwa [Real.dist_eq] at this
    have e3 : |g (s (φ (max M m))) - g (t (φ (max M m)))| < 1 / 3 := by
      have hd : dist (s (φ (max M m))) (t (φ (max M m))) < η := by
        rw [Subtype.dist_eq, Real.dist_eq]
        exact (hst _).trans hk2
      have := hgη hd
      rwa [Real.dist_eq] at this
    have h1 := hft (φ (max M m))
    rw [abs_lt] at e1 e2 e3
    rcases abs_cases (f (φ (max M m)) (s (φ (max M m))) - f (φ (max M m)) (t (φ (max M m))))
      with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h1 <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  have hhalf : (0 : ENNReal) < 1 / 2 := ENNReal.half_pos one_ne_zero
  have hnhalf : ¬ ((1 : ENNReal) ≤ 1 / 2) :=
    not_le.mpr (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)
  intro h
  rcases h with hA | hB'
  · -- Part A
    obtain ⟨hfun, hh⟩ : ∃ hfun : ℕ → C(I, ℝ), ∀ n t,
        hfun n t = max 0 (1 - |((n : ℝ) + 1) * (t : ℝ) - 1|) :=
      ⟨fun n => ⟨fun t => max 0 (1 - |((n : ℝ) + 1) * (t : ℝ) - 1|), by fun_prop⟩,
        fun _ _ => rfl⟩
    have hfun0 : ∀ n, hfun n 0 = 0 := by
      intro n
      rw [hh]
      norm_num
    have hz : ∀ t : I, ∀ n : ℕ, Nat.ceil (2 / (t : ℝ)) ≤ n → hfun n t = 0 := by
      intro t n hn
      rcases eq_or_lt_of_le t.2.1 with h0 | h0
      · rw [hh, ← h0]
        norm_num
      · have h2 : 2 / (t : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        rw [div_le_iff₀ h0] at h2
        have e : ((n : ℝ) + 1) * t = n * t + t := by ring
        rw [hh]
        apply max_eq_left
        rw [abs_of_nonneg (by linarith)]
        linarith
    obtain ⟨muA, hmuA⟩ : ∃ mu : ℕ → Measure C(I, ℝ), ∀ n, mu n = Measure.dirac (hfun n) :=
      ⟨_, fun _ => rfl⟩
    have hprobA : ∀ n, IsProbabilityMeasure (muA n) := by
      intro n
      rw [hmuA]
      infer_instance
    have hT0 : OMA.S_mo_39098.TightAtZero muA := by
      simp only [OMA.S_mo_39098.TightAtZero]
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε _
      refine ⟨{0}, isCompact_singleton, ?_⟩
      simp only [Set.forall_mem_range]
      intro n
      rw [hmuA, Measure.map_dirac' (hev 0), hfun0,
        Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
    have hMA : ∀ t1 t2 : I, ∃ n0 : ℕ, ∀ n ≥ n0, OMA.S_mo_39098.MomentBound muA 1 2 1 n t1 t2 := by
      intro t1 t2
      refine ⟨Nat.ceil (2 / (t1 : ℝ)) + Nat.ceil (2 / (t2 : ℝ)), fun n hn => ?_⟩
      unfold OMA.S_mo_39098.MomentBound
      rw [hmuA, lintegral_dirac, hz t1 n (by omega), hz t2 n (by omega)]
      simp
    have hT := hA muA hprobA 1 2 1 zero_le_one one_lt_two one_pos hT0 hMA
    unfold OMA.S_mo_39098.Tight at hT
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT
    obtain ⟨K, hK, hKμ⟩ := hT (1 / 2) hhalf
    obtain ⟨δ, hδ, hKδ⟩ := hE K hK
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnot : hfun n ∈ Kᶜ := by
      intro hmem
      obtain ⟨s, hs⟩ : ∃ s : I, (s : ℝ) = 1 / ((n : ℝ) + 1) :=
        ⟨⟨1 / ((n : ℝ) + 1), by positivity, by rw [div_le_one hNpos]; linarith⟩, rfl⟩
      have hv : hfun n s = 1 := by
        rw [hh, hs, mul_one_div_cancel hNpos.ne']
        norm_num
      have := hKδ _ hmem s 0 (by
        rw [hs, Set.Icc.coe_zero, sub_zero, abs_of_pos (by positivity)]
        exact hn)
      rw [hv, hfun0] at this
      norm_num at this
    have hm := hKμ (muA n) ⟨n, rfl⟩
    rw [hmuA, Measure.dirac_apply_of_mem hnot] at hm
    exact hnhalf hm
  · -- Part B
    obtain ⟨ramp, hr⟩ : ∃ ramp : ℕ → ℕ → C(I, ℝ), ∀ N k t,
        ramp N k t = max 0 (min 1 ((N : ℝ) * (t : ℝ) - k)) :=
      ⟨fun N k => ⟨fun t => max 0 (min 1 ((N : ℝ) * (t : ℝ) - k)), by fun_prop⟩,
        fun _ _ _ => rfl⟩
    have hr0 : ∀ N k, ramp N k 0 = 0 := by
      intro N k
      rw [hr, Set.Icc.coe_zero, mul_zero, zero_sub]
      apply max_eq_left
      exact min_le_of_right_le (neg_nonpos.mpr (Nat.cast_nonneg k))
    have hkey : ∀ x : ℝ, 0 ≤ x → ∀ m : ℕ,
        ∑ k ∈ Finset.range m, max 0 (min 1 (x - k)) = min x m := by
      intro x hx m
      induction m with
      | zero => rw [Finset.sum_range_zero, Nat.cast_zero, min_eq_right hx]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ]
        have := Nat.cast_nonneg (α := ℝ) m
        simp only [min_def, max_def]
        split_ifs <;> linarith
    have hsum : ∀ N : ℕ, ∀ t1 t2 : I, (t1 : ℝ) ≤ t2 →
        ∑ k ∈ Finset.range N, |ramp N k t2 - ramp N k t1| = N * ((t2 : ℝ) - t1) := by
      intro N t1 t2 h12
      have hmono : ∀ k, ramp N k t1 ≤ ramp N k t2 := by
        intro k
        rw [hr, hr]
        have : (N : ℝ) * t1 ≤ N * t2 := mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg N)
        exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
      rw [Finset.sum_congr rfl (fun k _ => abs_of_nonneg (sub_nonneg.mpr (hmono k))),
        Finset.sum_sub_distrib]
      simp only [hr]
      rw [hkey _ (mul_nonneg (Nat.cast_nonneg N) t2.2.1) N,
        hkey _ (mul_nonneg (Nat.cast_nonneg N) t1.2.1) N,
        min_eq_left (mul_le_of_le_one_right (Nat.cast_nonneg N) t2.2.2),
        min_eq_left (mul_le_of_le_one_right (Nat.cast_nonneg N) t1.2.2)]
      ring
    have hS : ∀ n : ℕ, ∀ t1 t2 : I, ∑ k ∈ Finset.range (n + 1),
        |ramp (n + 1) k t2 - ramp (n + 1) k t1| = ((n + 1 : ℕ) : ℝ) * |(t2 : ℝ) - t1| := by
      intro n t1 t2
      rcases le_total (t1 : ℝ) t2 with h | h
      · rw [hsum _ _ _ h, abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [Finset.sum_congr rfl
          (fun k _ => abs_sub_comm (ramp (n + 1) k t2) (ramp (n + 1) k t1)),
          hsum _ _ _ h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    have hc0 : ∀ n : ℕ, ((n + 1 : ℕ) : ENNReal) ≠ 0 :=
      fun n => Nat.cast_ne_zero.mpr n.succ_ne_zero
    have hct : ∀ n : ℕ, ((n + 1 : ℕ) : ENNReal) ≠ ⊤ := fun n => ENNReal.natCast_ne_top _
    obtain ⟨muB, hmuB⟩ : ∃ mu : ℕ → Measure C(I, ℝ), ∀ n, mu n =
        ((n + 1 : ℕ) : ENNReal)⁻¹ • ∑ k ∈ Finset.range (n + 1), Measure.dirac (ramp (n + 1) k) :=
      ⟨_, fun _ => rfl⟩
    have hprobB : ∀ n, IsProbabilityMeasure (muB n) := by
      intro n
      constructor
      rw [hmuB, Measure.smul_apply, Measure.finsetSum_apply]
      simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        smul_eq_mul]
      exact ENNReal.inv_mul_cancel (hc0 n) (hct n)
    have hT0 : OMA.S_mo_39098.TightAtZero muB := by
      simp only [OMA.S_mo_39098.TightAtZero]
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε _
      refine ⟨{0}, isCompact_singleton, ?_⟩
      simp only [Set.forall_mem_range]
      intro n
      have h0 : ∑ k ∈ Finset.range (n + 1), Measure.dirac (ramp (n + 1) k)
          ((fun f : C(I, ℝ) => f 0) ⁻¹' {0}ᶜ) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          rw [Measure.dirac_apply' _ ((measurableSet_singleton _).compl.preimage (hev 0))]
          simp [hr0]
      rw [Measure.map_apply (hev 0) (measurableSet_singleton _).compl, hmuB, Measure.smul_apply,
        Measure.finsetSum_apply, h0, smul_zero]
      exact zero_le
    have hMB : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ t1 t2 : I, OMA.S_mo_39098.MomentBound muB 1 1 1 n t1 t2 := by
      refine ⟨0, fun n _ t1 t2 => ?_⟩
      unfold OMA.S_mo_39098.MomentBound
      have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [hmuB, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
      simp only [lintegral_dirac, Real.rpow_one, one_mul]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
        ← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_inv_of_pos hNpos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le)]
      apply ENNReal.ofReal_le_ofReal
      rw [hS n t1 t2, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    have hT := hB' muB hprobB 1 1 zero_le_one one_pos hT0 hMB
    unfold OMA.S_mo_39098.Tight at hT
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT
    obtain ⟨K, hK, hKμ⟩ := hT (1 / 2) hhalf
    obtain ⟨δ, hδ, hKδ⟩ := hE K hK
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hall : ∀ k ∈ Finset.range (n + 1), Measure.dirac (ramp (n + 1) k) Kᶜ = 1 := by
      intro k hk
      apply Measure.dirac_apply_of_mem
      intro hmem
      have h1 : k + 1 ≤ n + 1 := Finset.mem_range.mp hk
      have hk' : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast h1
      obtain ⟨s, hs⟩ : ∃ s : I, (s : ℝ) = k / ((n : ℝ) + 1) :=
        ⟨⟨k / ((n : ℝ) + 1), by positivity, by rw [div_le_one hNpos]; linarith⟩, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t : I, (t : ℝ) = (k + 1) / ((n : ℝ) + 1) :=
        ⟨⟨(k + 1) / ((n : ℝ) + 1), by positivity, by rw [div_le_one hNpos]; linarith⟩, rfl⟩
      have hsv : ramp (n + 1) k s = 0 := by
        rw [hr, hs, Nat.cast_add_one, mul_div_cancel₀ _ hNpos.ne', sub_self,
          min_eq_right zero_le_one, max_self]
      have htv : ramp (n + 1) k t = 1 := by
        rw [hr, ht, Nat.cast_add_one, mul_div_cancel₀ _ hNpos.ne', add_sub_cancel_left,
          min_self, max_eq_right zero_le_one]
      have hd : |(t : ℝ) - s| < δ := by
        have e : (t : ℝ) - s = 1 / ((n : ℝ) + 1) := by
          rw [ht, hs]
          ring
        rw [e, abs_of_pos (by positivity)]
        exact hn
      have := hKδ _ hmem t s hd
      rw [htv, hsv] at this
      norm_num at this
    have hm := hKμ (muB n) ⟨n, rfl⟩
    rw [hmuB, Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_congr rfl hall,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul,
      ENNReal.inv_mul_cancel (hc0 n) (hct n)] at hm
    exact hnhalf hm
