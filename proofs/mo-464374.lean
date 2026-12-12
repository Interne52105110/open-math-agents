import OMAStatements.S_mo_464374
import Mathlib

/-!
Since `f` is not a.e. zero, some `t0 > 0` has `c = μ {t0 < |f|} ≠ 0`. Let `m = min c 1`. For
`p ≥ max q 1` and `t ∈ (0, t0)`, `μ {t < |f|} ^ (q / p) ≥ c ^ (q / p) ≥ m ^ (q / p) ≥ m`, so the
integral is at least `K = ∫_(0, t0) t ^ (q - 1) * m > 0`, and the functional is at least
`p ^ (1 / q) * K ^ (1 / q)`, which tends to infinity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_464374.main := by
  intro X _ μ q hq f hf
  obtain ⟨t0, ht0, hc⟩ : ∃ t0 : ℝ, 0 < t0 ∧ μ {x | t0 < |f x|} ≠ 0 := by
    by_contra hcon
    apply hf
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    have hU : μ (⋃ n : ℕ, {x | 1 / ((n:ℝ) + 1) < |f x|}) = 0 :=
      MeasureTheory.measure_iUnion_null fun n => by
        by_contra hne
        exact hcon ⟨1 / ((n:ℝ) + 1), by positivity, hne⟩
    refine MeasureTheory.measure_mono_null (fun x hx => ?_) hU
    have hx' : f x ≠ 0 := hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx')
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  have hm0 : min (μ {x | t0 < |f x|}) 1 ≠ 0 :=
    ne_of_gt (lt_min (pos_iff_ne_zero.2 hc) zero_lt_one)
  have hgm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (q - 1)) :=
    (measurable_id.pow_const (q - 1)).ennreal_ofReal
  have hpos : ∫⁻ t in Set.Ioo 0 t0, ENNReal.ofReal (t ^ (q - 1)) ≠ 0 := by
    rw [Ne, MeasureTheory.lintegral_eq_zero_iff hgm]
    intro h
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo] at h
    have h' := MeasureTheory.ae_iff.1 h
    have hsub : Set.Ioo (0:ℝ) t0 ⊆
        {a | ¬(a ∈ Set.Ioo 0 t0 → ENNReal.ofReal (a ^ (q - 1)) = (0 : ℝ → ENNReal) a)} := by
      intro t ht hnot
      exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht.1 _)).ne' (hnot ht)
    have hz : MeasureTheory.volume (Set.Ioo (0:ℝ) t0) = 0 :=
      MeasureTheory.measure_mono_null hsub h'
    rw [Real.volume_Ioo, sub_zero] at hz
    exact (ENNReal.ofReal_pos.2 ht0).ne' hz
  have hK : ∫⁻ t in Set.Ioo 0 t0, ENNReal.ofReal (t ^ (q - 1)) * min (μ {x | t0 < |f x|}) 1 ≠ 0 := by
    rw [MeasureTheory.lintegral_mul_const _ hgm]
    exact mul_ne_zero hpos hm0
  have hKle : ∀ p : ℝ, max q 1 ≤ p →
      ∫⁻ t in Set.Ioo 0 t0, ENNReal.ofReal (t ^ (q - 1)) * min (μ {x | t0 < |f x|}) 1 ≤
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p) := by
    intro p hp
    have hp0 : 0 < p := lt_of_lt_of_le one_pos (le_trans (le_max_right q 1) hp)
    have hqp : q / p ≤ 1 := (div_le_one hp0).2 (le_trans (le_max_left q 1) hp)
    have hqp0 : 0 ≤ q / p := div_nonneg hq.le hp0.le
    calc ∫⁻ t in Set.Ioo 0 t0, ENNReal.ofReal (t ^ (q - 1)) * min (μ {x | t0 < |f x|}) 1
        ≤ ∫⁻ t in Set.Ioo 0 t0, ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p) :=
          MeasureTheory.lintegral_mono_ae ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2
            (Filter.Eventually.of_forall fun t ht => by
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              calc min (μ {x | t0 < |f x|}) 1
                  = (min (μ {x | t0 < |f x|}) 1) ^ (1:ℝ) := (ENNReal.rpow_one _).symm
                _ ≤ (min (μ {x | t0 < |f x|}) 1) ^ (q / p) :=
                    ENNReal.rpow_le_rpow_of_exponent_ge (min_le_right _ _) hqp
                _ ≤ (μ {x | t0 < |f x|}) ^ (q / p) := ENNReal.rpow_le_rpow (min_le_left _ _) hqp0
                _ ≤ (μ {x | t < |f x|}) ^ (q / p) :=
                    ENNReal.rpow_le_rpow (MeasureTheory.measure_mono fun x hx => lt_trans ht.2 hx)
                      hqp0))
      _ ≤ _ := MeasureTheory.lintegral_mono_set Set.Ioo_subset_Ioi_self
  have hb : (∫⁻ t in Set.Ioo 0 t0, ENNReal.ofReal (t ^ (q - 1)) *
      min (μ {x | t0 < |f x|}) 1) ^ (1 / q) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact hK h1
    · exact absurd h2 (not_lt.2 (one_div_pos.2 hq).le)
  have hL := ENNReal.Tendsto.mul_const
    (ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_atTop (one_div_pos.2 hq)))
    (Or.inl ENNReal.top_ne_zero) (b := (∫⁻ t in Set.Ioo 0 t0, ENNReal.ofReal (t ^ (q - 1)) *
      min (μ {x | t0 < |f x|}) 1) ^ (1 / q))
  rw [ENNReal.top_mul hb] at hL
  refine tendsto_nhds_top_mono hL (Filter.eventually_atTop.2 ⟨max q 1, fun p hp => ?_⟩)
  unfold OMA.S_mo_464374.lorentzNorm
  exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (hKle p hp) (one_div_pos.2 hq).le) zero_le
