import OMAStatements.S_mo_136735
import Mathlib

/-!
Split at one and use the two bounds separately.
Both majorants are powers whose integrals can be evaluated explicitly.
-/

open OMA.S_mo_136735 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_136735.main := by
  intro X _ _ a s M V A g ha hb hs hM hV hA hg h₁ h₂
  let f := fun t : ℝ => ‖t ^ (1 - a) • g t‖ ^ s / t
  have sp : 0 < s := by linarith
  have cp : 0 < (1 - a) * s := mul_pos (by linarith) sp
  have dp : 0 < a * s := mul_pos ha sp
  have hc : ContinuousOn f (Ioi 0) := by
    refine ContinuousOn.div (ContinuousOn.rpow_const (ContinuousOn.norm
      (ContinuousOn.smul (continuousOn_id.rpow_const ?_) hg)) ?_) continuousOn_id ?_
    · exact fun t ht => Or.inl (ne_of_gt ht)
    · exact fun _ _ => Or.inr sp.le
    · exact fun t ht => ne_of_gt ht
  have bound (U : Set ℝ) (hu : MeasurableSet U) (hu' : U ⊆ Ioi 0)
      (b C : ℝ) (hC : 0 ≤ C)
      (h : ∀ t ∈ U, t ^ (1 - a) * ‖g t‖ ≤ C * t ^ b)
      (hi : IntegrableOn (fun t : ℝ => t ^ (b * s - 1)) U) :
      IntegrableOn f U ∧ (∫ t in U, f t) ≤ C ^ s * ∫ t in U, t ^ (b * s - 1) := by
    have hm : ∀ᵐ t ∂volume.restrict U, f t ≤ C ^ s * t ^ (b * s - 1) := by
      filter_upwards [ae_restrict_mem hu] with t ht
      have ht' : 0 < t := hu' ht
      unfold f
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _),
        Real.rpow_sub_one ht'.ne', Real.rpow_mul ht'.le, ← mul_div_assoc,
        ← Real.mul_rpow hC (Real.rpow_nonneg ht'.le _)]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) (h t ht) sp.le) ht'.le
    have hi' := hi.const_mul (C ^ s)
    have hf : IntegrableOn f U := by
      refine Integrable.mono' hi' ((hc.mono hu').aestronglyMeasurable hu) ?_
      filter_upwards [hm, ae_restrict_mem hu] with t ht hu₁
      have ht' : 0 < t := hu' hu₁
      rwa [Real.norm_of_nonneg (show 0 ≤ f t by unfold f; positivity)]
    refine ⟨hf, ?_⟩
    rw [← integral_const_mul]
    exact integral_mono_ae hf hi' hm
  have hl : -1 < (1 - a) * s - 1 := by linarith
  have hr : -a * s - 1 < -1 := by linarith
  obtain ⟨il, bl⟩ := bound (Ioc 0 1) measurableSet_Ioc (fun _ h => h.1)
    (1 - a) (M * A) (by positivity)
    (fun t ht => by
      rw [mul_comm (M * A)]
      exact mul_le_mul_of_nonneg_left (h₁ t ht.1) (Real.rpow_nonneg ht.1.le _))
    (intervalIntegral.intervalIntegrable_rpow' hl).1
  obtain ⟨ir, br⟩ := bound (Ioi 1) measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)
    (-a) (M * V) (by positivity)
    (fun t ht => by
      have hp : 0 < t := lt_trans zero_lt_one ht
      rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (h₂ t hp) (Real.rpow_nonneg hp.le _))
    (integrableOn_Ioi_rpow_of_lt hr zero_lt_one)
  rw [← intervalIntegral.integral_of_le (f := fun t : ℝ => t ^ ((1 - a) * s - 1)) zero_le_one, integral_rpow (Or.inl hl),
    sub_add_cancel, Real.one_rpow, Real.zero_rpow cp.ne', sub_zero, mul_one_div] at bl
  rw [integral_Ioi_rpow_of_lt hr zero_lt_one, sub_add_cancel, Real.one_rpow,
    neg_mul, neg_div_neg_eq, mul_one_div] at br
  have eq : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    grind
  change IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), f t) ≤ _
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := disjoint_left.mpr fun _ h h' => (not_lt.mpr h.2) h'
  rw [eq, setIntegral_union hd
    measurableSet_Ioi il ir]
  exact ⟨il.union ir, add_le_add bl br⟩
