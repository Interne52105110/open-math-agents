import OMAStatements.S_mo_413955
import Mathlib

/-!
Compare with integrable powers on either side of one, using the growth
bound near zero and the uniform bound at infinity.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_413955.main := by
  intro K θ ε q M A he het _ hq hM hA hm hk hsmall hlarge
  let F := fun t : ℝ => (t ^ (-(θ - ε)) * K t) ^ q / t
  have hq0 : 0 < q := by linarith
  have bound (S : Set ℝ) (hs : MeasurableSet S) (hp : ∀ t ∈ S, 0 < t)
      (C r : ℝ) (hc : 0 ≤ C) (h : ∀ t > 0, K t ≤ C * t ^ r)
      (a : ℝ) (ha : a = (-(θ - ε) + r) * q - 1)
      (hi : IntegrableOn (fun t : ℝ => t ^ a) S) :
      IntegrableOn F S ∧ (∫ t in S, F t) ≤ C ^ q * ∫ t : ℝ in S, t ^ a := by
    have le (t : ℝ) (ht : t ∈ S) : ‖F t‖ ≤ C ^ q * t ^ a := by
      have ht0 := hp t ht
      have hn := hk t ht0
      unfold F
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        _ ≤ (t ^ (-(θ - ε)) * (C * t ^ r)) ^ q / t :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left (h t ht0) (by positivity)) hq0.le) ht0.le
        _ = _ := by
          rw [mul_left_comm, ← Real.rpow_add ht0, Real.mul_rpow hc (by positivity),
            ← Real.rpow_mul ht0.le, ha, Real.rpow_sub ht0, Real.rpow_one, mul_div_assoc]
    have hg := hi.const_mul (C ^ q)
    have hf : IntegrableOn F S := by
      apply Integrable.mono' hg
      · exact (show Measurable F by unfold F; fun_prop).aestronglyMeasurable
      · exact (ae_restrict_iff' hs).2 (Filter.Eventually.of_forall le)
    refine ⟨hf, ?_⟩
    rw [← integral_const_mul]
    exact setIntegral_mono_on hf hg hs fun t ht => (show F t ≤ ‖F t‖ by rw [Real.norm_eq_abs]; exact le_abs_self _).trans (le t ht)
  have hl : -1 < ε * q - 1 := by linarith [mul_pos he hq0]
  have hr : -(θ - ε) * q - 1 < -1 := by linarith [mul_pos (sub_pos.mpr het) hq0]
  obtain ⟨hlf, hbl⟩ := bound (Ioc 0 1) measurableSet_Ioc (fun _ h => h.1)
    M θ hM hsmall (ε * q - 1) (by ring) ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      zero_le_one).mp (intervalIntegral.intervalIntegrable_rpow' hl))
  obtain ⟨hrf, hbr⟩ := bound (Ioi 1) measurableSet_Ioi (fun _ h => zero_lt_one.trans h)
    A 0 hA (by simpa using hlarge) (-(θ - ε) * q - 1) (by ring)
    (integrableOn_Ioi_rpow_of_lt hr zero_lt_one)
  have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x
    simp only [mem_Ioi, mem_union, mem_Ioc]
    grind
  change IntegrableOn F (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), F t) ≤ _
  rw [hu, setIntegral_union (s := Ioc (0 : ℝ) 1) (t := Ioi 1) (disjoint_left.mpr fun _ h k => (not_lt.mpr h.2) k)
    measurableSet_Ioi hlf hrf]
  refine ⟨hlf.union hrf, (add_le_add hbl hbr).trans_eq ?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (.inl hl),
    integral_Ioi_rpow_of_lt hr zero_lt_one, sub_add_cancel, sub_add_cancel,
    Real.one_rpow, Real.one_rpow, Real.zero_rpow (mul_pos he hq0).ne', neg_mul, neg_div_neg_eq]
  ring
