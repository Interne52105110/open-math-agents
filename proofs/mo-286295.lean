import OMAStatements.S_mo_286295
import Mathlib

/-!
Check signs by trichotomy. Majorize each row by an interval indicator of length twice the parameter and squeeze the outer integral.
-/

open OMA.S_mo_286295 MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_286295.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simpa using h 0
  · intro u
    rcases lt_trichotomy u 0 with h | h | h
    · norm_num [h, h.ne, not_lt.mpr h.le]
    · subst u
      norm_num
    · norm_num [h, h.ne', not_lt.mpr h.le]
  intro t C ht hi hj hu hz
  have bound (ε : ℝ) (he : 0 < ε) :
      (∫ s in Set.Icc 0 t, ∫ u in Set.Icc 0 t, C ε s u) ≤ 2 * ε * t := by
    have hc : IntegrableOn (fun _ : ℝ => 2 * ε) (Set.Icc 0 t) :=
      continuous_const.integrableOn_Icc
    have eq : (∫ _s in Set.Icc 0 t, 2 * ε) = 2 * ε * t := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le ht, sub_zero, smul_eq_mul, mul_comm]
    apply le_trans _ eq.le
    apply setIntegral_mono_on (hj ε he) hc measurableSet_Icc
    intro s hs
    let I := Set.Icc (s - ε) (s + ε)
    have hm : MeasurableSet I := measurableSet_Icc
    have ho : IntegrableOn (fun _ : ℝ => (1 : ℝ)) I := continuous_const.integrableOn_Icc
    have hg : Integrable (I.indicator (fun _ => (1 : ℝ))) := (integrable_indicator_iff hm).mpr ho
    apply le_trans _ (setIntegral_le_integral (s := Set.Icc 0 t) hg
      (Filter.Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x) |>.trans
        (show (∫ x, I.indicator (fun _ => (1 : ℝ)) x) ≤ 2 * ε by
          rw [integral_indicator hm, setIntegral_const]
          unfold I
          rw [Real.volume_real_Icc_of_le (by linarith : s - ε ≤ s + ε), smul_eq_mul]
          linarith))
    apply setIntegral_mono_on (hi ε he s hs) hg.integrableOn measurableSet_Icc
    intro u _
    by_cases h : u ∈ I
    · rw [Set.indicator_of_mem h]
      exact hu ε he s u
    · rw [Set.indicator_of_notMem h, hz ε he s u]
      by_contra! hlt
      obtain ⟨hl, hr⟩ := abs_lt.mp hlt
      exact h ⟨by linarith, by linarith⟩
  refine ⟨bound, ?_⟩
  intro hn
  have htend : Tendsto (fun ε : ℝ => 2 * ε * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using! ((continuous_const.mul continuous_id).mul continuous_const :
      Continuous (fun ε : ℝ => 2 * ε * t)).continuousWithinAt
        (x := 0) (s := Set.Ioi 0) |>.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (eventually_mem_nhdsWithin.mono fun ε he => hn ε he)
    (eventually_mem_nhdsWithin.mono fun ε he => bound ε he)
