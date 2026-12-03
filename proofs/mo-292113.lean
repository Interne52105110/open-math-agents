import OMAStatements.S_mo_292113
import Mathlib

/-!
For `n = 0` the cut set is `univ` or empty according to the sign of `s`, and the volume of `univ`
in the empty product is `1`. For `n + 1`, split off the first coordinate with the measure preserving
equivalence `piFinSuccAbove _ 0`, then slice the image set with `Measure.prod_apply` (Fubini–Tonelli).
-/

open Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_292113.main := by
  refine ⟨fun s x => ?_, fun n s x => ?_⟩
  · unfold OMA.S_mo_292113.cutVolume
    by_cases hs : 0 ≤ s
    · have hc : OMA.S_mo_292113.cut 0 s x = univ := by
        ext z
        simp [OMA.S_mo_292113.cut, hs]
      rw [if_pos hs, hc]
      show Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1
      rw [Measure.pi_univ]
      simp
    · have hc : OMA.S_mo_292113.cut 0 s x = ∅ := by
        ext z
        simp [OMA.S_mo_292113.cut, hs]
      rw [if_neg hs, hc, measure_empty]
  · unfold OMA.S_mo_292113.cutVolume
    have he : ∀ z : Fin (n + 1) → ℝ,
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 z = (z 0, Fin.tail z) :=
      fun z => by
        show (z 0, Fin.removeNth 0 z) = _
        rw [Fin.removeNth_zero]
    let S' : Set (ℝ × (Fin n → ℝ)) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧
      p.2 ∈ OMA.S_mo_292113.cut n (s - (p.1 - x 0) ^ 2) (Fin.tail x)}
    have hpre : OMA.S_mo_292113.cut (n + 1) s x =
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 ⁻¹' S' := by
      ext z
      rw [Set.mem_preimage, he]
      show ((∀ i, z i ∈ Icc (0 : ℝ) 1) ∧ ∑ i, (z i - x i) ^ 2 ≤ s) ↔
        (z 0 ∈ Icc (0 : ℝ) 1 ∧ ((∀ i, Fin.tail z i ∈ Icc (0 : ℝ) 1) ∧
          ∑ i, (Fin.tail z i - Fin.tail x i) ^ 2 ≤ s - (z 0 - x 0) ^ 2))
      simp only [Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.tail]
      constructor
      · rintro ⟨⟨h0, hr⟩, hs⟩
        exact ⟨h0, hr, by linarith⟩
      · rintro ⟨h0, hr, hs⟩
        exact ⟨⟨h0, hr⟩, by linarith⟩
    have hS'eq : S' = (Prod.fst ⁻¹' Icc (0 : ℝ) 1) ∩
        ((⋂ i, (fun p : ℝ × (Fin n → ℝ) => p.2 i) ⁻¹' Icc (0 : ℝ) 1) ∩
          {p | ∑ i, (p.2 i - Fin.tail x i) ^ 2 ≤ s - (p.1 - x 0) ^ 2}) := by
      ext p
      simp [S', OMA.S_mo_292113.cut]
    have hS' : MeasurableSet S' := by
      rw [hS'eq]
      exact (measurableSet_Icc.preimage measurable_fst).inter
        ((MeasurableSet.iInter fun i =>
          measurableSet_Icc.preimage ((measurable_pi_apply i).comp measurable_snd)).inter
          (measurableSet_le (f := fun p : ℝ × (Fin n → ℝ) => ∑ i, (p.2 i - Fin.tail x i) ^ 2)
            (g := fun p : ℝ × (Fin n → ℝ) => s - (p.1 - x 0) ^ 2) (by fun_prop) (by fun_prop)))
    have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' S') = (Icc (0 : ℝ) 1).indicator
        (fun t => volume (OMA.S_mo_292113.cut n (s - (t - x 0) ^ 2) (Fin.tail x))) t := by
      intro t
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
        congr 1
        ext y
        exact and_iff_right ht
      · rw [Set.indicator_of_notMem ht]
        have h0 : Prod.mk t ⁻¹' S' = ∅ := by
          ext y
          simp only [Set.mem_empty_iff_false, iff_false]
          exact fun h => ht h.1
        rw [h0, measure_empty]
    rw [hpre, (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measure_preimage_equiv,
      Measure.volume_eq_prod, Measure.prod_apply hS', lintegral_congr hslice]
    exact lintegral_indicator (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) _
