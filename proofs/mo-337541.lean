import OMAStatements.S_mo_337541
import Mathlib

/-!
The image measures are computed as volumes of preimages inside [0, 1]. If p = 0 take A = {1}
(the step function hits 1 on [1/2, 1], the polynomial never does); if p = 1 take A = {0}.
Otherwise take A = {0, 1}: the step function lands there surely, while the polynomial does so
only on the finite set of roots of p and p - 1, which has measure zero.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_337541.main := by
  have hT : Measurable OMA.S_mo_337541.target := by
    unfold OMA.S_mo_337541.target
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hmap : ∀ f : ℝ → ℝ, Measurable f → ∀ A : Set ℝ, MeasurableSet A →
      OMA.S_mo_337541.inputLaw.map f A = volume (f ⁻¹' A ∩ Icc 0 1) := by
    intro f hf A hA
    rw [Measure.map_apply hf hA, OMA.S_mo_337541.inputLaw, Measure.restrict_apply (hf hA)]
  refine ⟨hT, ⟨by simp [OMA.S_mo_337541.inputLaw]⟩, fun p => ?_⟩
  have hpm : Measurable (fun x => p.eval x) := p.continuous.measurable
  by_cases hp0 : p = 0
  · refine ⟨{1}, measurableSet_singleton 1, ?_⟩
    rw [hmap _ hT _ (measurableSet_singleton 1), hmap _ hpm _ (measurableSet_singleton 1)]
    have e1 : OMA.S_mo_337541.target ⁻¹' {1} ∩ Icc 0 1 = Icc (1 / 2) 1 := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Icc,
        OMA.S_mo_337541.target]
      split_ifs with h
      · constructor
        · rintro ⟨h1, -⟩
          norm_num at h1
        · rintro ⟨h1, -⟩
          linarith
      · constructor
        · rintro ⟨-, -, h2⟩
          exact ⟨not_lt.1 h, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨rfl, by linarith, h2⟩
    have e2 : (fun x => p.eval x) ⁻¹' {1} ∩ Icc 0 1 = ∅ := by
      ext x
      simp [hp0]
    rw [e1, e2, Real.volume_Icc, measure_empty, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  by_cases hp1 : p = 1
  · refine ⟨{0}, measurableSet_singleton 0, ?_⟩
    rw [hmap _ hT _ (measurableSet_singleton 0), hmap _ hpm _ (measurableSet_singleton 0)]
    have e1 : OMA.S_mo_337541.target ⁻¹' {0} ∩ Icc 0 1 = Ico 0 (1 / 2) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Icc, mem_Ico,
        OMA.S_mo_337541.target]
      split_ifs with h
      · constructor
        · rintro ⟨-, h1, -⟩
          exact ⟨h1, h⟩
        · rintro ⟨h1, -⟩
          exact ⟨rfl, h1, by linarith⟩
      · constructor
        · rintro ⟨h1, -⟩
          norm_num at h1
        · rintro ⟨-, h2⟩
          exact absurd h2 h
    have e2 : (fun x => p.eval x) ⁻¹' {0} ∩ Icc 0 1 = ∅ := by
      ext x
      simp [hp1]
    rw [e1, e2, Real.volume_Ico, measure_empty, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · have hA : MeasurableSet ({0, 1} : Set ℝ) := (measurableSet_singleton 1).insert 0
    refine ⟨{0, 1}, hA, ?_⟩
    rw [hmap _ hT _ hA, hmap _ hpm _ hA]
    have e1 : OMA.S_mo_337541.target ⁻¹' {0, 1} ∩ Icc 0 1 = Icc 0 1 := by
      refine Set.inter_eq_right.2 (fun x _ => ?_)
      simp only [mem_preimage, mem_insert_iff, mem_singleton_iff]
      unfold OMA.S_mo_337541.target
      split_ifs <;> simp
    have hsub : (fun x => p.eval x) ⁻¹' {0, 1} ⊆ {x | p.IsRoot x} ∪ {x | (p - 1).IsRoot x} := by
      intro x hx
      simp only [mem_preimage, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        show (p - 1).eval x = 0
        rw [Polynomial.eval_sub, Polynomial.eval_one, h, sub_self]
    have hfin : ({x | p.IsRoot x} ∪ {x | (p - 1).IsRoot x}).Finite :=
      (Polynomial.finite_setOfPred_isRoot hp0).union
        (Polynomial.finite_setOfPred_isRoot (sub_ne_zero.2 hp1))
    have hnull : volume ((fun x => p.eval x) ⁻¹' {0, 1} ∩ Icc 0 1) = 0 :=
      measure_mono_null (inter_subset_left.trans hsub) (hfin.measure_zero volume)
    rw [e1, Real.volume_Icc, hnull]
    norm_num
