import OMAStatements.S_mo_420681
import Mathlib

/-!
The sets s i partition ℝ, so the natural map ⟨i, x⟩ ↦ x is a bijection (`Set.sigmaEquiv`).
It is continuous on each summand, hence continuous. It is measurable because its restriction to
each summand is the measurable inclusion. Its inverse is measurable because the preimage of a
measurable set U of the sigma type is the countable union over i of the images of the slices
Sigma.mk i ⁻¹' U under the inclusion of the measurable set s i.
-/

theorem OMA.solution : type_of% @OMA.S_mo_420681.main := by
  intro s hs hd hU
  have hu : ∀ b, ∃! i, b ∈ s i := by
    intro b
    have hb : b ∈ ⋃ i, s i := by
      rw [hU]
      exact Set.mem_univ b
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hb
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) hj hi
  let e : (Σ i, s i) ≃ ℝ := Set.sigmaEquiv s hu
  have hm : Measurable e := by
    intro T hT
    exact MeasurableSpace.measurableSet_iInf.2 fun i => measurable_subtype_coe hT
  have hm' : Measurable e.symm := by
    intro U hU'
    have hpre : e.symm ⁻¹' U = ⋃ i, Subtype.val '' ((fun x : s i => (⟨i, x⟩ : Σ j, s j)) ⁻¹' U) := by
      ext b
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro h
        exact ⟨(e.symm b).1, (e.symm b).2, h, e.apply_symm_apply b⟩
      · rintro ⟨i, x, hx, rfl⟩
        have h1 : e.symm (x : ℝ) = ⟨i, x⟩ := e.symm_apply_apply ⟨i, x⟩
        rw [h1]
        exact hx
    rw [hpre]
    exact MeasurableSet.iUnion fun i =>
      (hs i).subtype_image (MeasurableSpace.measurableSet_iInf.1 hU' i)
  exact ⟨⟨e, hm, hm'⟩, continuous_sigma fun _ => continuous_subtype_val⟩
