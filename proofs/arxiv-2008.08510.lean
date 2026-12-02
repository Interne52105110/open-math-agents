import OMAStatements.S_arxiv_2008_08510
import Mathlib

/-!
Suppose there were two roots `x1 < x2`. Since the derivative is negative at each root, `f` is
negative just after `x1` and positive just before `x2`. Take `u < w` between them with
`f u < 0 < f w` and let `z` be the largest point of `[u, w]` where `f ≤ 0`. Then `z < w`, `f` is
positive on `(z, w]`, so `f z = 0` by continuity, and the negative derivative at the root `z`
forces `f` to be negative just after `z`, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08510.main := by
  intro b f hf _ _ hex hder
  obtain ⟨x₀, hx₀, hfx₀⟩ := hex
  refine ⟨x₀, ⟨hx₀, hfx₀⟩, ?_⟩
  have key : ∀ x1 x2 : ℝ, x1 ∈ Set.Ioo 0 b → x2 ∈ Set.Ioo 0 b → f x1 = 0 → f x2 = 0 →
      x1 < x2 → False := by
    intro x1 x2 h1 h2 hf1 hf2 h12
    have hcontOn : ContinuousOn f (Set.Ioo 0 b) := hf.continuousOn
    have hs1 := eventually_nhdsWithin_sign_eq_of_deriv_neg (hder x1 h1 hf1) hf1
    obtain ⟨u, hu, hu12⟩ :=
      ((hs1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT h12)).exists
    have hfu : f u < 0 := by
      rw [sign_neg (sub_neg.mpr hu12.1)] at hu
      exact sign_eq_neg_one_iff.mp hu
    have hs2 := eventually_nhdsWithin_sign_eq_of_deriv_neg (hder x2 h2 hf2) hf2
    obtain ⟨w, hw, huw⟩ :=
      ((hs2.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hu12.2)).exists
    have hfw : 0 < f w := by
      rw [sign_pos (sub_pos.mpr huw.2)] at hw
      exact sign_eq_one_iff.mp hw
    have hsub : Set.Icc u w ⊆ Set.Ioo 0 b := fun x hx =>
      ⟨by linarith [h1.1, hu12.1, hx.1], by linarith [h2.2, huw.2, hx.2]⟩
    have hSclosed : IsClosed (Set.Icc u w ∩ f ⁻¹' Set.Iic 0) :=
      (hcontOn.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hScompact : IsCompact (Set.Icc u w ∩ f ⁻¹' Set.Iic 0) :=
      isCompact_Icc.of_isClosed_subset hSclosed Set.inter_subset_left
    have hSne : (Set.Icc u w ∩ f ⁻¹' Set.Iic 0).Nonempty :=
      ⟨u, ⟨le_refl u, huw.1.le⟩, hfu.le⟩
    have hz := hScompact.sSup_mem hSne
    obtain ⟨z, hzdef⟩ : ∃ z, z = sSup (Set.Icc u w ∩ f ⁻¹' Set.Iic 0) := ⟨_, rfl⟩
    rw [← hzdef] at hz
    have hzle : f z ≤ 0 := hz.2
    have hzw : z < w := by
      rcases hz.1.2.eq_or_lt with h | h
      · rw [h] at hzle
        linarith
      · exact h
    have hpos : ∀ x ∈ Set.Ioc z w, 0 < f x := by
      intro x hx
      by_contra hneg
      have hxS : x ∈ Set.Icc u w ∩ f ⁻¹' Set.Iic 0 :=
        ⟨⟨le_trans hz.1.1 hx.1.le, hx.2⟩, not_lt.mp hneg⟩
      have hxz : x ≤ z := by
        rw [hzdef]
        exact le_csSup hScompact.bddAbove hxS
      linarith [hx.1]
    have hzmem : z ∈ Set.Ioo 0 b := hsub hz.1
    have hcz : ContinuousAt f z := hcontOn.continuousAt (Ioo_mem_nhds hzmem.1 hzmem.2)
    have hz0 : 0 ≤ f z :=
      ge_of_tendsto (hcz.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hzw) fun x hx => (hpos x ⟨hx.1, hx.2.le⟩).le)
    have hfz : f z = 0 := le_antisymm hzle hz0
    have hs3 := eventually_nhdsWithin_sign_eq_of_deriv_neg (hder z hzmem hfz) hfz
    obtain ⟨v, hv, hzv⟩ :=
      ((hs3.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hzw)).exists
    rw [sign_neg (sub_neg.mpr hzv.1), sign_pos (hpos v ⟨hzv.1, hzv.2.le⟩)] at hv
    exact absurd hv (by decide)
  rintro y ⟨hy, hfy⟩
  rcases lt_trichotomy y x₀ with h | h | h
  · exact (key y x₀ hy hx₀ hfy hfx₀ h).elim
  · exact h
  · exact (key x₀ y hx₀ hy hfx₀ hfy h).elim
