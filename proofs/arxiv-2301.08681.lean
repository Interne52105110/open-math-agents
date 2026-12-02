import OMAStatements.S_arxiv_2301_08681
import Mathlib

/-!
Let `f` be an endomorphism of the middle term. Since `Hom(X₁, X₃) = 0`, `f` restricts to `a` on
`X₁` and induces `c` on `X₃`. If both are isomorphisms, the short five lemma makes `f` an
isomorphism. If `a = 0`, `f` factors through the quotient map as `g ≫ s`; `c` iso would give a
section `inv c ≫ s`, and `c = 0` forces `s` to factor through `X₁`, hence `s = 0` as
`Hom(X₃, X₁) = 0`. If `a` is iso and `c = 0`, `f` factors through `X₁`, which yields a retraction
of the inclusion, hence a section of the quotient map: impossible.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08681.main := by
  intro Λ _ S hS h1 h3 h13 h31 hns
  have := hS.mono_f
  have := hS.epi_g
  refine ⟨?_, fun f => ?_⟩
  · intro hz
    apply h1.1
    rw [Limits.IsZero.iff_id_eq_zero, ← cancel_mono S.f]
    exact hz.eq_of_tgt _ _
  obtain ⟨a, ha⟩ := hS.exact.lift' (S.f ≫ f) (by rw [Category.assoc]; exact h13 _)
  obtain ⟨c, hc⟩ := hS.exact.desc' (f ≫ S.g) (by rw [← Category.assoc]; exact h13 _)
  rcases h1.2 a with ha0 | hai
  · left
    have hf : S.f ≫ f = 0 := by rw [← ha, ha0, Limits.zero_comp]
    obtain ⟨s, hs⟩ := hS.exact.desc' f hf
    have hsc : s ≫ S.g = c := by
      rw [← cancel_epi S.g, ← Category.assoc, hs, hc]
    rcases h3.2 c with hc0 | hci
    · obtain ⟨t, ht⟩ := hS.exact.lift' s (by rw [hsc, hc0])
      rw [← hs, ← ht, h31 t, Limits.zero_comp, Limits.comp_zero]
    · exfalso
      exact hns ⟨inv c ≫ s, by rw [Category.assoc, hsc, IsIso.inv_hom_id]⟩
  · rcases h3.2 c with hc0 | hci
    · exfalso
      have hf : f ≫ S.g = 0 := by rw [← hc, hc0, Limits.comp_zero]
      obtain ⟨r, hr⟩ := hS.exact.lift' f hf
      have hra : S.f ≫ r = a := by
        rw [← cancel_mono S.f, Category.assoc, hr, ha]
      have he : S.f ≫ (𝟙 S.X₂ - r ≫ inv a ≫ S.f) = 0 := by
        rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hra,
          IsIso.hom_inv_id_assoc, sub_self]
      obtain ⟨t, ht⟩ := hS.exact.desc' _ he
      apply hns
      refine ⟨t, ?_⟩
      rw [← cancel_epi S.g, ← Category.assoc, ht, Preadditive.sub_comp, Category.id_comp,
        Category.assoc, Category.assoc, S.zero, Limits.comp_zero, Limits.comp_zero, sub_zero, Category.comp_id]
    · right
      let φ : S ⟶ S := { τ₁ := a, τ₂ := f, τ₃ := c, comm₁₂ := ha, comm₂₃ := hc.symm }
      exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' φ hS hS hai hci
