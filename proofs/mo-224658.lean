import OMAStatements.S_mo_224658
import Mathlib

/-!
Transport automorphisms along the isomorphism `e`: `r a = e ≫ R a ≫ e⁻¹`. The compatibility with `e`
holds by construction and determines `r a` because `e` is an isomorphism; functoriality of `R` gives
the identity and composition laws.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_224658.main := by
  intro C D _ _ R f g e
  have hr : ∀ a : Aut g, ∃ b : Aut f, b.hom = e.hom ≫ R.map a.hom ≫ e.inv := by
    intro a
    refine ⟨(Iso.mk (e.hom ≫ R.map a.hom ≫ e.inv) (e.hom ≫ R.map a.inv ≫ e.inv) ?_ ?_ : f ≅ f),
      rfl⟩
    · rw [Category.assoc, Category.assoc, e.inv_hom_id_assoc, ← R.map_comp_assoc, a.hom_inv_id,
        R.map_id, Category.id_comp, e.hom_inv_id]
    · rw [Category.assoc, Category.assoc, e.inv_hom_id_assoc, ← R.map_comp_assoc, a.inv_hom_id,
        R.map_id, Category.id_comp, e.hom_inv_id]
  choose r hr using hr
  have ext : ∀ b c : Aut f, b.hom = c.hom → b = c := fun b c h => Iso.ext h
  refine ⟨r, fun a => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hr a, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
  · intro b hb
    apply ext
    rw [hr a, ← Category.assoc, ← hb, Category.assoc, e.hom_inv_id, Category.comp_id]
  · apply ext
    rw [hr (Iso.refl g)]
    show e.hom ≫ R.map (𝟙 g) ≫ e.inv = 𝟙 f
    rw [R.map_id, Category.id_comp, e.hom_inv_id]
  · intro a b
    apply ext
    rw [hr (a.trans b)]
    show e.hom ≫ R.map (a.hom ≫ b.hom) ≫ e.inv = (r a).hom ≫ (r b).hom
    rw [hr a, hr b, R.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
