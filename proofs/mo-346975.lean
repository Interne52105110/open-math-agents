import OMAStatements.S_mo_346975
import Mathlib

/-!
Take the trivial (bottom) topology on `TopCat`. It is subcanonical, and its sheaves are just
presheaves, so an epimorphism `p : R ⟶ y A` is surjective at `A`. Lift `𝟙 A` to `r : R(A)`;
then `U = A`, `i = 𝟙 A`, `f` the second projection of `r`, and `s` the map classified by `r`
satisfy the covering axiom, by the Yoneda lemma for sheaves.
-/

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_346975.main := by
  have hsub : (⊥ : GrothendieckTopology TopCat.{0}).Subcanonical := ⟨bot_le⟩
  refine ⟨⊥, hsub, ?_⟩
  simp only [OMA.S_mo_346975.CoveringAxiom]
  intro A B R p q _ hp x
  have h1 : Epi ((sheafBotEquivalence (Type 1)).functor.map p) := inferInstance
  have h2 : Epi (p.hom.app (op A)) := (NatTrans.epi_iff_epi_app _).mp h1 (op A)
  obtain ⟨r, hr⟩ := (epi_iff_surjective _).mp h2 ⟨𝟙 A⟩
  refine ⟨A, 𝟙 A, (q.hom.app (op A) r).down,
    (⊥ : GrothendieckTopology TopCat.{0}).uliftYonedaEquiv.symm r,
    Topology.IsOpenEmbedding.id, ⟨x, rfl⟩, ?_, ?_⟩
  · apply (⊥ : GrothendieckTopology TopCat.{0}).uliftYonedaEquiv.injective
    exact (GrothendieckTopology.uliftYonedaEquiv_comp _ _ p).trans
      ((congrArg _ (Equiv.apply_symm_apply _ r)).trans
        (hr.trans (GrothendieckTopology.uliftYonedaEquiv_uliftYoneda_map _ (𝟙 A)).symm))
  · apply (⊥ : GrothendieckTopology TopCat.{0}).uliftYonedaEquiv.injective
    exact (GrothendieckTopology.uliftYonedaEquiv_comp _ _ q).trans
      ((congrArg _ (Equiv.apply_symm_apply _ r)).trans
        (GrothendieckTopology.uliftYonedaEquiv_uliftYoneda_map _ _).symm)
