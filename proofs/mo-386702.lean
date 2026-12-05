import OMAStatements.S_mo_386702
import Mathlib

/-!
Part (1): both sides agree after composing with the pullback projections (pullbackAssoc lemmas).
Part (2): compose with the isomorphism. Part (3): forward by (1); backward by applying the
hypothesis to the generic triple on L, whose tripleL is the identity.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_386702.main := by
  intro C _ _ O A dom cod m hd hc α lm rm
  have h1 : ∀ (W : C) (f g h : W ⟶ A) (hfg : f ≫ cod = g ≫ dom) (hgh : g ≫ cod = h ≫ dom),
      OMA.S_mo_386702.tripleL dom cod f g h hfg hgh ≫ (pullbackAssoc cod dom cod dom).hom =
        OMA.S_mo_386702.tripleR dom cod f g h hfg hgh := by
    intro W f g h hfg hgh
    unfold OMA.S_mo_386702.tripleL OMA.S_mo_386702.tripleR
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackAssoc_hom_fst]
      exact (pullback.lift_fst_assoc _ _ _ _).trans
        ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullbackAssoc_hom_snd_fst]
        exact (pullback.lift_fst_assoc _ _ _ _).trans ((pullback.lift_snd _ _ _).trans
          ((eq_whisker (pullback.lift_snd _ _ _) _).trans (pullback.lift_fst _ _ _)).symm)
      · rw [Category.assoc, Category.assoc, pullbackAssoc_hom_snd_snd]
        exact (pullback.lift_snd _ _ _).trans
          ((eq_whisker (pullback.lift_snd _ _ _) _).trans (pullback.lift_snd _ _ _)).symm
  refine ⟨h1, ⟨fun h => by rw [h, Iso.inv_hom_id_assoc], fun h => by rw [← h, Iso.hom_inv_id_assoc]⟩,
    ⟨fun h W f g hh hfg hgh => by
      rw [h, ← Category.assoc]
      exact eq_whisker (h1 W f g hh hfg hgh) rm, fun H => ?_⟩⟩
  have hfg : (pullback.fst (pullback.snd cod dom ≫ cod) dom ≫ pullback.fst cod dom) ≫ cod =
      (pullback.fst (pullback.snd cod dom ≫ cod) dom ≫ pullback.snd cod dom) ≫ dom := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hgh : (pullback.fst (pullback.snd cod dom ≫ cod) dom ≫ pullback.snd cod dom) ≫ cod =
      pullback.snd (pullback.snd cod dom ≫ cod) dom ≫ dom := by
    rw [Category.assoc]
    exact pullback.condition
  have hid : OMA.S_mo_386702.tripleL dom cod _ _ _ hfg hgh = 𝟙 _ := by
    unfold OMA.S_mo_386702.tripleL
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · rw [Category.id_comp]
        exact (eq_whisker (pullback.lift_fst _ _ _) _).trans (pullback.lift_fst _ _ _)
      · rw [Category.id_comp]
        exact (eq_whisker (pullback.lift_fst _ _ _) _).trans (pullback.lift_snd _ _ _)
    · rw [Category.id_comp]
      exact pullback.lift_snd _ _ _
  have := H _ _ _ _ hfg hgh
  rw [← h1 _ _ _ _ hfg hgh, Category.assoc, hid, Category.id_comp, Category.id_comp] at this
  exact this
