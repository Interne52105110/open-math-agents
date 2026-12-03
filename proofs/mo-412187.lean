import OMAStatements.S_mo_412187
import Mathlib

/-!
By definition of `Span.comp`, the apex of `(inward f).comp (outward g)` is the pullback of `f`
and `g` (up to the instance, which is a proposition), and its legs are the projections composed
with identities. In the opposite category we use `pushoutIsoUnopPullback`.
-/

open CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_412187.main := by
  intro C _ _ _ A B Z
  refine ⟨fun f g => ?_, fun f g => ?_⟩
  · intro S
    refine ⟨Iso.refl _, ?_, ?_⟩
    · show 𝟙 _ ≫ pullback.fst f g = pullback.fst f g ≫ 𝟙 A
      rw [Category.id_comp, Category.comp_id]
    · show 𝟙 _ ≫ pullback.snd f g = pullback.snd f g ≫ 𝟙 B
      rw [Category.id_comp, Category.comp_id]
  · intro S
    refine ⟨pushoutIsoUnopPullback f g, ?_, ?_⟩
    · exact (pushoutIsoUnopPullback_inl_hom f g).trans
        (congrArg Quiver.Hom.unop (Category.comp_id (pullback.fst f.op g.op)).symm)
    · exact (pushoutIsoUnopPullback_inr_hom f g).trans
        (congrArg Quiver.Hom.unop (Category.comp_id (pullback.snd f.op g.op)).symm)
