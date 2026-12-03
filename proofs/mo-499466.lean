import OMAStatements.S_mo_499466
import Mathlib

/-!
The two identities hold by computation in the walking reflexive pair. A presheaf sends the
identity `source ∘ loop = id` to the corresponding equation of functions, and conversely a
graph with that property is read off the functor `reflexivePair source target loop`
precomposed with the double-opposite functor.
-/

open CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_499466.main := by
  have h1 : OMA.S_mo_499466.sourceArrow ≫ OMA.S_mo_499466.loopArrow =
      𝟙 (op WalkingReflexivePair.zero) := rfl
  have h2 : OMA.S_mo_499466.targetArrow ≫ OMA.S_mo_499466.loopArrow =
      𝟙 (op WalkingReflexivePair.zero) := rfl
  refine ⟨h1, h2, fun G => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨F, rfl⟩
    have k1 : ∀ w : F.obj (op (op WalkingReflexivePair.zero)),
        F.map OMA.S_mo_499466.sourceArrow.op (F.map OMA.S_mo_499466.loopArrow.op w) = w := by
      intro w
      rw [← Functor.map_comp_apply, ← op_comp, h1, op_id, Functor.map_id_apply]
    have k2 : ∀ w : F.obj (op (op WalkingReflexivePair.zero)),
        F.map OMA.S_mo_499466.targetArrow.op (F.map OMA.S_mo_499466.loopArrow.op w) = w := by
      intro w
      rw [← Functor.map_comp_apply, ← op_comp, h2, op_id, Functor.map_id_apply]
    exact fun v => ⟨k1 v, k2 v⟩
  · have hs : (TypeCat.ofHom G.loop ≫ TypeCat.ofHom G.source) = 𝟙 G.vertices :=
      ConcreteCategory.hom_ext _ _ fun v => (h v).1
    have ht : (TypeCat.ofHom G.loop ≫ TypeCat.ofHom G.target) = 𝟙 G.vertices :=
      ConcreteCategory.hom_ext _ _ fun v => (h v).2
    exact ⟨unopUnop WalkingReflexivePair ⋙
      reflexivePair (TypeCat.ofHom G.source) (TypeCat.ofHom G.target) (TypeCat.ofHom G.loop)
        hs ht, rfl⟩
