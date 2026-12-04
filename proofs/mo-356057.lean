import OMAStatements.S_mo_356057
import Mathlib

/-!
(1) Mathlib's `skeletonEquivalence C : Skeleton C ≌ C`, reversed.
(2) In skeletal categories the unit and counit isomorphisms are equalities of objects, so the
inverse functor, with morphisms transported along these equalities (via the preimage under the
fully faithful functor), is a strict two-sided inverse.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_356057.main := by
  refine ⟨fun C _ => ⟨(skeletonEquivalence C).symm⟩, ?_⟩
  intro C _ D _ hC hD F
  have hd : ∀ d : D, F.functor.obj (F.inverse.obj d) = d := fun d => hD ⟨F.counitIso.app d⟩
  have hc : ∀ c : C, F.inverse.obj (F.functor.obj c) = c :=
    fun c => hC ⟨(F.unitIso.app c).symm⟩
  let G : D ⥤ C :=
    { obj := fun d => F.inverse.obj d
      map := fun {X Y} f => F.functor.preimage (eqToHom (hd X) ≫ f ≫ eqToHom (hd Y).symm)
      map_id := fun X => F.functor.map_injective (by simp)
      map_comp := fun f g => F.functor.map_injective (by simp) }
  refine ⟨G, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext hc ?_
    intro X Y f
    apply F.functor.map_injective
    simp [G]
    rw [eqToHom_map, eqToHom_map]
  · refine CategoryTheory.Functor.ext hd ?_
    intro X Y f
    simp [G]
