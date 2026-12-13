import OMAStatements.S_mo_35683
import Mathlib

/-!
After substituting the prescribed base maps, the factorization is composition with the inverse of the functoriality isomorphism.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_35683.main := by
  intro C _ F X c f Y φ
  refine ⟨rfl, ?_⟩
  rintro Z ⟨b, u⟩ h hb
  change f ≫ h = b at hb
  subst b
  have e : (F.map h).toFunctor.obj ((F.map f).toFunctor.obj X.fiber) =
      (F.map (f ≫ h)).toFunctor.obj X.fiber := by simp
  refine ⟨⟨h, eqToHom e ≫ u⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact congrArg (Grothendieck.Hom.mk (X := X) (Y := Z) (f ≫ h))
      (show eqToHom e.symm ≫ (F.map h).toFunctor.map (𝟙 ((F.map f).toFunctor.obj X.fiber)) ≫
        eqToHom e ≫ u = u by simp)
  · rintro ⟨b, v⟩ ⟨hb, hv⟩
    change b = h at hb
    subst b
    have hu : eqToHom e.symm ≫ v = u := by
      change Grothendieck.Hom.mk (X := X) (Y := Z) (f ≫ h)
        (eqToHom e.symm ≫ (F.map h).toFunctor.map (𝟙 ((F.map f).toFunctor.obj X.fiber)) ≫ v) =
          Grothendieck.Hom.mk (X := X) (Y := Z) (f ≫ h) u at hv
      simpa using (Grothendieck.Hom.mk.inj hv).2
    exact congrArg (Grothendieck.Hom.mk (X := Y) (Y := Z) h)
      (show v = eqToHom e ≫ u by rw [← hu]; simp)
