import OMAStatements.S_mo_416950
import Mathlib

/-!
The commutative triangle determines the source in the slice. Use the
representable functor and inversion for the remaining equivalences.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_416950.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ x u y f
    refine ⟨⟨Over.mk (f ≫ u.hom), Over.homMk f rfl, rfl, ?_⟩, trivial, ?_⟩
    · simp
    · rintro ⟨v, φ, h, e⟩ _
      obtain ⟨z, g, rfl⟩ := Over.mk_surjective v
      change z = y at h
      subst z
      simp only [eqToHom_refl, Category.id_comp] at e
      have hg : f ≫ u.hom = g := by rw [← e]; exact Over.w φ
      subst g
      have he : φ = (Over.homMk f rfl : Over.mk (f ≫ u.hom) ⟶ u) := by
        ext
        exact e
      subst φ
      rfl
  · intro C _ x
    exact ⟨yoneda.obj x, fun _ => Equiv.refl _, fun _ _ => rfl⟩
  · intro G _
    refine ⟨Groupoid.invEquivalence G, fun _ => rfl, ?_⟩
    intro a b f
    change 𝟙 _ ≫ (Groupoid.inv f).op ≫ 𝟙 _ = (Groupoid.inv f).op
    rw [Category.id_comp, Category.comp_id]
