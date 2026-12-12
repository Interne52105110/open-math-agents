import OMAStatements.S_mo_81036
import Mathlib

/-!
Quotient words in the arrows by equality in every single-object interpretation. Each interpretation then factors through the quotient.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_81036.main := by
  intro C _
  let A := Σ X Y : C, X ⟶ Y
  let ev (M : Type) [Monoid M] (F : C ⥤ SingleObj M) : FreeMonoid A →* M :=
    FreeMonoid.lift fun a => F.map a.2.2
  let c : Con (FreeMonoid A) :=
    { r := fun u v => ∀ (M : Type) [Monoid M] (F : C ⥤ SingleObj M), ev M F u = ev M F v
      iseqv := ⟨fun _ _ _ _ => rfl, fun h _ _ F => (h _ F).symm,
        fun h k _ _ F => (h _ F).trans (k _ F)⟩
      mul' := by
        intro u v w z h k M _ F
        rw [map_mul, map_mul, h M F, k M F] }
  let η : C ⥤ SingleObj c.Quotient :=
    { obj := fun _ => SingleObj.star _
      map := fun {X Y} f => c.mk' (FreeMonoid.of ⟨X, Y, f⟩)
      map_id := by
        intro X
        change c.mk' _ = 1
        rw [← map_one c.mk']
        apply (Con.eq c).mpr
        intro M _ F
        rw [map_one]
        exact F.map_id X
      map_comp := by
        intro X Y Z f g
        change c.mk' (FreeMonoid.of ⟨X, Z, f ≫ g⟩) =
          c.mk' (FreeMonoid.of ⟨Y, Z, g⟩) * c.mk' (FreeMonoid.of ⟨X, Y, f⟩)
        rw [← map_mul]
        apply (Con.eq c).mpr
        intro M _ F
        rw [map_mul]
        exact F.map_comp f g }
  refine ⟨c.Quotient, inferInstance, η, ?_⟩
  intro M _ F
  have h : c ≤ Con.ker (ev M F) := fun _ _ e => e M F
  refine ⟨c.lift (ev M F) h, fun _ => rfl, ?_⟩
  intro ψ hψ
  apply Con.lift_unique
  apply FreeMonoid.hom_eq
  rintro ⟨X, Y, f⟩
  exact hψ f
