import OMAStatements.S_mo_414822
import Mathlib

/-!
Yoneda for the product: an operation t is determined by its value on the universal family
of projections, and conversely a class c of the product gives the operation sending a family
a to the pullback of c along the induced map into the product.
-/

open CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_414822.main := by
  intro C _ I K _ H
  have hnat : ∀ (c : H.obj (op (∏ᶜ K))) (X Y : C) (f : X ⟶ Y) (a : (i : I) → Y ⟶ K i),
      H.map (Pi.lift (fun i => f ≫ a i)).op c = H.map f.op (H.map (Pi.lift a).op c) := by
    intro c X Y f a
    have h1 : Pi.lift (fun i => f ≫ a i) = f ≫ Pi.lift a := by
      apply Pi.hom_ext
      intro i
      simp
    rw [h1, op_comp, Functor.map_comp_apply]
  have hid : Pi.lift (Pi.π K) = 𝟙 (∏ᶜ K) := by
    apply Pi.hom_ext
    intro i
    simp
  refine ⟨{ toFun := fun t => t.val _ (Pi.π K),
            invFun := fun c => ⟨fun X a => H.map (Pi.lift a).op c, fun X Y f a => hnat c X Y f a⟩,
            left_inv := fun t => ?_,
            right_inv := fun c => ?_ }, fun t => rfl, fun c X a => rfl⟩
  · apply Subtype.ext
    funext X a
    show H.map (Pi.lift a).op (t.val _ (Pi.π K)) = t.val X a
    rw [← t.property X _ (Pi.lift a) (Pi.π K)]
    simp
  · show H.map (Pi.lift (Pi.π K)).op c = c
    rw [hid, op_id, Functor.map_id_apply]
