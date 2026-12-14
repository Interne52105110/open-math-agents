import OMAStatements.S_mo_123280
import Mathlib

/-!
Invert the given bijections on morphisms. Associativity gives naturality in the source, which constructs the right adjoint.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_123280.main := by
  intro C D _ _ L R ε h
  let p (X : C) (Y : D) (f : X ⟶ R Y) := L.map f ≫ ε Y
  have b (X : C) (Y : D) : Function.Bijective (p X Y) :=
    ⟨fun f g he => (h X Y (p X Y g)).unique he rfl, fun g => (h X Y g).exists⟩
  let e (X : C) (Y : D) := (Equiv.ofBijective _ (b X Y)).symm
  have inv (X : C) (Y : D) (g : L.obj X ⟶ Y) : L.map (e X Y g) ≫ ε Y = g :=
    (Equiv.ofBijective _ (b X Y)).apply_symm_apply g
  constructor
  · refine ⟨fun Y Z g => e (R Y) Z (ε Y ≫ g), fun Y Z g => inv _ _ _, ?_⟩
    intro f hf
    funext Y Z g
    exact (h (R Y) Z (ε Y ≫ g)).unique (hf Y Z g) (inv _ _ _)
  · have nat (X' X : C) (Y : D) (f : X' ⟶ X) (g : L.obj X ⟶ Y) :
        e X' Y (L.map f ≫ g) = f ≫ e X Y g := by
      apply (b X' Y).1
      unfold p
      rw [inv, L.map_comp, Category.assoc, inv]
    refine ⟨_, Adjunction.adjunctionOfEquivRight e nat, fun _ => rfl, ?_⟩
    intro Y
    apply heq_of_eq
    change L.map (𝟙 (R Y)) ≫ ε Y = ε Y
    rw [L.map_id, Category.id_comp]
