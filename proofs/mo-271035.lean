import OMAStatements.S_mo_271035
import Mathlib

/-!
Test the converse with multiplication by the given integer. Exactness then transfers triviality by lifting elements.
-/

theorem OMA.solution : type_of% @OMA.S_mo_271035.main := by
  constructor
  · intro A _ L
    constructor
    · intro h B _ d hd φ hφ
      have hn : φ L ≠ 0 := fun e => h d hd (hφ L e)
      exact ⟨hn, by rw [map_neg]; exact neg_ne_zero.mpr hn⟩
    · intro h n hn
      exact (h A n hn (n • AddMonoidHom.id A) (fun _ hx => hx)).1
  · intro A _ B _ C _ f g hf hg
    constructor
    · rintro ⟨hA, hC⟩
      constructor
      intro x y
      obtain ⟨a, rfl⟩ := hg x (hC.elim _ _)
      obtain ⟨b, rfl⟩ := hg y (hC.elim _ _)
      exact congrArg f (hA.elim a b)
    · intro hB
      exact ⟨fun x y => hf (hB.elim _ _)⟩
