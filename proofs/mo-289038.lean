import OMAStatements.S_mo_289038
import Mathlib

/-!
Cancel the scalar on both sides of each identity.
Naturality of the braiding twice transports the double braiding.
-/

open CategoryTheory MonoidalCategory BraidedCategory in
theorem OMA.solution : type_of% @OMA.S_mo_289038.main := by
  intro R _ C _ _ _ _ _ r hc t ht
  refine ⟨?_, ?_, ?_⟩
  · intro t' ht' X Y
    exact hc _ _ _ _ ((ht' X Y).trans (ht X Y).symm)
  · intro X X' Y Y' f g
    apply hc
    rw [← Linear.comp_smul, ← Linear.smul_comp, ht, ht, Preadditive.comp_sub,
      Preadditive.sub_comp, Category.comp_id, Category.id_comp, ← Category.assoc,
      braiding_naturality, Category.assoc, braiding_naturality, Category.assoc]
  · intro X Y
    apply hc
    rw [← Linear.smul_comp, ← Linear.comp_smul, ht, ht, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.id_comp, Category.comp_id, Category.assoc]
