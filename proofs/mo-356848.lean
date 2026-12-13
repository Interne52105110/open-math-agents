import OMAStatements.S_mo_356848
import Mathlib

/-!
Distribute composition and tensoring over addition.
For cyclicity move the first morphism across coevaluation as its right mate,
then use naturality of the braiding and move the mate back across evaluation.
-/

open CategoryTheory MonoidalCategory BraidedCategory OMA.S_mo_356848 in
theorem OMA.solution : type_of% @OMA.S_mo_356848.main := by
  intro C _ _ _ _ _
  constructor
  · intro X _ f g
    simp only [catTrace, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
      Preadditive.comp_add]
  · intro X Y _ _ f g
    unfold catTrace
    rw [comp_whiskerRight_assoc f g, ← coevaluation_comp_rightAdjointMate_assoc f,
      whisker_exchange_assoc g, braiding_naturality_right_assoc,
      rightAdjointMate_comp_evaluation, ← braiding_naturality_left_assoc f,
      comp_whiskerRight_assoc g f]
