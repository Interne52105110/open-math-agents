import OMAStatements.S_mo_112013
import Mathlib

/-!
Let `e : F ⋙ G ≅ 𝟭 C`. An isomorphism `F X ≅ F Y` gives `X ≅ G F X ≅ G F Y ≅ Y`. If `F X ≅ Z`
then `F G Z ≅ F G F X ≅ F X ≅ Z`; conversely `F (G Z) ≅ Z` exhibits `Z` in the essential image.
The third part is the contrapositive of the second.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_112013.main := by
  intro C D _ _ F G e
  have h2 : ∀ Z : D, (∃ X : C, Nonempty (F.obj X ≅ Z)) ↔ Nonempty ((G ⋙ F).obj Z ≅ Z) := by
    intro Z
    constructor
    · rintro ⟨X, ⟨a⟩⟩
      exact ⟨(G ⋙ F).mapIso a.symm ≪≫ F.mapIso (e.app X) ≪≫ a⟩
    · rintro ⟨a⟩
      exact ⟨G.obj Z, ⟨a⟩⟩
  refine ⟨?_, h2, fun Z => not_congr (h2 Z)⟩
  rintro X Y ⟨a⟩
  exact ⟨(e.app X).symm ≪≫ G.mapIso a ≪≫ e.app Y⟩
