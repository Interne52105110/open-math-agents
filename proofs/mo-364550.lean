import OMAStatements.S_mo_364550
import Mathlib

/-!
Cancel the epimorphism to obtain the other inverse identity.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_364550.main := by
  intro C _ U A a f ha h
  have k : f ≫ a = 𝟙 A := by
    apply (cancel_epi a).mp
    rw [← Category.assoc, h, Category.id_comp, Category.comp_id]
  exact ⟨⟨⟨f, h, k⟩⟩, k⟩
