import OMAStatements.S_mo_315211
import Mathlib

/-!
Evaluate at the identity of the source. The compatibility law then gives every factorization.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_315211.main := by
  intro C _ a c X β h
  refine ⟨fun k => β a (𝟙 a, k), ?_, ?_⟩
  · intro b f g
    simpa using (h a b (𝟙 a) f g).symm
  · intro u hu
    funext k
    simpa using hu a (𝟙 a) k
