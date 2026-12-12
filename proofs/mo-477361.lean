import OMAStatements.S_mo_477361
import Mathlib

/-!
Evaluate at the identity. The given compatibility transports this value along each arrow.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_477361.main := by
  intro C _ F a X β h
  refine ⟨fun x => β a (𝟙 a, x), ?_, ?_⟩
  · intro b v x
    simpa using h b a v (𝟙 a) x
  · intro u hu
    funext x
    simpa using hu a (𝟙 a) x
