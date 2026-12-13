import OMAStatements.S_mo_477384
import Mathlib

/-!
In a preorder every pair of parallel arrows is equal.
The defining inequalities therefore give the required unique arrows.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_477384.main := by
  intro P _
  refine ⟨fun _ _ => inferInstance, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨h⟩ y
      exact leOfHom (h.to y)
    · intro h
      exact ⟨IsInitial.ofUniqueHom (fun y => homOfLE (h y)) (fun _ _ => Subsingleton.elim _ _)⟩
  · intro x
    constructor
    · rintro ⟨h⟩ y
      exact leOfHom (h.from y)
    · intro h
      exact ⟨IsTerminal.ofUniqueHom (fun y => homOfLE (h y)) (fun _ _ => Subsingleton.elim _ _)⟩
