import OMAStatements.S_mo_137201
import Mathlib

/-!
Reassociate the composites and use the two absorption identities.
The endpoints of the finite chain have unique arrows in the required directions.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_137201.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ X Y f g h k
    exact ⟨by rw [Category.assoc, k], by rw [Category.assoc, h],
      by rw [Category.assoc, h], h, by rw [Category.assoc, k], k⟩
  · exact ⟨Limits.IsInitial.ofUniqueHom (fun i => homOfLE (show (0 : Fin 2) ≤ i by omega))
      (fun _ _ => Subsingleton.elim _ _)⟩
  · exact ⟨Limits.IsTerminal.ofUniqueHom (fun i => homOfLE (show i ≤ (1 : Fin 2) by omega))
      (fun _ _ => Subsingleton.elim _ _)⟩
