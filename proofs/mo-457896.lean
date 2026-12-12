import OMAStatements.S_mo_457896
import Mathlib

/-!
Forget the scalar action on the unitary conjugation automorphism over the naturals.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457896.main := by
  intro A _ _ u
  exact ⟨(Unitary.conjStarAlgAut ℕ A u).toStarRingEquiv, fun _ => rfl, fun _ => rfl⟩
