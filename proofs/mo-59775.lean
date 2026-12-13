import OMAStatements.S_mo_59775
import Mathlib

/-!
Use the membership bit at each length and diagonalize at the given index.
-/

theorem OMA.solution : type_of% @OMA.S_mo_59775.main := by
  classical
  constructor
  · intro S
    exact ⟨fun n => decide (n ∈ S), fun n _ => decide (n ∈ S),
      fun _ _ => rfl, fun _ _ => decide_eq_true_iff⟩
  · intro f e
    refine ⟨e, ?_⟩
    cases f e e <;> simp
