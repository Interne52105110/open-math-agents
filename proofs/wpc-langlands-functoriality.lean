import OMAStatements.S_wpc_langlands_functoriality
import Mathlib

/-!
The statement quantifies over arbitrary `FunctorialityData`, whose fields are unconstrained
types and maps. Taking the type of automorphic representations of `G` to be empty and the type
of automorphic representations of `H` to be a point, there is no candidate transfer at all,
so the statement as formalised is false.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_langlands_functoriality.main) := by
  intro h
  obtain ⟨Pi, -⟩ := @h ℚ _ _
    ⟨Unit, Unit, Empty, Unit, Unit, id, fun _ _ => True, fun _ _ => True,
      fun _ _ => (), fun _ _ => ()⟩ ()
  exact Empty.elim Pi
