import OMAStatements.S_mo_432542
import Mathlib

/-!
The unique arrow from the initial object is fixed by postcomposition
with any idempotent. Uniqueness persists on underlying arrows.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_432542.main := by
  rintro C _ I ⟨h⟩
  refine ⟨Limits.IsInitial.ofUniqueHom (fun Y => ⟨h.to Y.X, ?_⟩) ?_⟩
  · exact h.hom_ext _ _
  · intro Y m
    exact Idempotents.Karoubi.hom_ext _ _ (h.hom_ext _ _)
