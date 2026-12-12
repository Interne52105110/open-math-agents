import OMAStatements.S_mo_244271
import Mathlib

/-!
A submodule with interior is the whole space. Closedness identifies it with its closure.
-/

theorem OMA.solution : type_of% @OMA.S_mo_244271.main := by
  intro B _ _ E h
  have hi : interior (E : Set B) = ∅ := Set.not_nonempty_iff_eq_empty.mp
    (fun hn => h (E.eq_top_of_nonempty_interior' hn))
  refine ⟨hi, fun hc => ?_⟩
  change interior (closure (E : Set B)) = ∅
  rw [hc.closure_eq, hi]
