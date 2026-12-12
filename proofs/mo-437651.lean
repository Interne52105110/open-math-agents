import OMAStatements.S_mo_437651
import Mathlib

/-!
Finite subring generation gives Noetherianity over the integers. Singletons cover the ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_437651.main := by
  intro R _
  refine ⟨fun s => is_noetherian_subring_closure _ s.finite_toSet,
    fun _ _ => (Subring.closure_union _ _).symm, ?_⟩
  classical
  apply top_unique
  intro x _
  exact (le_iSup (fun s : Finset R => Subring.closure (s : Set R)) {x})
    (Subring.subset_closure (by simp))
