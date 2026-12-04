import OMAStatements.S_mo_202519
import Mathlib

/-!
For a continuous open map, taking preimages commutes with taking frontiers; this is in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_202519.main := by
  intro X Y _ _ f hf ho S
  exact (ho.preimage_frontier_eq_frontier_preimage hf S).symm
