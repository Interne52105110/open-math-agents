import OMAStatements.S_mo_412755
import Mathlib

/-!
Each point witnesses membership in the union. The orbit dichotomy gives the last claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412755.main := by
  intro G X _ _
  refine ⟨MulAction.mem_orbit_self, Set.eq_univ_of_forall ?_, MulAction.orbit.eq_or_disjoint⟩
  intro x
  exact Set.mem_iUnion.mpr ⟨x, MulAction.mem_orbit_self x⟩
