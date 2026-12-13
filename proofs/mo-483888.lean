import OMAStatements.S_mo_483888
import Mathlib

/-!
The centralizer is proper by the center criterion. Use coatomicity of the finite subgroup lattice.
-/

theorem OMA.solution : type_of% @OMA.S_mo_483888.main := by
  intro G _ _ g hg
  apply (eq_top_or_exists_le_coatom _).resolve_left
  intro h
  exact hg (Subgroup.centralizer_eq_top_iff_subset.mp h (Set.mem_singleton g))
