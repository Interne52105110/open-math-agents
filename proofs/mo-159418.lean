import OMAStatements.S_mo_159418
import Mathlib

/-!
The two vertex cones give the same ray (2,1,1) with different coefficients.
Check the complete lists of facets and vertices by kernel reduction.
-/

open OMA.S_mo_159418 in
theorem OMA.solution : type_of% @OMA.S_mo_159418.main := by
  refine ⟨![2,5,5,3,3,3,4,5,5], ![5,3,2,5,6,4,3,4,6], (7,0,8), (2,8,0), 2, 1, ?_⟩
  decide +kernel
