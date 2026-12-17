import OMAStatements.S_mo_249885
import Mathlib

/-!
Extend the proper filter using the ultrafilter construction.
The union equivalence is the prime property of ultrafilters.
-/

theorem OMA.solution : type_of% @OMA.S_mo_249885.main := by
  constructor
  · intro α f hf
    exact ⟨Ultrafilter.of f, Ultrafilter.of_le f⟩
  · intro α u s t
    exact Ultrafilter.union_mem_iff
