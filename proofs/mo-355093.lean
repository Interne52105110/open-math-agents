import OMAStatements.S_mo_355093
import Mathlib

/-!
Twist one attains four. Check the lower bound on the finite twist space.
-/

open OMA.S_mo_355093 in
theorem OMA.solution : type_of% @OMA.S_mo_355093.main := by
  refine ⟨⟨1, by decide, by decide +kernel⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (by decide +kernel : ∀ i : Fin 16, i ≠ 0 → 4 ≤ componentDegree i) t ht