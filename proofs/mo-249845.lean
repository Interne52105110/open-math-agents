import OMAStatements.S_mo_249845
import Mathlib

/-!
The half-sign roots contribute 64 tangent roots. Compute the dimension by counting the finite index type.
-/

open OMA.S_mo_249845 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249845.main) := by
  intro h
  unfold EVIComplexTangent at h
  rw [Module.finrank_pi] at h
  exact (by decide +kernel : Fintype.card {r : E7Root // tangentRoot r} ≠ 32) h
