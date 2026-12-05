import OMAStatements.S_mo_256440
import Mathlib

/-!
Square integer matrices form a ring, so the two telescoping identities are the
geometric sum identities `geom_sum_mul` and `mul_geom_sum` of any ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_256440.main := by
  intro n k A
  exact ⟨geom_sum_mul A (k + 1), mul_geom_sum A (k + 1)⟩
