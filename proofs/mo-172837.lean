import OMAStatements.S_mo_172837
import Mathlib

/-!
Expand the determinant on the two retained indices and cancel the square of b.
-/

open OMA.S_mo_172837 in
theorem OMA.solution : type_of% @OMA.S_mo_172837.main := by
  intro a b d₁ d₂ d₃
  rw [Matrix.det_fin_two]
  change (a + b + d₂) * (b + d₃) - -b * -b = _
  ring
