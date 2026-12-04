import OMAStatements.S_mo_395560
import Mathlib

/-!
Apply the supposed identity to the polynomial `X` and `m = 1`: the left side is `nabla 0 = 0`, the
right side is `0 * nabla 1 + 1 * 1 = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_395560.main := by
  rintro ⟨nabla, h⟩
  have h1 := h Polynomial.X 1
  simp at h1
