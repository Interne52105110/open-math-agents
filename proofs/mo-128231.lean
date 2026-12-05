import OMAStatements.S_mo_128231
import Mathlib

/-!
The map does not expand distances. Conversely the invariant is shifted by a constant,
so |I x - I y| = |I (φ x) - I (φ y)| ≤ dist (φ x) (φ y).
-/

theorem OMA.solution : type_of% @OMA.S_mo_128231.main := by
  intro X _ φ I c h1 h2 h3 x y hxy
  apply le_antisymm (h1 x y)
  have h := h3 (φ x) (φ y)
  rw [h2, h2, add_sub_add_right_eq_sub, hxy] at h
  exact h
