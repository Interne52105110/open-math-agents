import OMAStatements.S_arxiv_1804_01480
import Mathlib

/-!
By the Leibniz rule `d (g h) = d g * h + g * d h`, and `(g h)⁻¹ = h⁻¹ g⁻¹`. In the first product
`h h⁻¹` cancels, and the second one is `g (d h h⁻¹) g⁻¹`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_01480.main := by
  intro R _ d leibniz g h
  rw [Units.val_mul, leibniz, mul_inv_rev, Units.val_mul, add_mul, mul_assoc (d (g : R)),
    Units.mul_inv_cancel_left, add_comm]
  simp only [mul_assoc]
