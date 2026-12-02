import OMAStatements.S_mo_143272
import Mathlib

/-!
The characteristic polynomial of a diagonal matrix is the product of the X - d_i (Mathlib:
Matrix.charpoly_diagonal); for two diagonal entries the product is expanded by ring. The
discriminant identity (a + b)^2 - 4ab = (b - a)^2 is a ring identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_143272.main := by
  intro F _ a b
  constructor
  · have h0 : (![a, b] : Fin 2 → F) 0 = a := rfl
    have h1 : (![a, b] : Fin 2 → F) 1 = b := rfl
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_two, h0, h1, Polynomial.C_add, Polynomial.C_mul]
    ring
  · unfold discrim
    ring
