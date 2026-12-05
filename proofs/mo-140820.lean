import OMAStatements.S_mo_140820
import Mathlib

/-!
Woodbury identity `Matrix.add_mul_mul_inv_eq_sub` with `C = 1` (a 1 × 1 identity matrix)
and `V = Uᵀ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_140820.main := by
  intro n A U hA hU
  have h := Matrix.add_mul_mul_inv_eq_sub A U (1 : Matrix (Fin 1) (Fin 1) ℝ) U.transpose hA
    isUnit_one (by rwa [inv_one])
  rwa [Matrix.mul_one, inv_one] at h
