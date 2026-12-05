import OMAStatements.S_mo_201438
import Mathlib

/-!
Expanding with P * P = P gives (P - t 1)^2 = P - (2t) P + t^2 1; taking traces with
trace 1 = n gives the formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_201438.main := by
  intro n P t hP
  have e : (P - t • (1 : Matrix (Fin n) (Fin n) ℝ)) * (P - t • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      P - (2 * t) • P + (t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hP]
    module
  rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  ring
