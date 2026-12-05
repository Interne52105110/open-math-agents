import OMAStatements.S_mo_420110
import Mathlib

/-!
Take the entries of F as the scalar coefficients. Every matrix is the sum of its entries
placed at matrix units, and single i j r = r • single i j 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_420110.main := by
  intro Ω _ n F hF
  refine ⟨fun i j x => F x i j, hF, fun x => ?_⟩
  exact (Matrix.matrix_eq_sum_single (F x)).trans
    (by simp only [Matrix.smul_single, smul_eq_mul, mul_one])
