import OMAStatements.S_mo_191601
import Mathlib

/-!
Use the cyclotomic factorization of a geometric sum. Evaluate termwise,
then cancel the factor z - 1 away from the trivial root.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_191601.main := by
  intro n k _
  refine ⟨(prod_cyclotomic_eq_geom_sum (Nat.succ_pos (k * n)) ℤ).symm, ?_, ?_⟩
  · intro m
    rw [finsetSum_coeff]
    apply Finset.sum_nonneg
    intro i _
    rw [coeff_X_pow]
    split <;> simp
  · intro z hz
    simp only [map_sum, map_pow, aeval_X]
    split
    · rename_i h
      subst z
      simp
    · rename_i h
      apply mul_right_cancel₀ (sub_ne_zero.mpr h)
      rw [geom_sum_mul, pow_succ, Nat.mul_comm k n, pow_mul, hz, one_pow, one_mul, one_mul]
