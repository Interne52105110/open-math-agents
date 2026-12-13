import OMAStatements.S_mo_346962
import Mathlib

/-!
The square of the conjugate is minus the identity.
Symmetry makes its first diagonal entry a sum of two squares.
-/

open OMA.S_mo_346962 in
theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hp hq hs he
  have ht : T * T = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [T, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have h : S * S = -1 := by
    rw [he, mul_assoc (Q * T) P, ← mul_assoc P, ← mul_assoc P Q, hp, one_mul,
      ← mul_assoc, mul_assoc Q T T, ht, mul_neg_one, neg_mul, hq]
  have e : S 1 0 = S 0 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hs
  have d := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two, e] at d
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]
